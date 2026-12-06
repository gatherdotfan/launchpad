import LeanSVM.Runtime
import LeanSVM.Sha256

/-!
# The runtime's own rules, around lean-svm's model of a program run

lean-svm's `sysInvokeSignedC` passes a call between programs to `SvmState.cpiHandler` without checking it the
way Agave's runtime does, and nothing checks what a program left in its accounts. Run that way, the AMM's Lean
source accepts inputs the deployed program is refused on (scripts/refine.sh found them). This file adds what the
runtime checks, so the source can be compared with the compiled program on equal terms:

* a call between programs may ask for a signature only where the caller holds one, or for an address the
  caller's program derives from the seeds it signs with (a program derived address, off the curve); and a write
  only where the caller may write;
* the token programs move tokens only between accounts of the mint the call names, by their owner, and mint
  only by the mint's authority (lean-svm's token model checks none of this);
* a program called may change only accounts it owns, as the caller may;
* when a program ends, an account it does not own has the same data and owner, and no fewer lamports.

A refusal comes back as the runtime's own status (`status N`, as leanClient's execution model reports it), or
as the token program's own error, which the AMM passes on as its own.
-/

namespace RefineRuntime
open LeanSVM

/-- One account of the program's input region, as the runtime serialized it. -/
structure Entry where
  key : ByteArray
  owner : ByteArray
  signer : Bool
  writable : Bool
  lamportsAt : Nat
  dataLenAt : Nat
  dataAt : Nat
  dataLen : Nat

def u64 (b : ByteArray) (o : Nat) : Nat := Id.run do
  let mut v := 0
  for i in [0:8] do
    v := v + (b.get! (o + i)).toNat * 256 ^ i
  return v

/-- The accounts of an input region (duplicates are those named earlier), and the program's own address. -/
def parse (b : ByteArray) : Array Entry × ByteArray := Id.run do
  let n := u64 b 0
  let mut o := 8
  let mut out : Array Entry := #[]
  for _ in [0:n] do
    if b.get! o != 0xff then
      o := o + 8
    else
      let len := u64 b (o + 80)
      out := out.push ⟨b.extract (o + 8) (o + 40), b.extract (o + 40) (o + 72), b.get! (o + 1) != 0, b.get! (o + 2) != 0,
        o + 72, o + 80, o + 88, len⟩
      o := (o + 88 + len + 10240 + 7) / 8 * 8 + 8
  let dataLen := u64 b o
  return (out, b.extract (o + 8 + dataLen) (o + 8 + dataLen + 32))

def readBytes (mem : UInt64 → UInt8) (addr : UInt64) (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    out := out.push (mem (addr + i.toUInt64))
  return out

def readU64 (mem : UInt64 → UInt8) (addr : UInt64) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for i in [0:8] do
    v := v ||| ((mem (addr + i.toUInt64)).toUInt64 <<< (8 * i).toUInt64)
  return v

-- ed25519: is a 32-byte string the encoding of a point? (y, the low 255 bits; on the curve when
-- (y² − 1)(d·y² + 1) is 0 or a square modulo p)
def p : Nat := 2 ^ 255 - 19
def d : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555

def powMod (b e m : Nat) : Nat := Id.run do
  let mut r := 1
  let mut x := b % m
  let mut k := e
  for _ in [0:256] do
    if k % 2 == 1 then r := r * x % m
    x := x * x % m
    k := k / 2
  return r

def onCurve (h : ByteArray) : Bool := Id.run do
  let mut y := 0
  for i in [0:32] do
    y := y + (h.get! i).toNat * 256 ^ i
  y := y % 2 ^ 255 % p
  let yy := y * y % p
  let w := (yy + p - 1) % p * ((d * yy + 1) % p) % p
  return w == 0 || powMod w ((p - 1) / 2) p == 1

def sha256 (b : ByteArray) : ByteArray := ⟨(Sha256.hash b.toList).toArray⟩

/-- The address seeds and a program derive (`create_program_address`), if they derive one. -/
def derive (seeds : Array ByteArray) (programId : ByteArray) : Option ByteArray :=
  if seeds.size > 16 || seeds.any (·.size > 32) then none
  else
    let h := sha256 (seeds.foldl (· ++ ·) ByteArray.empty ++ programId ++ "ProgramDerivedAddress".toUTF8)
    if onCurve h then none else some h

/-- What a program may see of an account at a sync point: owner, lamports, data length and data. -/
def view (read : Nat → UInt8) (e : Entry) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (48 + e.dataLen)
  for i in [e.lamportsAt - 32:e.dataAt + e.dataLen] do
    out := out.push (read i)
  return out

/-- Whether program `prog` may have made the change from `old` to `new` to account `e` (Agave's rules: only an
account it may write, its data and owner only if it owns it, its lamports down only if it owns it). -/
def allowed (e : Entry) (prog : ByteArray) (old new : ByteArray) : Bool :=
  if old == new then true
  else if !e.writable then false
  else
    let owner := old.extract 0 32
    let lamports (b : ByteArray) := u64 b 32
    owner == prog || (old.extract 0 32 == new.extract 0 32 && old.extract 40 old.size == new.extract 40 new.size
      && lamports new >= lamports old)

-- The accounts as of the last sync point (the start, or the end of the last call): a test harness's
-- process-local record, as lean-svm's handler has nowhere to keep it.
initialize lastSync : IO.Ref (Array ByteArray) ← IO.mkRef #[]
-- (the read depends on its argument, or the compiler would make it a constant, read once at the start)
@[noinline] unsafe def getSyncImpl (tick : UInt64) : Array ByteArray :=
  unsafeBaseIO (if tick == 0xFFFFFFFFFFFFFFFF then pure #[] else lastSync.get)
@[implemented_by getSyncImpl] opaque getSync (tick : UInt64) : Array ByteArray
@[noinline] unsafe def setSyncImpl (v : Array ByteArray) : UInt64 := unsafeBaseIO (do lastSync.set v; pure 0)
@[implemented_by setSyncImpl] opaque setSync (v : Array ByteArray) : UInt64

/-- The runtime refusing a call or a run: leanClient's status codes. -/
def refused (status : Nat) : UInt64 := 0xFFFF000000000000 ||| status.toUInt64
def tokenRefused : UInt64 := 0xFFFE000000000000

def tokenProgram : ByteArray := ⟨#[6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237,
  95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169]⟩
def token2022 : ByteArray := ⟨#[6, 221, 246, 225, 238, 117, 143, 222, 24, 66, 93, 188, 228, 108, 205, 218, 182, 26, 252, 77,
  131, 185, 13, 39, 254, 189, 249, 40, 216, 161, 139, 252]⟩

/-- The account infos of a call, by key: where each one's fields are. -/
def infoFor (mem : UInt64 → UInt8) (inv : CpiInvocation) (key : ByteArray) : Option CpiAccountInfo :=
  inv.infos.find? fun i => readBytes mem i.keyPtr 32 == key

/-- The runtime's checks on a call, then the token programs' own, then lean-svm's handler. -/
def handler (accounts : Array Entry) (programId : ByteArray) (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    UInt64 × (UInt64 → UInt8) := Id.run do
  -- what the caller changed since the last sync point must be its to change
  let now := accounts.map (view fun i => mem (0x400000000 + i.toUInt64))
  let last := getSync (inv.progKeyPtr + inv.dataPtr)
  for h : k in [0:accounts.size] do
    if !allowed accounts[k] programId (last[k]?.getD now[k]!) now[k]! then
      return (refused 12, mem)
  -- the addresses the caller signs for: each set of seeds with its program's address
  let mut derived : Array ByteArray := #[]
  for s in [0:inv.seedsLen.toNat] do
    let at_ := inv.seedsPtr + 16 * s.toUInt64
    let arr := readU64 mem at_
    let mut seeds : Array ByteArray := #[]
    for k in [0:(readU64 mem (at_ + 8)).toNat] do
      let seedAt := arr + 16 * k.toUInt64
      seeds := seeds.push (readBytes mem (readU64 mem seedAt) (min (readU64 mem (seedAt + 8)).toNat 33))
    match derive seeds programId with
    | none => return (refused 16, mem)
    | some a => derived := derived.push a
  -- each account of the call: the caller must hold it, and what is asked of it
  let mut keys : Array ByteArray := #[]
  for m in [0:inv.metasLen.toNat] do
    let at_ := inv.metasPtr + 16 * m.toUInt64
    let key := readBytes mem (readU64 mem at_) 32
    keys := keys.push key
    let wantWrite := mem (at_ + 8) != 0
    let wantSign := mem (at_ + 9) != 0
    let mut held : Option (Bool × Bool) := none
    for e in accounts do
      if e.key == key then
        held := some (match held with | some (s, w) => (s || e.signer, w || e.writable) | none => (e.signer, e.writable))
    match held with
    | none => return (refused 14, mem)
    | some (s, w) =>
      if (wantSign && !s && !derived.contains key) || (wantWrite && !w) then
        return (refused 10, mem)
  -- the token programs: their accounts must be theirs, of the mint named, moved by their owner
  let program := readBytes mem inv.progKeyPtr 32
  if (program == tokenProgram || program == token2022) && inv.dataLen > 0 then
    let op := mem inv.dataPtr
    let info (k : Nat) : Option CpiAccountInfo := (keys[k]?).bind (infoFor mem inv)
    let field (i : CpiAccountInfo) (o : Nat) : ByteArray := readBytes mem (i.dataPtr + o.toUInt64) 32
    -- TransferChecked [source, mint, destination, authority]; MintTo [mint, destination, authority];
    -- Burn [source, mint, authority]
    let shape := if op == 12 then some (0, 1, some 2, 3) else if op == 7 then some (1, 0, none, 2)
      else if op == 8 then some (0, 1, none, 2) else none
    if let some (source, mint, dest, auth) := shape then
      match info source, info mint, info auth with
      | some s, some mi, some a =>
        let authKey := readBytes mem a.keyPtr 32
        let mintKey := readBytes mem mi.keyPtr 32
        let t := match dest with | some k => info k | none => none
        -- (the token programs' errors, in the order they check: an account they write that is not theirs,
        -- IncorrectProgramId (Token-2022 only); data too short, InvalidAccountData; another mint, MintMismatch (3); another
        -- owner or mint authority, OwnerMismatch (4).)
        let written := (if op == 12 then [some s, t] else [some s, some mi]).filterMap id
        -- (Token-2022 checks these and the mint; the token program checks none, and the runtime refuses its
        -- write to an account it does not own when the call returns)
        if program == token2022 && (mi :: written).any fun i => readBytes mem i.ownerPtr 32 != program then
          return ((7 : UInt64) <<< 32, mem)
        if s.dataLen < 165 || mi.dataLen < 82 || (t.map fun i => decide (i.dataLen < 165)).getD false then
          return ((4 : UInt64) <<< 32, mem)
        -- (unpacking: a mint's is_initialized (byte 45) must be 1, 0 being UninitializedAccount and anything
        -- else InvalidAccountData (Token-2022 takes any other value as 1); an account's state (byte 108) initialized (1), frozen (2) being AccountFrozen
        -- (17), anything else UninitializedAccount)
        let minted := mem (mi.dataPtr + 45)
        if minted == 0 then return ((10 : UInt64) <<< 32, mem)
        if minted != 1 && program == tokenProgram then return ((4 : UInt64) <<< 32, mem)
        for i in (some s :: [t]).filterMap id do
          let state := mem (i.dataPtr + 108)
          if state == 2 then return (17, mem)
          if state != 1 then return ((10 : UInt64) <<< 32, mem)
        if field s 0 != mintKey || (t.map fun i => field i 0 != mintKey).getD false then
          return (3, mem)
        -- (a mint without an authority can mint no more, FixedSupply (5): Token-2022 takes it to have one only if
        -- the option tag is exactly [1, 0, 0, 0], the token program if its first byte is 1)
        let hasAuthority := if program == token2022 then readBytes mem mi.dataPtr 4 == ⟨#[1, 0, 0, 0]⟩ else mem mi.dataPtr == 1
        if op == 7 && !hasAuthority then
          return (5, mem)
        if (if op == 7 then readBytes mem (mi.dataPtr + 4) 32 else field s 32) != authKey then
          return (4, mem)
      | _, _, _ => return (tokenRefused, mem)
  let (rc, proposed) := defaultCpiHandler mem inv
  if rc != 0 then
    return (rc, proposed)
  let written (e : Entry) : Bool := inv.infos.any fun i => i.isWritable && readBytes mem i.keyPtr 32 == e.key
  let after := accounts.map fun e => if written e then view (fun i => proposed (0x400000000 + i.toUInt64)) e
    else view (fun i => mem (0x400000000 + i.toUInt64)) e
  for h : k in [0:accounts.size] do
    if !allowed accounts[k] program now[k]! after[k]! then
      return (refused 12, mem)
  if setSync after != 0 then
    return (refused 18, mem)
  return (rc, proposed)

/-- When the program has ended: what it may not have changed in accounts it does not own. -/
def afterRun (accounts : Array Entry) (programId : ByteArray) (before after : ByteArray) : Option Nat := Id.run do
  let last := getSync (after.size.toUInt64)
  for h : k in [0:accounts.size] do
    let e := accounts[k]
    if !allowed e programId (last[k]?.getD (view before.get! e)) (view after.get! e) then
      return some 12
  return none

end RefineRuntime
