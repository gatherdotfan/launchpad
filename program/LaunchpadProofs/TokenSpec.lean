import Kit
import LaunchpadProofs.Omega

set_option linter.unusedSimpArgs false

/-!
# The token programs' `TransferChecked`, as the program's calls need it

`Kit.TransferCheckedSpec` describes one path of the real instruction: the source's owner signs and only the two
balances change. The real SPL Token and Token-2022 also take two other paths on calls this program makes:

* the authority is the source's **delegate**: the delegate's allowance falls by the amount (and the delegate may
  be cleared when it reaches 0). The programs take this path whenever the authority's key is the delegate's,
  even if it is also the owner's;
* the accounts are **native** (wrapped SOL): the two accounts' lamports move with their balances.

A theorem resting on the Kit's spec covers no real run whose transfer takes either path, and every wSOL payment
this program makes is native. `TransferSpec` is the instruction with all three paths. On a call it covers, the
real programs check what it lists and change only what it lists, by the amounts it gives:

* checks: both accounts are of the mint passed; the mint is initialized (at least 82 bytes, its `is_initialized`
  byte 1); the decimals given are the mint's; both accounts are writable and at least 165 bytes; the source holds
  the amount and the destination's balance does not overflow; the authority is the source's delegate (option tag
  1) with an allowance of at least the amount, or, if it is not the delegate, the source's owner;
* effect: the source's balance falls and the destination's rises by the amount; if the source is native (its
  `is_native` option tag 1), its lamports fall and the destination's rise by the amount; if the authority is the
  delegate, the allowance falls by the amount; no other byte of the proposal differs from the caller's memory,
  except the source's delegate option (36 bytes) and allowance, which the delegate path changes (the contract
  lets any path change them: it is weaker, so asks less of the real programs).

It is asked only of calls whose two accounts are different accounts (their data pointers differ: a call that
passes one account twice is not covered), and, for a token program that behaves as described only for some mints
(Token-2022 with transfer-fee or transfer-hook extensions), only of mints whose data have a property `P` of their
bytes alone (so it does not depend on where the mint lies in memory).

`sysInvoke_transfer`: a call that succeeds through `sysInvokeSignedC` under the spec did exactly that, read in
the caller's states before and after.
-/

namespace LaunchpadProofs

open LeanSVM Kit

/-- The 32-bit word at `a`. -/
def rd32 (mem : Mem) (a : UInt64) : UInt32 := ({ mem := mem } : SvmState).readU32 a

/-- `x` is one of the `n` bytes at `a` (on the numbers the words stand for). -/
def In (x a : UInt64) (n : Nat) : Prop := a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n

/-- A token account's fields, as offsets into its data: balance 64, delegate option 72 (tag 4 bytes, key 32),
`is_native` option 109 (tag 4 bytes, rent reserve 8), delegated amount 121. -/
abbrev tokBalance : UInt64 := 64
abbrev tokDelegate : UInt64 := 72
abbrev tokNative : UInt64 := 109
abbrev tokAllowance : UInt64 := 121

/-- The source's owner is the authority (owner path). -/
def OwnerPath (mem : Mem) (srcData authKey : UInt64) : Prop :=
  bytesAt mem (srcData + 32) 32 = bytesAt mem authKey 32

/-- The authority is the source's delegate (option tag 1, key the authority's): the token programs then take the
delegate path, whether or not the authority is also the owner. -/
def DelegatePath (mem : Mem) (srcData authKey : UInt64) : Prop :=
  rd32 mem (srcData + tokDelegate) = 1 ∧ bytesAt mem (srcData + tokDelegate + 4) 32 = bytesAt mem authKey 32

/-- The authority may move `amt` from the source: as its delegate with an allowance of at least `amt`, or, if
it is not the delegate, as its owner. -/
def AuthOk (mem : Mem) (srcData authKey amt : UInt64) : Prop :=
  (DelegatePath mem srcData authKey ∧ amt.toNat ≤ (rd mem (srcData + tokAllowance)).toNat) ∨
  (¬ DelegatePath mem srcData authKey ∧ OwnerPath mem srcData authKey)

/-- The account is native (wrapped SOL): its `is_native` option tag is 1. -/
def NativeAcct (mem : Mem) (data : UInt64) : Prop := rd32 mem (data + tokNative) = 1

/-- The bytes a transfer may change: the two balances; if the source is native, the two accounts' lamports; the
source's delegate option and allowance. -/
def XferMay (mem : Mem) (src dst : CpiAccountInfo) (x : UInt64) : Prop :=
  In x (src.dataPtr + tokBalance) 8 ∨ In x (dst.dataPtr + tokBalance) 8 ∨
  (NativeAcct mem src.dataPtr ∧ (In x src.lamportsPtr 8 ∨ In x dst.lamportsPtr 8)) ∨
  In x (src.dataPtr + tokDelegate) 36 ∨ In x (src.dataPtr + tokAllowance) 8

/-- What a successful `TransferChecked` of `amt` (the call's data bytes 1..9) checked and did (`m'` is the memory
the handler proposes). -/
def XferDone (mem : Mem) (inv : CpiInvocation) (src mint dst auth : CpiAccountInfo) (m' : Mem) : Prop :=
  let amt := rd mem (inv.dataPtr + 1)
  bytesAt mem src.dataPtr 32 = bytesAt mem mint.keyPtr 32 ∧ bytesAt mem dst.dataPtr 32 = bytesAt mem mint.keyPtr 32 ∧
  82 ≤ mint.dataLen ∧ mem (mint.dataPtr + 45) = 1 ∧ mem (mint.dataPtr + 44) = mem (inv.dataPtr + 9) ∧
  src.isWritable = true ∧ dst.isWritable = true ∧ 165 ≤ src.dataLen ∧ 165 ≤ dst.dataLen ∧
  AuthOk mem src.dataPtr auth.keyPtr amt ∧
  amt.toNat ≤ (rd mem (src.dataPtr + tokBalance)).toNat ∧
  (rd mem (dst.dataPtr + tokBalance)).toNat + amt.toNat < 2 ^ 64 ∧
  rd m' (src.dataPtr + tokBalance) = rd mem (src.dataPtr + tokBalance) - amt ∧
  rd m' (dst.dataPtr + tokBalance) = rd mem (dst.dataPtr + tokBalance) + amt ∧
  (NativeAcct mem src.dataPtr →
    amt.toNat ≤ (rd mem src.lamportsPtr).toNat ∧ (rd mem dst.lamportsPtr).toNat + amt.toNat < 2 ^ 64 ∧
    rd m' src.lamportsPtr = rd mem src.lamportsPtr - amt ∧ rd m' dst.lamportsPtr = rd mem dst.lamportsPtr + amt) ∧
  (DelegatePath mem src.dataPtr auth.keyPtr →
    rd m' (src.dataPtr + tokAllowance) = rd mem (src.dataPtr + tokAllowance) - amt) ∧
  ∀ x, ¬ XferMay mem src dst x → m' x = mem x

/-- The token program's `TransferChecked` (opcode 12, infos `[source, mint, destination, authority]`), on calls
whose two accounts differ and whose mint's bytes have `P`, as a property of a call handler. -/
def TransferSpec (P : ByteArray → Prop) (h : Mem → CpiInvocation → UInt64 × Mem)
    (tokenProgram : UInt64 × UInt64 × UInt64 × UInt64) : Prop :=
  ∀ mem inv src mint dst auth rest,
    key { mem := mem } inv.progKeyPtr = tokenProgram → 10 ≤ inv.dataLen → mem inv.dataPtr = 12 →
    inv.infos = src :: mint :: dst :: auth :: rest → src.dataPtr ≠ dst.dataPtr →
    P (bytesAt mem mint.dataPtr mint.dataLen.toNat) → (h mem inv).1 = 0 →
    XferDone mem inv src mint dst auth (h mem inv).2

/-- The spec for every mint. -/
abbrev TransferSpecAll (h : Mem → CpiInvocation → UInt64 × Mem) (tokenProgram : UInt64 × UInt64 × UInt64 × UInt64) :
    Prop := TransferSpec (fun _ => True) h tokenProgram

/-! ## Through `sysInvokeSignedC` -/

/-- The 8 bytes of a writable account's lamports are written back. -/
theorem writable_lamports {m' : Mem} {info : CpiAccountInfo} {infos : List CpiAccountInfo} {k : UInt64}
    (hin : info ∈ infos) (hw : info.isWritable = true) (hk : k < 8) :
    cpiAddrWritable m' infos (info.lamportsPtr + k) = true := by
  unfold cpiAddrWritable
  rw [List.any_eq_true]
  refine ⟨info, hin, ?_⟩
  unfold cpiAccountWritable
  have e : info.lamportsPtr + k - info.lamportsPtr = k := by
    rw [UInt64.add_comm, UInt64.add_sub_cancel]
  simp only [hw, Bool.not_true, Bool.false_eq_true, ite_false, e, Bool.or_eq_true, decide_eq_true_eq]
  left; left; left; left; exact hk

/-- What the caller reads back of a word the call may write: the proposal's value. -/
theorem rd_back {s : SvmState} {m' : Mem} {infos : List CpiAccountInfo} {p : UInt64}
    (hw : ∀ k : UInt64, k < 8 → cpiAddrWritable m' infos (p + k) = true) :
    ({ s with mem := fun a => if cpiAddrWritable m' infos a then m' a else s.mem a } : SvmState).readU64 p =
      rd m' p :=
  readU64_congr fun k hk => by show (if _ then _ else _) = _; rw [if_pos (hw k hk)]

/-- A `TransferChecked` that succeeds through `sysInvokeSignedC`, under the spec: the spec's checks held of the
caller's memory, the balances (and, for a native source, the lamports; on the delegate path, the allowance) moved
by exactly the amount, and no byte the spec does not let it change changed. -/
theorem sysInvoke_transfer {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s s' : SvmState}
    {K : UInt64 × UInt64 × UInt64 × UInt64} {inv : CpiInvocation} {src mint dst auth : CpiAccountInfo}
    {rest : List CpiAccountInfo} {P : ByteArray → Prop}
    (hT : TransferSpec P s.cpiHandler K)
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s')
    (hinv : inv = decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen)
    (hprog : key s inv.progKeyPtr = K) (hlen : 10 ≤ inv.dataLen)
    (hop : s.mem inv.dataPtr = 12) (hinfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hne : src.dataPtr ≠ dst.dataPtr)
    (hmax : src.dataLen ≤ 10485760 ∧ dst.dataLen ≤ 10485760)
    (hP : P (bytesAt s.mem mint.dataPtr mint.dataLen.toNat)) :
    let amt := s.readU64 (inv.dataPtr + 1)
    bytesAt s.mem src.dataPtr 32 = bytesAt s.mem mint.keyPtr 32 ∧
    bytesAt s.mem dst.dataPtr 32 = bytesAt s.mem mint.keyPtr 32 ∧
    82 ≤ mint.dataLen ∧ s.mem (mint.dataPtr + 45) = 1 ∧ s.mem (mint.dataPtr + 44) = s.mem (inv.dataPtr + 9) ∧
    AuthOk s.mem src.dataPtr auth.keyPtr amt ∧
    amt.toNat ≤ (s.readU64 (src.dataPtr + tokBalance)).toNat ∧
    (s'.readU64 (src.dataPtr + tokBalance)).toNat = (s.readU64 (src.dataPtr + tokBalance)).toNat - amt.toNat ∧
    (s'.readU64 (dst.dataPtr + tokBalance)).toNat = (s.readU64 (dst.dataPtr + tokBalance)).toNat + amt.toNat ∧
    (NativeAcct s.mem src.dataPtr →
      amt.toNat ≤ (s.readU64 src.lamportsPtr).toNat ∧
      (s'.readU64 src.lamportsPtr).toNat = (s.readU64 src.lamportsPtr).toNat - amt.toNat ∧
      (s'.readU64 dst.lamportsPtr).toNat = (s.readU64 dst.lamportsPtr).toNat + amt.toNat) ∧
    (DelegatePath s.mem src.dataPtr auth.keyPtr →
      (s'.readU64 (src.dataPtr + tokAllowance)).toNat =
        (s.readU64 (src.dataPtr + tokAllowance)).toNat - amt.toNat) ∧
    (∀ x, ¬ XferMay s.mem src dst x → s'.mem x = s.mem x) := by
  obtain ⟨h0, hs⟩ := sysInvoke_ran h
  rw [← hinv] at h0 hs
  subst hs
  obtain ⟨hm1, hm2, hml, hmi, hdec, hws, hwd, hls, hld, hauth, hle, hov, vS, vD, vN, vA, fr⟩ :=
    hT s.mem inv src mint dst auth rest hprog hlen hop hinfos hne hP h0
  generalize hp : (s.cpiHandler s.mem inv).2 = m' at vS vD vN vA fr ⊢
  have hs : ∀ a, rd s.mem a = s.readU64 a := fun _ => rfl
  simp only [hs] at hle hov vS vD vN vA hauth
  have hsrcIn : src ∈ inv.infos := by rw [hinfos]; simp
  have hdstIn : dst ∈ inv.infos := by rw [hinfos]; simp
  have wS := rd_back (s := s) (m' := m') (infos := inv.infos) (p := src.dataPtr + tokBalance)
    fun k hk => writable_field hsrcIn hws (by have := UInt64.le_iff_toNat_le.mp hls; simp [tokBalance, tokAllowance] at this ⊢; omega)
      hmax.1 hk
  have wD := rd_back (s := s) (m' := m') (infos := inv.infos) (p := dst.dataPtr + tokBalance)
    fun k hk => writable_field hdstIn hwd (by have := UInt64.le_iff_toNat_le.mp hld; simp [tokBalance] at this ⊢; omega)
      hmax.2 hk
  refine ⟨hm1, hm2, hml, hmi, hdec, hauth, hle, ?_, ?_, fun hn => ?_, fun ho => ?_, fun x hx => ?_⟩
  · rw [wS, vS, sub_toNat hle]
  · rw [wD, vD, add_toNat hov]
  · obtain ⟨l1, l2, v1, v2⟩ := vN hn
    refine ⟨l1, ?_, ?_⟩
    · rw [rd_back (fun k hk => writable_lamports hsrcIn hws hk), v1, sub_toNat l1]
    · rw [rd_back (fun k hk => writable_lamports hdstIn hwd hk), v2, add_toNat l2]
  · rcases hauth with ⟨-, ha⟩ | ⟨nd, -⟩
    · rw [rd_back (fun k hk => writable_field hsrcIn hws
        (by have := UInt64.le_iff_toNat_le.mp hls; simp [tokBalance, tokAllowance] at this ⊢; omega) hmax.1 hk), vA ho]; exact sub_toNat ha
    · exact absurd ho nd
  · show (if _ then _ else _) = _
    split
    · exact fr x hx
    · rfl

/-! ## Through lean-svm's `TransferChecked` helpers -/

open LeanSVM.CPI in
set_option maxHeartbeats 2000000 in
/-- `Kit.cpiExecTC_ok`, with the source's and destination's lamports pointers as the infos hold them. What lean-svm's `TransferChecked` call writes before invoking: a frame of 344 bytes below the stack pointer,
holding the instruction, its metas and infos and data as `invoke_transferChecked` reads them; nothing else
changes. A successful call then invoked the token program on it with result 0. -/
theorem cpiExecTC_ok' {tp source mint dest auth : AccountView} {accs amt sig : UInt64} {dec : UInt8}
    {s s' : SvmState} {u : Unit}
    (hsp : 344 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp source) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dest) (hauth : AboveStack s.stackSp auth)
    (a0 : s.readU64 (accs + 0) = source) (a1 : s.readU64 (accs + 8) = mint) (a2 : s.readU64 (accs + 16) = dest)
    (a3 : s.readU64 (accs + 24) = auth)
    (h : cpiExecTC tp accs amt dec sig s = .ok u s') :
    ∃ t : SvmState, t.cpiHandler = s.cpiHandler ∧ t.stackSp = s.stackSp - 344 ∧
      (∀ x : UInt64, x.toNat < (s.stackSp - 344).toNat ∨ s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
      t.readU64 (s.stackSp - 344 + 0) = tp + 8 ∧ t.readU64 (s.stackSp - 344 + 8) = s.stackSp - 344 + 40 ∧
      t.readU64 (s.stackSp - 344 + 16) = 4 ∧ t.readU64 (s.stackSp - 344 + 24) = s.stackSp - 344 + 328 ∧
      t.readU64 (s.stackSp - 344 + 32) = 10 ∧ t.mem (s.stackSp - 344 + 328) = 12 ∧
      t.readU64 (s.stackSp - 344 + 329) = amt ∧ t.mem (s.stackSp - 344 + 337) = dec ∧
      t.readU64 (s.stackSp - 344 + 128) = source + 88 ∧
      t.readU64 (s.stackSp - 344 + 120) = s.readU64 (source + 80) ∧
      t.readU64 (s.stackSp - 344 + 160) = mint + 8 ∧ t.readU64 (s.stackSp - 344 + 184) = mint + 88 ∧
      t.readU64 (s.stackSp - 344 + 176) = s.readU64 (mint + 80) ∧
      t.readU64 (s.stackSp - 344 + 240) = dest + 88 ∧
      t.readU64 (s.stackSp - 344 + 232) = s.readU64 (dest + 80) ∧
      t.readU64 (s.stackSp - 344 + 272) = auth + 8 ∧
      t.readU64 (s.stackSp - 344 + 112) = source + 72 ∧ t.readU64 (s.stackSp - 344 + 224) = dest + 72 ∧
      t.readU64 (s.stackSp - 344 + 88) = auth + 8 ∧ t.mem (s.stackSp - 344 + 97) = 1 ∧
      sysInvokeSignedC (s.stackSp - 344) (s.stackSp - 344 + 104) 4 sig (if sig == 0 then 0 else 1) t = .ok 0 s' := by
  have hbN : (s.stackSp - 344).toNat + 344 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  have fact (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (s.stackSp - 344).toNat + 344 ≤ (a + c).toNat ∧ (a + c).toNat + 8 < 2 ^ 64 := by
    obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add]; omega
  have hbR : (s.stackSp - 344).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := htp; omega
  obtain ⟨hs80, hs80'⟩ := fact _ hsrc 80 (by decide)
  obtain ⟨hm80, hm80'⟩ := fact _ hmint 80 (by decide)
  obtain ⟨hd80, hd80'⟩ := fact _ hdst 80 (by decide)
  obtain ⟨ha80, ha80'⟩ := fact _ hauth 80 (by decide)
  have hx (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (a + c).toNat < (s.stackSp - 344).toNat ∨ (s.stackSp - 344).toNat + 344 ≤ (a + c).toNat :=
    Or.inr (fact a ha c hc).1
  have xs1 := hx _ hsrc 1 (by decide); have xs2 := hx _ hsrc 2 (by decide); have xs3 := hx _ hsrc 3 (by decide)
  have xm1 := hx _ hmint 1 (by decide); have xm2 := hx _ hmint 2 (by decide); have xm3 := hx _ hmint 3 (by decide)
  have xd1 := hx _ hdst 1 (by decide); have xd2 := hx _ hdst 2 (by decide); have xd3 := hx _ hdst 3 (by decide)
  have xa1 := hx _ hauth 1 (by decide); have xa2 := hx _ hauth 2 (by decide); have xa3 := hx _ hauth 3 (by decide)
  clear fact hx
  unfold cpiExecTC writeMeta writeAccountInfo writeInstruction storeU64 storeU8 loadU64 stackAlloc
    AccountView.dataLen AccountView.keyPtr AccountView.dataPtr AccountView.ownerPtr at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd, ABI.accKeyOffset, ABI.accLamportsOffset, ABI.accDataLenOffset,
    ABI.accDataOffset, ABI.accOwnerOffset, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
    ABI.accIsExecutableOffset, bind_assoc'] at h
  -- the four account pointers, from the caller's array
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h1
  obtain ⟨hv, rfl⟩ := h1; rw [a0] at hv; subst hv
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h1
  obtain ⟨hv, rfl⟩ := h1; rw [a1] at hv; subst hv
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h1
  obtain ⟨hv, rfl⟩ := h1; rw [a2] at hv; subst hv
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h1
  obtain ⟨hv, rfl⟩ := h1; rw [a3] at hv; subst hv
  -- the frame
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  -- every store and load, one at a time, each load's value read back from `s`
  repeat
    obtain ⟨_, _, h1, h⟩ := bind_ok h
    first
    | (simp only [rawStoreU64, rawStoreU8, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1)
    | (simp only [rawLoadU64_apply, rawLoadU8_apply, SvmStep.ok.injEq, SvmState.readU8] at h1
       obtain ⟨hv, rfl⟩ := h1
       simp (disch := frame_disch) only [rd_w64_above, rd_w8_above, m_w64_out, m_w8_out,
         readU64_setStackSp] at hv
       subst hv)
  obtain ⟨rc, s1, heq, h⟩ := bind_ok h
  have hrc : rc = 0 := by
    by_cases h0 : rc = 0
    · exact h0
    · simp [require_apply, h0] at h
  subst hrc
  simp [require_apply] at h
  subst h
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, heq⟩
  · simp only [cpiHandler_writeU64, cpiHandler_writeU8]
  · simp only [stackSp_writeU64, stackSp_writeU8]
  · intro x hx
    rw [hbN.symm] at hx
    simp (disch := frame_disch) only [m_w64_out, m_w8_out]
  all_goals simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, m_w64_off,
    m_w8_off, mem_writeU8_self]


/-! ## In the caller's terms: account records at `source`, `mint`, `dest`, `auth` -/

/-- The bytes a transfer from the account at `source` to the one at `dest` may change (`XferMay` in account
terms): the two balances; if the source is native, the two lamports; the source's delegate option and
allowance. -/
def MayAt (mem : Mem) (source dest : Ptr) (x : UInt64) : Prop :=
  In x (source + 152) 8 ∨ In x (dest + 152) 8 ∨
  (NativeAcct mem (source + 88) ∧ (In x (source + 72) 8 ∨ In x (dest + 72) 8)) ∨
  In x (source + 160) 36 ∨ In x (source + 209) 8

/-- What a successful `TransferChecked` of `amt` with decimals `dec` checked and did, seen from the state `s`
before it (accounts at `source`, `mint`, `dest`, authority at `auth`): the token program's checks held; the
balances moved by exactly `amt`; if the source is native its lamports and the destination's moved by `amt`; on
the delegate path the allowance fell by `amt`; outside `[lo, hi)` no byte changed that `MayAt` does not name. -/
def Moved (s s' : SvmState) (lo hi : UInt64) (source mint dest auth : Ptr) (amt : UInt64) (dec : UInt8) : Prop :=
  bytesAt s.mem (source + 88) 32 = bytesAt s.mem (mint + 8) 32 ∧
  bytesAt s.mem (dest + 88) 32 = bytesAt s.mem (mint + 8) 32 ∧
  82 ≤ s.readU64 (mint + 80) ∧ s.mem (mint + 133) = 1 ∧ s.mem (mint + 132) = dec ∧
  AuthOk s.mem (source + 88) (auth + 8) amt ∧
  amt.toNat ≤ (s.readU64 (source + 152)).toNat ∧
  (s'.readU64 (source + 152)).toNat = (s.readU64 (source + 152)).toNat - amt.toNat ∧
  (s'.readU64 (dest + 152)).toNat = (s.readU64 (dest + 152)).toNat + amt.toNat ∧
  (NativeAcct s.mem (source + 88) →
    amt.toNat ≤ (s.readU64 (source + 72)).toNat ∧
    (s'.readU64 (source + 72)).toNat = (s.readU64 (source + 72)).toNat - amt.toNat ∧
    (s'.readU64 (dest + 72)).toNat = (s.readU64 (dest + 72)).toNat + amt.toNat) ∧
  (DelegatePath s.mem (source + 88) (auth + 8) →
    (s'.readU64 (source + 209)).toNat = (s.readU64 (source + 209)).toNat - amt.toNat) ∧
  (∀ x : UInt64, x.toNat < lo.toNat ∨ hi.toNat ≤ x.toNat → ¬ MayAt s.mem source dest x → s'.mem x = s.mem x)

theorem rd32_congr {m1 m2 : Mem} {a : UInt64} (h : ∀ k : UInt64, k < 4 → m1 (a + k) = m2 (a + k)) :
    rd32 m1 a = rd32 m2 a := by
  unfold rd32 SvmState.readU32
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  simp only [UInt64.add_zero] at h0
  simp only [h0, h1, h2, h3]

/-- Two memories that agree from `sp` up agree on what a transfer's paths read of accounts above `sp`. -/
theorem paths_congr {m1 m2 : Mem} {sp source auth : UInt64}
    (fr : ∀ x : UInt64, sp.toNat ≤ x.toNat → m1 x = m2 x)
    (hsrc : AboveStack sp source) (hauth : AboveStack sp auth) (amt : UInt64) :
    (AuthOk m1 (source + 88) (auth + 8) amt ↔ AuthOk m2 (source + 88) (auth + 8) amt) ∧
    (DelegatePath m1 (source + 88) (auth + 8) ↔ DelegatePath m2 (source + 88) (auth + 8)) ∧
    (NativeAcct m1 (source + 88) ↔ NativeAcct m2 (source + 88)) := by
  obtain ⟨s1, s2⟩ := hsrc; obtain ⟨a1, a2⟩ := hauth
  have fb : ∀ a : UInt64, sp.toNat ≤ a.toNat → a.toNat + 2 ^ 23 < 2 ^ 64 → bytesAt m1 a 32 = bytesAt m2 a 32 :=
    fun a h1 h2 => bytesAt_congr fun i hi => (fr (a + i.toUInt64) (by
      have : (i.toUInt64).toNat = i := by simp; omega
      rw [UInt64.toNat_add, this]; omega))
  have fw : ∀ a : UInt64, sp.toNat ≤ a.toNat → a.toNat + 2 ^ 23 < 2 ^ 64 → rd m1 a = rd m2 a :=
    fun a h1 h2 => readU64_congr fun k hk => by
      have := UInt64.lt_iff_toNat_lt.mp hk
      exact fr (a + k) (by rw [UInt64.toNat_add]; simp at this ⊢; omega)
  have f32 : ∀ a : UInt64, sp.toNat ≤ a.toNat → a.toNat + 2 ^ 23 < 2 ^ 64 → rd32 m1 a = rd32 m2 a :=
    fun a h1 h2 => rd32_congr fun k hk => by
      have := UInt64.lt_iff_toNat_lt.mp hk
      exact fr (a + k) (by rw [UInt64.toNat_add]; simp at this ⊢; omega)
  have e : ∀ c : UInt64, c.toNat ≤ 512 → (source + c).toNat = source.toNat + c.toNat := fun c hc => by
    simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have ea : (auth + 8).toNat = auth.toNat + 8 := by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  unfold AuthOk OwnerPath DelegatePath NativeAcct
  simp only [tokDelegate, tokAllowance, tokNative, UInt64.add_assoc, UInt64.reduceAdd]
  rw [fb (source + 120) (by rw [e 120 (by decide)]; simp; omega) (by rw [e 120 (by decide)]; simp; omega),
    fb (auth + 8) (by omega) (by omega),
    fb (source + 164) (by rw [e 164 (by decide)]; simp; omega) (by rw [e 164 (by decide)]; simp; omega),
    fw (source + 209) (by rw [e 209 (by decide)]; simp; omega) (by rw [e 209 (by decide)]; simp; omega),
    f32 (source + 160) (by rw [e 160 (by decide)]; simp; omega) (by rw [e 160 (by decide)]; simp; omega),
    f32 (source + 197) (by rw [e 197 (by decide)]; simp; omega) (by rw [e 197 (by decide)]; simp; omega)]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- `paths_congr` for memories that agree only on what the paths read: the source's bytes 120 to 217 (owner,
delegate option, delegate, `is_native`, allowance) and the authority's key. -/
theorem paths_congr_on {m1 m2 : Mem} {source auth : UInt64}
    (fr : ∀ x : UInt64, (source.toNat + 120 ≤ x.toNat ∧ x.toNat < source.toNat + 217) ∨
      (auth.toNat + 8 ≤ x.toNat ∧ x.toNat < auth.toNat + 40) → m1 x = m2 x)
    (hsrc : source.toNat + 512 < 2 ^ 64) (hauth : auth.toNat + 512 < 2 ^ 64) (amt : UInt64) :
    (AuthOk m1 (source + 88) (auth + 8) amt ↔ AuthOk m2 (source + 88) (auth + 8) amt) ∧
    (DelegatePath m1 (source + 88) (auth + 8) ↔ DelegatePath m2 (source + 88) (auth + 8)) ∧
    (NativeAcct m1 (source + 88) ↔ NativeAcct m2 (source + 88)) := by
  have e : ∀ c : UInt64, c.toNat ≤ 512 → (source + c).toNat = source.toNat + c.toNat := fun c hc => by
    simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have ea : (auth + 8).toNat = auth.toNat + 8 := by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have fb : ∀ a : UInt64, (∀ i : Nat, i < 32 → m1 (a + i.toUInt64) = m2 (a + i.toUInt64)) →
      bytesAt m1 a 32 = bytesAt m2 a 32 := fun a h => bytesAt_congr fun i hi => h i hi
  have fw : ∀ a : UInt64, (∀ k : UInt64, k < 8 → m1 (a + k) = m2 (a + k)) → rd m1 a = rd m2 a :=
    fun a h => readU64_congr h
  have f32 : ∀ a : UInt64, (∀ k : UInt64, k < 4 → m1 (a + k) = m2 (a + k)) → rd32 m1 a = rd32 m2 a :=
    fun a h => rd32_congr h
  have ti : ∀ i : Nat, i < 32 → (i.toUInt64).toNat = i := fun i hi => by simp; omega
  unfold AuthOk OwnerPath DelegatePath NativeAcct
  simp only [tokDelegate, tokAllowance, tokNative, UInt64.add_assoc, UInt64.reduceAdd]
  rw [fb (source + 120) (fun i hi => fr _ (Or.inl (by rw [UInt64.toNat_add, ti i hi, e 120 (by decide)]; simp; omega))),
    fb (auth + 8) (fun i hi => fr _ (Or.inr (by rw [UInt64.toNat_add, ti i hi, ea]; simp; omega))),
    fb (source + 164) (fun i hi => fr _ (Or.inl (by rw [UInt64.toNat_add, ti i hi, e 164 (by decide)]; simp; omega))),
    fw (source + 209) (fun k hk => fr _ (Or.inl (by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
      rw [UInt64.toNat_add, e 209 (by decide)]; simp; omega))),
    f32 (source + 160) (fun k hk => fr _ (Or.inl (by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
      rw [UInt64.toNat_add, e 160 (by decide)]; simp; omega))),
    f32 (source + 197) (fun k hk => fr _ (Or.inl (by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
      rw [UInt64.toNat_add, e 197 (by decide)]; simp; omega)))]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

open LeanSVM.CPI in
/-- A `TransferChecked` call at stack frame `[b, sp)` laid out as lean-svm's helper lays it out (`cpiExecTC_ok'`),
succeeding under `TransferSpec`: `Moved`, in terms of the state `s` before the frame was written. -/
theorem invoke_transfer {s t s1 : SvmState} {tp source mint dest auth : AccountView} {b sp sig sl amt : UInt64}
    {dec : UInt8} {K : UInt64 × UInt64 × UInt64 × UInt64} {P : ByteArray → Prop}
    (hT : TransferSpec P s.cpiHandler K) (hh : t.cpiHandler = s.cpiHandler)
    (h : sysInvokeSignedC b (b + 104) 4 sig sl t = .ok 0 s1)
    (htp : AboveStack sp tp) (hsrc : AboveStack sp source) (hmint : AboveStack sp mint)
    (hdst : AboveStack sp dest) (hauth : AboveStack sp auth)
    (frame : ∀ x : UInt64, x.toNat < b.toNat ∨ sp.toNat ≤ x.toNat → t.mem x = s.mem x)
    (f0 : t.readU64 b = tp + 8) (f1 : t.readU64 (b + 24) = b + 328) (f2 : t.readU64 (b + 32) = 10)
    (f3 : t.mem (b + 328) = 12) (f4 : t.readU64 (b + 329) = amt) (f5 : t.mem (b + 337) = dec)
    (i0 : t.readU64 (b + 128) = source + 88) (i0l : t.readU64 (b + 120) = s.readU64 (source + 80))
    (i1k : t.readU64 (b + 160) = mint + 8) (i1d : t.readU64 (b + 184) = mint + 88)
    (i1l : t.readU64 (b + 176) = s.readU64 (mint + 80))
    (i2 : t.readU64 (b + 240) = dest + 88) (i2l : t.readU64 (b + 232) = s.readU64 (dest + 80))
    (i3k : t.readU64 (b + 272) = auth + 8)
    (l0 : t.readU64 (b + 112) = source + 72) (l2 : t.readU64 (b + 224) = dest + 72)
    (hprog : key s (tp + 8) = K) (hne : source ≠ dest)
    (hmax : s.readU64 (source + 80) ≤ 10485760 ∧ s.readU64 (dest + 80) ≤ 10485760)
    (hml : (s.readU64 (mint + 80)).toNat ≤ 10485760)
    (hP : P (bytesAt s.mem (mint + 88) (s.readU64 (mint + 80)).toNat)) :
    Moved s s1 b sp source mint dest auth amt dec := by
  have e (a : UInt64) (c d : UInt64) : a + c + d = a + (c + d) := UInt64.add_assoc _ _ _
  have r : ∀ p, memReadU64 t.mem p = t.readU64 p := fun _ => rfl
  have hinfos : (decodeCpiInvocation t.mem b (b + 104) 4 sig sl).infos =
      decodeCpiInfos t.mem (b + 104) 4 := rfl
  simp only [decodeCpiInfos, r, e, UInt64.reduceAdd] at hinfos
  rw [i0, i0l, i1k, i1d, i1l, i2, i2l, i3k, l0, l2] at hinfos
  have hT' : TransferSpec P t.cpiHandler K := hh ▸ hT
  obtain ⟨hs88, hs88'⟩ := hsrc.add 88 (by decide)
  obtain ⟨hm88, hm88'⟩ := hmint.add 88 (by decide)
  have hne' : source + 88 ≠ dest + 88 := fun h => hne (by
    have := congrArg (· - 88) h; simpa using this)
  have fr' : ∀ x : UInt64, sp.toNat ≤ x.toNat → t.mem x = s.mem x := fun x hx => frame x (Or.inr hx)
  have hPt : P (bytesAt t.mem (mint + 88) (s.readU64 (mint + 80)).toNat) := by
    obtain ⟨q1, q2⟩ := hmint
    have e88 : (mint + 88).toNat = mint.toNat + 88 := by rw [UInt64.toNat_add]; simp; omega
    rw [frame_bytes frame (by rw [e88]; omega)]
    exact hP
  have hd : (decodeCpiInvocation t.mem b (b + 104) 4 sig sl).dataPtr = b + 328 := by
    show memReadU64 t.mem (b + 24) = _; rw [r, f1]
  obtain ⟨c1, c2, cl, ci, cd, ca, cle, b1, b2, bn, ba, fr⟩ := sysInvoke_transfer hT' h rfl
    (by
      show key t (memReadU64 t.mem b) = _
      rw [r, f0, ← hprog]; unfold key
      simp only [e, UInt64.reduceAdd]
      rw [frame_word frame (by have := htp.add 8 (by decide); omega),
        frame_word frame (by have := htp.add 16 (by decide); omega),
        frame_word frame (by have := htp.add 24 (by decide); omega),
        frame_word frame (by have := htp.add 32 (by decide); omega)])
    (by show 10 ≤ memReadU64 t.mem (b + 32); rw [r, f2]; decide)
    (by show t.mem (memReadU64 t.mem (b + 24)) = 12; rw [r, f1, f3])
    hinfos hne' hmax hPt
  simp only [hd, e, UInt64.reduceAdd, tokBalance, tokAllowance] at c1 c2 cl ci cd ca cle b1 b2 bn ba fr
  rw [f4] at ca cle b1 b2 bn ba
  rw [f5] at cd
  have fb : ∀ a : UInt64, sp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 → bytesAt t.mem a 32 = bytesAt s.mem a 32 :=
    fun a ha => frame_bytes frame (by omega)
  have fw : ∀ a : UInt64, sp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 → t.readU64 a = s.readU64 a :=
    fun a ha => frame_word frame (by omega)
  have ee : ∀ (a : UInt64) (c d : UInt64), a + c + d = a + (c + d) := fun a c d => UInt64.add_assoc _ _ _
  obtain ⟨pA, pD, pN⟩ := paths_congr fr' hsrc hauth amt
  rw [fb _ (hsrc.add 88 (by decide)), fb _ (hmint.add 8 (by decide))] at c1
  rw [fb _ (hdst.add 88 (by decide)), fb _ (hmint.add 8 (by decide))] at c2
  rw [fr' _ (hmint.add 133 (by decide)).1] at ci
  rw [fr' _ (hmint.add 132 (by decide)).1] at cd
  rw [fw _ (hsrc.add 152 (by decide))] at cle b1
  rw [fw _ (hdst.add 152 (by decide))] at b2
  refine ⟨c1, c2, cl, ci, cd, ?_, cle, b1, b2, fun hn => ?_, fun ho => ?_, fun x hx hm => ?_⟩
  · exact pA.mp (by simpa only [ee, UInt64.reduceAdd] using ca)
  · obtain ⟨n1, n2, n3⟩ := bn (by simpa only [ee, UInt64.reduceAdd] using pN.mpr hn)
    rw [fw _ (hsrc.add 72 (by decide))] at n1 n2
    rw [fw _ (hdst.add 72 (by decide))] at n3
    exact ⟨n1, n2, n3⟩
  · have := ba (by simpa only [ee, UInt64.reduceAdd] using pD.mpr ho)
    rw [fw _ (hsrc.add 209 (by decide))] at this
    exact this
  · rw [fr x ?_]
    · exact frame x hx
    · intro hx'
      apply hm
      unfold XferMay at hx'
      simp only [ee, UInt64.reduceAdd, tokBalance, tokDelegate, tokAllowance] at hx'
      unfold MayAt
      rcases hx' with q | q | ⟨n, q⟩ | q | q
      · exact Or.inl q
      · exact Or.inr (Or.inl q)
      · exact Or.inr (Or.inr (Or.inl ⟨pN.mp (by simpa only [ee, UInt64.reduceAdd] using n), q⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl q)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr q)))

/-- `Moved` is a statement about the accounts only: memories that agree from `hi` up give the same `MayAt`. -/
theorem mayAt_congr {m1 m2 : Mem} {sp source dest : UInt64}
    (fr : ∀ x : UInt64, sp.toNat ≤ x.toNat → m1 x = m2 x)
    (hsrc : AboveStack sp source) (x : UInt64) :
    MayAt m1 source dest x ↔ MayAt m2 source dest x := by
  obtain ⟨-, -, pN⟩ := paths_congr fr hsrc hsrc 0
  unfold MayAt; rw [pN]

/-- `Moved` seen from an earlier state `s`, which the state `S` the call began in differs from only in the
stack between `lo` and `hi`: the frame grows to cover both. -/
theorem Moved.widen {s S s' : SvmState} {lo2 lo hi : UInt64} {source mint dest auth : Ptr}
    {amt : UInt64} {dec : UInt8}
    (hm : Moved S s' lo2 lo source mint dest auth amt dec)
    (frS : ∀ x : UInt64, x.toNat < lo.toNat ∨ hi.toNat ≤ x.toNat → S.mem x = s.mem x)
    (hlo : lo2.toNat ≤ lo.toNat) (hhi : lo.toNat ≤ hi.toNat)
    (hsrc : AboveStack hi source) (hmint : AboveStack hi mint) (hdst : AboveStack hi dest)
    (hauth : AboveStack hi auth) :
    Moved s s' lo2 hi source mint dest auth amt dec := by
  obtain ⟨c1, c2, cl, ci, cd, ca, cle, b1, b2, bn, ba, fr⟩ := hm
  have fr' : ∀ x : UInt64, hi.toNat ≤ x.toNat → S.mem x = s.mem x := fun x hx => frS x (Or.inr hx)
  have fb : ∀ a : UInt64, hi.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 → bytesAt S.mem a 32 = bytesAt s.mem a 32 :=
    fun a ha => frame_bytes frS (by omega)
  have fw : ∀ a : UInt64, hi.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 → S.readU64 a = s.readU64 a :=
    fun a ha => frame_word frS (by omega)
  obtain ⟨pA, pD, pN⟩ := paths_congr fr' hsrc hauth amt
  rw [fb _ (hsrc.add 88 (by decide)), fb _ (hmint.add 8 (by decide))] at c1
  rw [fb _ (hdst.add 88 (by decide)), fb _ (hmint.add 8 (by decide))] at c2
  rw [fw _ (hmint.add 80 (by decide))] at cl
  rw [fr' _ (hmint.add 133 (by decide)).1] at ci
  rw [fr' _ (hmint.add 132 (by decide)).1] at cd
  rw [pA] at ca
  rw [fw _ (hsrc.add 152 (by decide))] at cle b1
  rw [fw _ (hdst.add 152 (by decide))] at b2
  rw [pN, fw _ (hsrc.add 72 (by decide)), fw _ (hdst.add 72 (by decide))] at bn
  rw [pD, fw _ (hsrc.add 209 (by decide))] at ba
  refine ⟨c1, c2, cl, ci, cd, ca, cle, b1, b2, bn, ba, fun x hx hm => ?_⟩
  have hm' : ¬ MayAt S.mem source dest x := by rwa [mayAt_congr fr' hsrc]
  rcases Nat.lt_or_ge x.toNat lo.toNat with hl | hl
  · have hx' : x.toNat < lo2.toNat := by rcases hx with hx | hx <;> omega
    exact (fr x (Or.inl hx') hm').trans (frS x (Or.inl hl))
  · rcases hx with hx | hx
    · exact absurd (Nat.lt_of_lt_of_le hx hlo) (Nat.not_lt.mpr hl)
    · exact (fr x (Or.inr (by omega)) hm').trans (frS x (Or.inr hx))

open LeanSVM.CPI in
/-- lean-svm's `TransferChecked` call from its entry state `S` (the four accounts at `accs`), under
`TransferSpec`: `Moved`, with its 344-byte frame below the stack pointer; and under Agave's signer rule, if the
caller does not hold the authority's signature, the seed groups passed derive the authority's address. -/
theorem cpiExecTC_moved {tp source mint dest auth : AccountView} {accs amt sig : UInt64} {dec : UInt8}
    {S s' : SvmState} {u : Unit} {K : UInt64 × UInt64 × UInt64 × UInt64} {P : ByteArray → Prop}
    (hsp : 344 ≤ S.stackSp.toNat)
    (htp : AboveStack S.stackSp tp) (hsrc : AboveStack S.stackSp source) (hmint : AboveStack S.stackSp mint)
    (hdst : AboveStack S.stackSp dest) (hauth : AboveStack S.stackSp auth)
    (a0 : S.readU64 (accs + 0) = source) (a1 : S.readU64 (accs + 8) = mint) (a2 : S.readU64 (accs + 16) = dest)
    (a3 : S.readU64 (accs + 24) = auth)
    (hT : TransferSpec P S.cpiHandler K) (hprog : key S (tp + 8) = K) (hne : source ≠ dest)
    (hmax : S.readU64 (source + 80) ≤ 10485760 ∧ S.readU64 (dest + 80) ≤ 10485760)
    (hml : (S.readU64 (mint + 80)).toNat ≤ 10485760)
    (hP : P (bytesAt S.mem (mint + 88) (S.readU64 (mint + 80)).toNat))
    (h : cpiExecTC tp accs amt dec sig S = .ok u s') :
    Moved S s' (S.stackSp - 344) S.stackSp source mint dest auth amt dec ∧
    ∃ t : SvmState, (∀ x : UInt64, x.toNat < (S.stackSp - 344).toNat ∨ S.stackSp.toNat ≤ x.toNat →
        t.mem x = S.mem x) ∧
      ∀ (cs : ByteArray → Prop) (progId : ByteArray), AgaveSigners S.cpiHandler cs progId →
        ¬ cs (bytesAt S.mem (auth + 8) 32) →
        ∃ g ∈ decodeSeeds t.mem sig (if sig == 0 then (0 : UInt64) else 1).toNat,
          createProgramAddress g progId = some (bytesAt S.mem (auth + 8) 32) := by
  obtain ⟨t, hh, -, fr, f0, f6, f7, f1, f2, f3, f4, f5, i0, i0l, i1k, i1d, i1l, i2, i2l, i3k, l0, l2, m3k, m3s,
    heq⟩ := cpiExecTC_ok' hsp htp hsrc hmint hdst hauth a0 a1 a2 a3 h
  rw [UInt64.add_zero] at f0
  refine ⟨invoke_transfer hT hh heq htp hsrc hmint hdst hauth fr f0 f1 f2 f3 f4 f5 i0 i0l i1k i1d i1l i2 i2l
    i3k l0 l2 hprog hne hmax hml hP, t, fr, fun cs progId hA hns => ?_⟩
  have hkey : bytesAt t.mem (auth + 8) 32 = bytesAt S.mem (auth + 8) 32 :=
    frame_bytes fr (by have := hauth.add 8 (by decide); omega)
  rw [← hkey] at hns ⊢
  refine sysInvokeSignedC_signer_derived (hh ▸ hA) heq ?_ hns
  have r : ∀ p, memReadU64 t.mem p = t.readU64 p := fun _ => rfl
  show _ ∈ List.map _ (List.filter _ (decodeMetas t.mem (memReadU64 t.mem (S.stackSp - 344 + 8))
    (memReadU64 t.mem (S.stackSp - 344 + 16)).toNat))
  rw [r, r, f6, f7]
  let m3 : Meta := ⟨t.readU64 (S.stackSp - 344 + 40 + 16 + 16 + 16), t.mem (S.stackSp - 344 + 40 + 16 + 16 + 16 + 8) != 0,
    t.mem (S.stackSp - 344 + 40 + 16 + 16 + 16 + 9) != 0⟩
  have hm : m3 ∈ decodeMetas t.mem (S.stackSp - 344 + 40) (4 : UInt64).toNat := by
    show m3 ∈ decodeMetas t.mem _ 4
    simp only [decodeMetas, List.mem_cons]; right; right; right; left; rfl
  have hs : m3.isSigner = true := by
    show (t.mem (S.stackSp - 344 + 40 + 16 + 16 + 16 + 9) != 0) = true
    simp only [UInt64.add_assoc, UInt64.reduceAdd]; rw [m3s]; decide
  have hk : bytesAt t.mem m3.keyPtr 32 = bytesAt t.mem (auth + 8) 32 := by
    show bytesAt t.mem (t.readU64 (S.stackSp - 344 + 40 + 16 + 16 + 16)) 32 = _
    simp only [UInt64.add_assoc, UInt64.reduceAdd]; rw [m3k]
  exact List.mem_map.mpr ⟨m3, List.mem_filter.mpr ⟨hm, hs⟩, hk⟩

open LeanSVM.CPI in
/-- lean-svm's `tokenTransferChecked` (no signer seeds), under `TransferSpec`: what `Moved` says, with the
call's 376 bytes of stack below the stack pointer the only other bytes written. -/
theorem tokenTransferChecked_moved {tp source mint dest auth : AccountView} {amt : UInt64} {dec : UInt8}
    {s s' : SvmState} {u : Unit} {K : UInt64 × UInt64 × UInt64 × UInt64} {P : ByteArray → Prop}
    (hsp : 376 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp source) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dest) (hauth : AboveStack s.stackSp auth)
    (hT : TransferSpec P s.cpiHandler K) (hprog : key s (tp + 8) = K) (hne : source ≠ dest)
    (hmax : s.readU64 (source + 80) ≤ 10485760 ∧ s.readU64 (dest + 80) ≤ 10485760)
    (hml : (s.readU64 (mint + 80)).toNat ≤ 10485760)
    (hP : P (bytesAt s.mem (mint + 88) (s.readU64 (mint + 80)).toNat))
    (h : tokenTransferChecked tp source mint dest auth amt dec s = .ok u s') :
    Moved s s' (s.stackSp - 376) s.stackSp source mint dest auth amt dec ∧
      s'.stackSp = s.stackSp - 376 ∧ s'.cpiHandler = s.cpiHandler := by
  have hbN : (s.stackSp - 32).toNat + 32 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hbR : (s.stackSp - 32).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := htp; omega
  rw [tokenTransferChecked_eq] at h
  unfold stackAlloc storeU64 at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawStoreU64, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawStoreU64, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawStoreU64, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawStoreU64, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  obtain ⟨S1, hS1, h⟩ : ∃ S1 : SvmState, S1 = (((({ s with stackSp := s.stackSp - 32 } : SvmState).writeU64
      (s.stackSp - 32 + 0) source).writeU64 (s.stackSp - 32 + 8) mint).writeU64 (s.stackSp - 32 + 16) dest).writeU64
      (s.stackSp - 32 + 24) auth ∧ cpiExecTC tp (s.stackSp - 32) amt dec 0 S1 = .ok u s' := ⟨_, rfl, h⟩
  have frS : ∀ x : UInt64, x.toNat < (s.stackSp - 32).toNat ∨ s.stackSp.toNat ≤ x.toNat → S1.mem x = s.mem x := by
    intro x hx
    rw [← hbN] at hx
    rw [hS1]; simp (disch := frame_disch) only [m_w64_out]
  have hsp' : (s.stackSp - 32).toNat ≤ s.stackSp.toNat := by omega
  have hsS : S1.stackSp = s.stackSp - 32 := by rw [hS1]; simp
  have hsp'' : S1.stackSp.toNat ≤ s.stackSp.toNat := hsS ▸ hsp'
  have fw : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 → S1.readU64 a = s.readU64 a :=
    fun a ha => frame_word frS (by omega)
  have hm := cpiExecTC_moved (S := S1) (by rw [hsS]; omega) (htp.mono hsp'') (hsrc.mono hsp'')
    (hmint.mono hsp'') (hdst.mono hsp'') (hauth.mono hsp'')
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off])
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off])
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off])
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same])
    (by rw [hS1]; simpa using hT)
    (by rw [← hprog]; unfold key; simp only [UInt64.add_assoc, UInt64.reduceAdd]
        rw [fw _ (htp.add 8 (by decide)), fw _ (htp.add 16 (by decide)), fw _ (htp.add 24 (by decide)),
          fw _ (htp.add 32 (by decide))])
    hne
    (by rw [fw _ (hsrc.add 80 (by decide)), fw _ (hdst.add 80 (by decide))]; exact hmax)
    (by rw [fw _ (hmint.add 80 (by decide))]; exact hml)
    (by
      rw [fw _ (hmint.add 80 (by decide))]
      obtain ⟨q1, q2⟩ := hmint
      have e88 : (mint + 88).toNat = mint.toNat + 88 := by rw [UInt64.toNat_add]; simp; omega
      rw [frame_bytes frS (by rw [e88]; omega)]; exact hP)
    h
  have hf := cpiExecTC_fields (s := S1) (by rw [hsS]; omega) (htp.mono hsp'') (hsrc.mono hsp'')
    (hmint.mono hsp'') (hdst.mono hsp'') (hauth.mono hsp'')
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off])
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off])
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off])
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same]) h
  have e : s.stackSp - 32 - 344 = s.stackSp - 376 := by
    rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl
  have h376 : (s.stackSp - 376).toNat + 376 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  have hhS : S1.cpiHandler = s.cpiHandler := by rw [hS1]; simp
  have hm1 := hm.1
  rw [hsS, e] at hm1
  rw [hsS, hhS, e] at hf
  exact ⟨hm1.widen frS (by omega) (by omega) hsrc hmint hdst hauth, hf⟩


open LeanSVM.CPI in
set_option maxHeartbeats 1000000 in
/-- lean-svm's `tokenTransferCheckedSigned` (the program signs for `pda` with seeds `[tag, key at keySeed, bump]`),
under `TransferSpec`: what `Moved` says, with the call's 448 bytes of stack the only other bytes written; and
under Agave's signer rule, if the caller does not hold `pda`'s signature, `pda` is the address those seeds derive
with the caller's program id. -/
theorem tokenTransferCheckedSigned_moved {tp source mint dest pda : AccountView} {amt : UInt64} {dec : UInt8}
    {tag : UInt32} {keySeed : Ptr} {bump : UInt8} {s s' : SvmState} {u : Unit}
    {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hsp : 448 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp source) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dest) (hpda : AboveStack s.stackSp pda) (hks : AboveStack s.stackSp keySeed)
    {P : ByteArray → Prop}
    (hT : TransferSpec P s.cpiHandler K) (hprog : key s (tp + 8) = K) (hne : source ≠ dest)
    (hmax : s.readU64 (source + 80) ≤ 10485760 ∧ s.readU64 (dest + 80) ≤ 10485760)
    (hml : (s.readU64 (mint + 80)).toNat ≤ 10485760)
    (hP : P (bytesAt s.mem (mint + 88) (s.readU64 (mint + 80)).toNat))
    (h : tokenTransferCheckedSigned tp source mint dest pda amt dec tag keySeed bump s = .ok u s') :
    Moved s s' (s.stackSp - 448) s.stackSp source mint dest pda amt dec ∧
    (∀ (cs : ByteArray → Prop) (progId : ByteArray), AgaveSigners s.cpiHandler cs progId →
      ¬ cs (bytesAt s.mem (pda + 8) 32) →
      createProgramAddress [tagBytes tag, bytesAt s.mem keySeed 32, ⟨#[bump]⟩] progId =
        some (bytesAt s.mem (pda + 8) 32)) ∧
    s'.stackSp = s.stackSp - 448 ∧ s'.cpiHandler = s.cpiHandler := by
  have h448 : (s.stackSp - 448).toNat + 448 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  have e : s.stackSp - 104 - 344 = s.stackSp - 448 := by
    rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl
  rw [tokenTransferCheckedSigned_eq] at h
  unfold stackAlloc storeU64 storeU32 storeU8 at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  have hbN : (s.stackSp - 104).toNat + 104 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hbR : (s.stackSp - 104).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := htp; omega
  rw [← e] at h448 ⊢
  generalize s.stackSp - 104 = b at h hbN hbR h448 ⊢
  repeat
    obtain ⟨_, _, h1, h⟩ := bind_ok h
    simp only [rawStoreU64, rawStoreU32, rawStoreU8, SvmStep.ok.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
  have hsp' : b.toNat ≤ s.stackSp.toNat := by omega
  obtain ⟨S1, hS1, h⟩ : ∃ S1 : SvmState, S1 = _ ∧ cpiExecTC tp b amt dec (b + 88) S1 = .ok u s' := ⟨_, rfl, h⟩
  have fact (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      b.toNat + 104 ≤ (a + c).toNat ∧ (a + c).toNat + 8 < 2 ^ 64 := by
    obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add]; omega
  have frS : ∀ x : UInt64, x.toNat < b.toNat ∨ s.stackSp.toNat ≤ x.toNat → S1.mem x = s.mem x := by
    intro x hx; rw [← hbN] at hx; rw [hS1]
    simp (disch := frame_disch) only [m_w64_out, m_w8_out, m_w32_out]
  have fw : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 → S1.readU64 a = s.readU64 a :=
    fun a ha => frame_word frS (by omega)
  have fb : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 → bytesAt S1.mem a 32 = bytesAt s.mem a 32 :=
    fun a ha => frame_bytes frS (by omega)
  have hsS : S1.stackSp = b := by rw [hS1]; simp
  have hsp'' : S1.stackSp.toNat ≤ s.stackSp.toNat := hsS ▸ hsp'
  have hf := cpiExecTC_fields (s := S1) (by rw [hS1]; simp; omega) (htp.mono hsp'') (hsrc.mono hsp'')
    (hmint.mono hsp'') (hdst.mono hsp'') (hpda.mono hsp'')
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off])
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off])
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off])
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]) h
  have hm := cpiExecTC_moved (S := S1) (by rw [hS1]; simp; omega) (htp.mono hsp'') (hsrc.mono hsp'')
    (hmint.mono hsp'') (hdst.mono hsp'') (hpda.mono hsp'')
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off])
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off])
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off])
    (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off])
    (K := K) (by rw [hS1]; simpa using hT)
    (by rw [← hprog]; unfold key; simp only [UInt64.add_assoc, UInt64.reduceAdd]
        rw [fw _ (htp.add 8 (by decide)), fw _ (htp.add 16 (by decide)), fw _ (htp.add 24 (by decide)),
          fw _ (htp.add 32 (by decide))])
    hne (by rw [fw _ (hsrc.add 80 (by decide)), fw _ (hdst.add 80 (by decide))]; exact hmax)
    (by rw [fw _ (hmint.add 80 (by decide))]; exact hml)
    (by
      rw [fw _ (hmint.add 80 (by decide))]
      obtain ⟨q1, q2⟩ := hmint
      have e88 : (mint + 88).toNat = mint.toNat + 88 := by rw [UInt64.toNat_add]; simp; omega
      rw [frame_bytes frS (by rw [e88]; omega)]; exact hP) h
  have hhS : S1.cpiHandler = s.cpiHandler := by rw [hS1]; simp
  rw [hsS] at hm
  obtain ⟨hm1, t, frT, hpd⟩ := hm
  have hhS' : S1.cpiHandler = s.cpiHandler := by rw [hS1]; simp
  rw [hsS, hhS'] at hf
  refine ⟨hm1.widen frS (by omega) hsp' hsrc hmint hdst hpda, fun cs progId hA hns => ?_, hf⟩
  rw [← fb _ (hpda.add 8 (by decide))] at hns ⊢
  obtain ⟨g, hg, hd⟩ := hpd cs progId (hhS ▸ hA) hns
  have h88 : (b + 88 == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_add]; simp; omega
  have frTS : ∀ a : UInt64, b.toNat ≤ a.toNat → t.mem a = S1.mem a := fun a ha => frT a (Or.inr ha)
  have rT : ∀ c : UInt64, c.toNat < 4000 → t.readU64 (b + c) = S1.readU64 (b + c) := fun c hc =>
    readU64_congr fun k hk => frTS _ (by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this; rw [UInt64.toNat_add, UInt64.toNat_add]; omega)
  simp only [h88, Bool.false_eq_true, ite_false, UInt64.reduceToNat] at hg
  simp only [decodeSeeds, decodeSeedGroup.readU64m, List.mem_singleton, readU64_mk, UInt64.add_assoc,
    UInt64.reduceAdd] at hg
  have peel : ∀ c : UInt64, c.toNat < 4000 → t.readU64 (b + c) = S1.readU64 (b + c) := rT
  rw [peel 88 (by decide), peel 96 (by decide)] at hg
  have r88 : S1.readU64 (b + 88) = b + 40 := by
    rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have r96 : S1.readU64 (b + 96) = 3 := by
    rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  rw [r88, r96] at hg
  simp only [UInt64.reduceToNat, decodeSeedGroup, decodeSeedGroup.readU64m, readU64_mk, UInt64.add_assoc,
    UInt64.reduceAdd] at hg
  rw [peel 40 (by decide), peel 48 (by decide), peel 56 (by decide), peel 64 (by decide), peel 72 (by decide),
    peel 80 (by decide)] at hg
  have rs : S1.readU64 (b + 40) = b + 32 ∧ S1.readU64 (b + 48) = 4 ∧ S1.readU64 (b + 56) = keySeed ∧
      S1.readU64 (b + 64) = 32 ∧ S1.readU64 (b + 72) = b + 36 ∧ S1.readU64 (b + 80) = 1 := by
    rw [hS1]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  rw [rs.1, rs.2.1, rs.2.2.1, rs.2.2.2.1, rs.2.2.2.2.1, rs.2.2.2.2.2] at hg
  simp only [UInt64.reduceToNat] at hg
  rw [show min 4 33 = 4 from rfl, show min 32 33 = 32 from rfl, show min 1 33 = 1 from rfl] at hg
  subst hg
  have hsN : S1.stackSp.toNat = b.toNat := by rw [hsS]
  have hk1 : bytesAt t.mem keySeed 32 = bytesAt s.mem keySeed 32 := by
    rw [frame_bytes frT (by have := hks.add 0 (by decide); rw [UInt64.add_zero] at this; omega)]
    exact fb _ (by have := hks.add 0 (by decide); rw [UInt64.add_zero] at this; exact this)
  have hk0 : bytesAt t.mem (b + 32) 4 = tagBytes tag := by
    rw [bytesAt_four]; simp only [UInt64.add_assoc, UInt64.reduceAdd]
    have m : ∀ c : UInt64, c.toNat < 4000 → t.mem (b + c) = S1.mem (b + c) := fun c hc =>
      frTS _ (by rw [UInt64.toNat_add]; omega)
    rw [m 32 (by decide), m 33 (by decide), m 34 (by decide), m 35 (by decide), hS1]
    simp (disch := frame_disch) only [m_w64_off, m_w8_off, m_w32_b0, m_w32_b1, m_w32_b2, m_w32_b3]
    rfl
  have hk2 : bytesAt t.mem (b + 36) 1 = ⟨#[bump]⟩ := by
    rw [bytesAt_one, frTS _ (by rw [UInt64.toNat_add]; simp; omega), hS1]
    simp (disch := frame_disch) only [m_w64_off, mem_writeU8_self]
  rw [hk0, hk1, hk2] at hd
  exact hd

/-! ## A transfer as the instructions' proofs use it -/

/-- The `w` bytes at `a` miss the `n` bytes at `b` (on the numbers the words stand for). -/
theorem toNat_toUInt64_lt {k : Nat} (h : k < 2 ^ 64) : k.toUInt64.toNat = k := by simp; omega

def Miss (a : UInt64) (w : Nat) (b : UInt64) (n : Nat) : Prop := a.toNat + w ≤ b.toNat ∨ b.toNat + n ≤ a.toNat

/-- The `w` bytes at `a` are none of those a transfer from the account at `src` to the one at `dst` may change,
on any path: both lamports, both balances, the source's delegate option and allowance. -/
def Clear (a : UInt64) (w : Nat) (src dst : UInt64) : Prop :=
  Miss a w (src + 72) 8 ∧ Miss a w (dst + 72) 8 ∧ Miss a w (src + 152) 8 ∧ Miss a w (dst + 152) 8 ∧
  Miss a w (src + 160) 36 ∧ Miss a w (src + 209) 8

theorem not_mayAt {mem : Mem} {src dst a : UInt64} {w : Nat} (hc : Clear a w src dst)
    (hs : src.toNat + 217 < 2 ^ 64) (hd : dst.toNat + 160 < 2 ^ 64) (ha : a.toNat + w < 2 ^ 64)
    (k : Nat) (hk : k < w) : ¬ MayAt mem src dst (a + k.toUInt64) := by
  have ek : (a + k.toUInt64).toNat = a.toNat + k := by
    rw [UInt64.toNat_add, toNat_toUInt64_lt (by omega)]; omega
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  unfold Miss at c1 c2 c3 c4 c5 c6
  have e : ∀ (b : UInt64) (c : UInt64), b.toNat + c.toNat < 2 ^ 64 → (b + c).toNat = b.toNat + c.toNat :=
    fun b c h => by rw [UInt64.toNat_add]; omega
  rw [e src 72 (by simp; omega)] at c1; rw [e dst 72 (by simp; omega)] at c2
  rw [e src 152 (by simp; omega)] at c3; rw [e dst 152 (by simp; omega)] at c4
  rw [e src 160 (by simp; omega)] at c5; rw [e src 209 (by simp; omega)] at c6
  intro hm
  unfold MayAt In at hm
  rw [ek, e src 72 (by simp; omega), e dst 72 (by simp; omega), e src 152 (by simp; omega),
    e dst 152 (by simp; omega), e src 160 (by simp; omega), e src 209 (by simp; omega)] at hm
  simp only [UInt64.reduceToNat] at hm c1 c2 c3 c4 c5 c6
  rcases hm with q | q | ⟨-, q | q⟩ | q | q <;> omega

/-- A byte clear of a transfer's accounts is none it may change. -/
theorem not_mayAt1 {mem : Mem} {src dst x : UInt64} (hc : Clear x 1 src dst)
    (hs : src.toNat + 217 < 2 ^ 64) (hd : dst.toNat + 160 < 2 ^ 64) : ¬ MayAt mem src dst x := by
  have := not_mayAt (mem := mem) hc hs hd (a := x)
  by_cases hx : x.toNat + 1 < 2 ^ 64
  · simpa using this hx 0 (by omega)
  · intro hm
    have hx' : x.toNat = 2 ^ 64 - 1 := by have := x.toNat_lt; omega
    have e : ∀ c : UInt64, c.toNat < 217 → (src + c).toNat = src.toNat + c.toNat := fun c hc' => by
      rw [UInt64.toNat_add]; omega
    have f : ∀ c : UInt64, c.toNat < 160 → (dst + c).toNat = dst.toNat + c.toNat := fun c hc' => by
      rw [UInt64.toNat_add]; omega
    unfold MayAt In at hm
    rw [e 152 (by decide), f 152 (by decide), e 72 (by decide), f 72 (by decide), e 160 (by decide),
      e 209 (by decide)] at hm
    simp only [UInt64.reduceToNat] at hm
    rcases hm with q | q | ⟨-, q | q⟩ | q | q <;> omega

/-- A token transfer of `amt` from the account at `src` to the one at `dst`, authorised by the one at `auth`,
seen from the state before (`s`) and after (`t`): the stack pointer went down by at most 448, the call handler is
the same; the balances moved by exactly `amt`; if the source is native (wrapped SOL), both accounts' lamports
moved by `amt`; if the authority is the source's delegate (the delegate path), the allowance fell by `amt`; and
no other byte above the stack changed except those `MayAt` names (the source's delegate option among them,
which the delegate path may clear). Holds with `amt = 0` of not calling at all. -/
def Xfer (s t : SvmState) (src dst auth : Ptr) (amt : UInt64) : Prop :=
  s.stackSp.toNat ≤ t.stackSp.toNat + 448 ∧ t.stackSp.toNat ≤ s.stackSp.toNat ∧ t.cpiHandler = s.cpiHandler ∧
  (t.readU64 (src + 152)).toNat + amt.toNat = (s.readU64 (src + 152)).toNat ∧
  (t.readU64 (dst + 152)).toNat = (s.readU64 (dst + 152)).toNat + amt.toNat ∧
  (NativeAcct s.mem (src + 88) →
    (t.readU64 (src + 72)).toNat + amt.toNat = (s.readU64 (src + 72)).toNat ∧
    (t.readU64 (dst + 72)).toNat = (s.readU64 (dst + 72)).toNat + amt.toNat) ∧
  (DelegatePath s.mem (src + 88) (auth + 8) →
    (t.readU64 (src + 209)).toNat + amt.toNat = (s.readU64 (src + 209)).toNat) ∧
  ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → ¬ MayAt s.mem src dst x → t.mem x = s.mem x

theorem Xfer.refl (s : SvmState) (src dst auth : Ptr) : Xfer s s src dst auth 0 :=
  ⟨by omega, Nat.le_refl _, rfl, by simp, by simp, fun _ => ⟨by simp, by simp⟩, fun _ => by simp,
    fun _ _ _ => rfl⟩

/-- What a transfer's call checked of the mint: both accounts are of it, it is initialized (at least 82 bytes),
its decimals are `dec`. -/
def XferMint (s : SvmState) (src mint dst : Ptr) (dec : UInt8) : Prop :=
  bytesAt s.mem (src + 88) 32 = bytesAt s.mem (mint + 8) 32 ∧
  bytesAt s.mem (dst + 88) 32 = bytesAt s.mem (mint + 8) 32 ∧
  82 ≤ s.readU64 (mint + 80) ∧ s.mem (mint + 133) = 1 ∧ s.mem (mint + 132) = dec

/-- What a transfer's call checked: `XferMint`, and the authority is the source's delegate with allowance for
`amt` or, if not its delegate, its owner. -/
def XferChecked (s : SvmState) (src mint dst auth : Ptr) (amt : UInt64) (dec : UInt8) : Prop :=
  XferMint s src mint dst dec ∧ AuthOk s.mem (src + 88) (auth + 8) amt

/-- `XferMint` reads only the two accounts' mint fields and the mint's length, `is_initialized` and decimals;
memories that agree there agree on it. -/
theorem XferMint.back {s t : SvmState} {src mint dst : UInt64} {dec : UInt8} (C : XferMint t src mint dst dec)
    (hag : ∀ x : UInt64, In x (src + 88) 32 ∨ In x (dst + 88) 32 ∨ In x (mint + 8) 32 ∨ In x (mint + 80) 8 ∨
      In x (mint + 132) 2 → t.mem x = s.mem x)
    (hs : src.toNat + 120 < 2 ^ 64) (hd : dst.toNat + 120 < 2 ^ 64) (hm : mint.toNat + 134 < 2 ^ 64) :
    XferMint s src mint dst dec := by
  obtain ⟨c1, c2, cl, ci, cd⟩ := C
  have e : ∀ (a : UInt64) (c : Nat), a.toNat + c < 2 ^ 64 → (a + c.toUInt64).toNat = a.toNat + c :=
    fun a c h => by rw [UInt64.toNat_add, toNat_toUInt64_lt (by omega)]; omega
  have ea : ∀ (a c : UInt64), a.toNat + c.toNat < 2 ^ 64 → (a + c).toNat = a.toNat + c.toNat :=
    fun a c h => by rw [UInt64.toNat_add]; omega
  have b32 : ∀ a : UInt64, a.toNat + 32 < 2 ^ 64 →
      (∀ x : UInt64, In x a 32 → t.mem x = s.mem x) → bytesAt t.mem a 32 = bytesAt s.mem a 32 :=
    fun a ha h => bytesAt_congr fun i hi => h _ ⟨by rw [e a i (by omega)]; omega, by rw [e a i (by omega)]; omega⟩
  have hS := b32 (src + 88) (by rw [ea _ 88 (by simp; omega)]; simp; omega) fun x hx => hag x (Or.inl hx)
  have hD := b32 (dst + 88) (by rw [ea _ 88 (by simp; omega)]; simp; omega) fun x hx => hag x (Or.inr (Or.inl hx))
  have hM := b32 (mint + 8) (by rw [ea _ 8 (by simp; omega)]; simp; omega)
    fun x hx => hag x (Or.inr (Or.inr (Or.inl hx)))
  have e80 : (mint + 80).toNat = mint.toNat + 80 := by rw [ea _ 80 (by simp; omega)]; simp
  have e132 : (mint + 132).toNat = mint.toNat + 132 := by rw [ea _ 132 (by simp; omega)]; simp
  have e133 : (mint + 133).toNat = mint.toNat + 133 := by rw [ea _ 133 (by simp; omega)]; simp
  have hL : t.readU64 (mint + 80) = s.readU64 (mint + 80) := readU64_congr fun k hk => by
    have := UInt64.lt_iff_toNat_lt.mp hk; simp only [UInt64.reduceToNat] at this
    exact hag _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [ea (mint + 80) k (by rw [e80]; omega), e80]; omega,
      by rw [ea (mint + 80) k (by rw [e80]; omega), e80]; omega⟩))))
  have h132 := hag (mint + 132) (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
  have h133 := hag (mint + 133) (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [e133, e132]; omega,
    by rw [e133, e132]; omega⟩))))
  rw [hS, hM] at c1; rw [hD, hM] at c2; rw [hL] at cl; rw [h133] at ci; rw [h132] at cd
  exact ⟨c1, c2, cl, ci, cd⟩

/-- The `n` bytes at `a`, above the stack and clear of the transfer, are as they were. -/
theorem Xfer.bytes {s t : SvmState} {src dst auth amt a : UInt64} {n : Nat} (X : Xfer s t src dst auth amt)
    (h0 : s.stackSp.toNat ≤ a.toNat) (hc : Clear a n src dst) (ha : a.toNat + n < 2 ^ 64)
    (hs : src.toNat + 217 < 2 ^ 64) (hd : dst.toNat + 160 < 2 ^ 64) :
    bytesAt t.mem a n = bytesAt s.mem a n :=
  bytesAt_congr fun i hi => X.2.2.2.2.2.2.2 _
    (by rw [UInt64.toNat_add, toNat_toUInt64_lt (by omega)]; omega)
    (not_mayAt hc hs hd ha i hi)

/-- A byte above the stack and clear of the transfer is as it was (no bound on where it is). -/
theorem Xfer.mem1 {s t : SvmState} {src dst auth amt x : UInt64} (X : Xfer s t src dst auth amt)
    (h0 : s.stackSp.toNat ≤ x.toNat) (hc : Clear x 1 src dst)
    (hs : src.toNat + 217 < 2 ^ 64) (hd : dst.toNat + 160 < 2 ^ 64) : t.mem x = s.mem x :=
  X.2.2.2.2.2.2.2 x h0 (not_mayAt1 hc hs hd)

/-- A word above the stack and clear of the transfer reads the same after it. -/
theorem Xfer.rd {s t : SvmState} {src dst auth amt a : UInt64} (X : Xfer s t src dst auth amt)
    (h0 : s.stackSp.toNat ≤ a.toNat) (hc : Clear a 8 src dst) (ha : a.toNat + 8 < 2 ^ 64)
    (hs : src.toNat + 217 < 2 ^ 64) (hd : dst.toNat + 160 < 2 ^ 64) :
    t.readU64 a = s.readU64 a :=
  readU64_congr fun k hk => by
    have hk' := UInt64.lt_iff_toNat_lt.mp hk
    simp only [UInt64.reduceToNat] at hk'
    have := X.2.2.2.2.2.2.2 (a + (k.toNat).toUInt64)
      (by rw [UInt64.toNat_add, toNat_toUInt64_lt (by omega)]; omega)
      (not_mayAt hc hs hd ha k.toNat hk')
    simpa using this

/-- A byte above the stack and clear of the transfer is as it was. -/
theorem Xfer.byte {s t : SvmState} {src dst auth amt a : UInt64} (X : Xfer s t src dst auth amt)
    (h0 : s.stackSp.toNat ≤ a.toNat) (hc : Clear a 1 src dst) (ha : a.toNat + 1 < 2 ^ 64)
    (hs : src.toNat + 217 < 2 ^ 64) (hd : dst.toNat + 160 < 2 ^ 64) :
    t.mem a = s.mem a := by
  have := X.2.2.2.2.2.2.2 (a + (0 : Nat).toUInt64) (by simpa using h0) (not_mayAt hc hs hd ha 0 (by omega))
  simpa using this

/-- The 32-bit word at `a`, above the stack and clear of the transfer, is as it was. -/
theorem Xfer.rd32 {s t : SvmState} {src dst auth amt a : UInt64} (X : Xfer s t src dst auth amt)
    (h0 : s.stackSp.toNat ≤ a.toNat) (hc : Clear a 4 src dst) (ha : a.toNat + 4 < 2 ^ 64)
    (hs : src.toNat + 217 < 2 ^ 64) (hd : dst.toNat + 160 < 2 ^ 64) :
    rd32 t.mem a = rd32 s.mem a :=
  rd32_congr fun k hk => by
    have hk' := UInt64.lt_iff_toNat_lt.mp hk
    simp only [UInt64.reduceToNat] at hk'
    have := X.2.2.2.2.2.2.2 (a + (k.toNat).toUInt64)
      (by rw [UInt64.toNat_add, toNat_toUInt64_lt (by omega)]; omega)
      (not_mayAt hc hs hd ha k.toNat hk')
    simpa using this

/-- Whether an account is native reads only its `is_native` tag; after a transfer clear of that tag, it is as it
was, and so is what a later transfer from it may change. -/
theorem Xfer.native {s t : SvmState} {src dst auth amt src' : UInt64} (X : Xfer s t src dst auth amt)
    (h3 : s.stackSp.toNat ≤ (src' + 88 + tokNative).toNat) (c3 : Clear (src' + 88 + tokNative) 4 src dst)
    (a3 : (src' + 88 + tokNative).toNat + 4 < 2 ^ 64)
    (hs : src.toNat + 217 < 2 ^ 64) (hd : dst.toNat + 160 < 2 ^ 64) :
    (NativeAcct t.mem (src' + 88) ↔ NativeAcct s.mem (src' + 88)) ∧
    ∀ dst', MayAt t.mem src' dst' = MayAt s.mem src' dst' := by
  have pN : NativeAcct t.mem (src' + 88) ↔ NativeAcct s.mem (src' + 88) := by
    unfold NativeAcct; rw [X.rd32 h3 c3 a3 hs hd]
  exact ⟨pN, fun dst' => funext fun x => by unfold MayAt; rw [propext pN]⟩

/-- `Moved` above the stack, as an `Xfer` and what the call checked. -/
theorem Moved.xfer {s s' : SvmState} {lo : UInt64} {source mint dest auth amt : UInt64} {dec : UInt8}
    (hm : Moved s s' lo s.stackSp source mint dest auth amt dec)
    (hsp : s.stackSp.toNat ≤ s'.stackSp.toNat + 448) (hsp' : s'.stackSp.toNat ≤ s.stackSp.toNat)
    (hh : s'.cpiHandler = s.cpiHandler) :
    Xfer s s' source dest auth amt ∧ XferChecked s source mint dest auth amt dec := by
  obtain ⟨c1, c2, cl, ci, cd, ca, cle, b1, b2, bn, ba, fr⟩ := hm
  refine ⟨⟨hsp, hsp', hh, by omega, b2, fun hn => ?_, fun ho => ?_, fun x hx hm => fr x (Or.inr hx) hm⟩,
    ⟨c1, c2, cl, ci, cd⟩, ca⟩
  · obtain ⟨n1, n2, n3⟩ := bn hn; exact ⟨by omega, n3⟩
  · have := ba ho
    rcases ca with ⟨-, d⟩ | ⟨nd, -⟩
    · have e : source + 88 + tokAllowance = source + 209 := by simp [tokAllowance, UInt64.add_assoc]
      rw [e] at d
      have d' : amt.toNat ≤ (s.readU64 (source + 209)).toNat := d
      omega
    · exact absurd ho nd

/-- A signed `TransferChecked` (lean-svm's helper) under `TransferSpec`, as an `Xfer` and what it checked; and,
under Agave's signer rule, unless the caller holds the authority's signature, the seeds derive the authority. -/
theorem xfer_signed {tp src mint dst pda ks : Ptr} {amt : UInt64} {dec : UInt8} {tag : UInt32} {bump : UInt8}
    {s t : SvmState} {u : Unit} {K : UInt64 × UInt64 × UInt64 × UInt64} {P : ByteArray → Prop}
    (hsp : 448 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp src) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dst) (hpda : AboveStack s.stackSp pda) (hks : AboveStack s.stackSp ks)
    (hT : TransferSpec P s.cpiHandler K) (hprog : key s (tp + 8) = K) (hne : src ≠ dst)
    (hmax : s.readU64 (src + 80) ≤ 10485760 ∧ s.readU64 (dst + 80) ≤ 10485760)
    (hml : (s.readU64 (mint + 80)).toNat ≤ 10485760)
    (hP : P (bytesAt s.mem (mint + 88) (s.readU64 (mint + 80)).toNat))
    (h : LeanSVM.CPI.tokenTransferCheckedSigned tp src mint dst pda amt dec tag ks bump s = .ok u t) :
    Xfer s t src dst pda amt ∧ XferChecked s src mint dst pda amt dec ∧
    (∀ (cs : ByteArray → Prop) (progId : ByteArray), AgaveSigners s.cpiHandler cs progId →
      ¬ cs (bytesAt s.mem (pda + 8) 32) →
      createProgramAddress [tagBytes tag, bytesAt s.mem ks 32, ⟨#[bump]⟩] progId =
        some (bytesAt s.mem (pda + 8) 32)) := by
  obtain ⟨hm, hder, hsp', hh⟩ :=
    tokenTransferCheckedSigned_moved hsp htp hsrc hmint hdst hpda hks hT hprog hne hmax hml hP h
  have e : t.stackSp.toNat + 448 = s.stackSp.toNat := by
    rw [hsp', UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  obtain ⟨X, C⟩ := hm.xfer (by omega) (by omega) hh
  exact ⟨X, C, hder⟩

/-- An unsigned `TransferChecked` (the authority signed the transaction) under `TransferSpec`, as an `Xfer` and
what it checked. -/
theorem xfer_plain {tp src mint dst auth : Ptr} {amt : UInt64} {dec : UInt8}
    {s t : SvmState} {u : Unit} {K : UInt64 × UInt64 × UInt64 × UInt64} {P : ByteArray → Prop}
    (hsp : 376 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp src) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dst) (hauth : AboveStack s.stackSp auth)
    (hT : TransferSpec P s.cpiHandler K) (hprog : key s (tp + 8) = K) (hne : src ≠ dst)
    (hmax : s.readU64 (src + 80) ≤ 10485760 ∧ s.readU64 (dst + 80) ≤ 10485760)
    (hml : (s.readU64 (mint + 80)).toNat ≤ 10485760)
    (hP : P (bytesAt s.mem (mint + 88) (s.readU64 (mint + 80)).toNat))
    (h : LeanSVM.CPI.tokenTransferChecked tp src mint dst auth amt dec s = .ok u t) :
    Xfer s t src dst auth amt ∧ XferChecked s src mint dst auth amt dec := by
  obtain ⟨hm, hsp', hh⟩ := tokenTransferChecked_moved hsp htp hsrc hmint hdst hauth hT hprog hne hmax hml hP h
  have e : t.stackSp.toNat + 376 = s.stackSp.toNat := by
    rw [hsp', UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  exact hm.xfer (by omega) (by omega) hh

/-! ## Burn -/

/-- The System program's address (32 zero bytes). -/
def systemKeyBytes : ByteArray := ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0]⟩

/-- The incinerator's address, `1nc1nerator11111111111111111111111111111111`. -/
def incineratorKeyBytes : ByteArray := ⟨#[0, 51, 144, 114, 141, 52, 17, 96, 121, 189, 201, 17, 191, 255, 0, 219,
  212, 77, 46, 205, 204, 247, 156, 166, 225, 0, 56, 225, 0, 0, 0, 0]⟩

/-- The token account's owner is the System program or the incinerator: the token programs then burn from it
without checking any authority. -/
def Unowned (mem : Mem) (data : UInt64) : Prop :=
  bytesAt mem (data + 32) 32 = systemKeyBytes ∨ bytesAt mem (data + 32) 32 = incineratorKeyBytes

/-- The bytes a burn may change: the account's balance, the mint's supply, the account's delegate option and
allowance (the delegate path changes them). -/
def BurnMay (acct mint : CpiAccountInfo) (x : UInt64) : Prop :=
  In x (acct.dataPtr + tokBalance) 8 ∨ In x (mint.dataPtr + 36) 8 ∨ In x (acct.dataPtr + tokDelegate) 36 ∨
  In x (acct.dataPtr + tokAllowance) 8

/-- What a successful `Burn` of `amt` (the call's data bytes 1..9) checked and did, on all three of the real
programs' paths: the account is of the mint; the mint is initialized (at least 82 bytes, `is_initialized` 1);
both are writable and the account at least 165 bytes; either the account is `Unowned` (no authority checked) or
the authority is its delegate with allowance for `amt` or, if not its delegate, its owner; the balance and the
supply held `amt` and fell by it; on the delegate path (account not `Unowned`) the allowance fell by it; no other
byte of the proposal differs from the caller's memory except the account's delegate option and allowance. -/
def BurnDoneX (mem : Mem) (inv : CpiInvocation) (acct mint auth : CpiAccountInfo) (m' : Mem) : Prop :=
  let amt := rd mem (inv.dataPtr + 1)
  bytesAt mem acct.dataPtr 32 = bytesAt mem mint.keyPtr 32 ∧
  82 ≤ mint.dataLen ∧ mem (mint.dataPtr + 45) = 1 ∧
  acct.isWritable = true ∧ mint.isWritable = true ∧ 165 ≤ acct.dataLen ∧
  (Unowned mem acct.dataPtr ∨ AuthOk mem acct.dataPtr auth.keyPtr amt) ∧
  amt.toNat ≤ (rd mem (acct.dataPtr + tokBalance)).toNat ∧ amt.toNat ≤ (rd mem (mint.dataPtr + 36)).toNat ∧
  rd m' (acct.dataPtr + tokBalance) = rd mem (acct.dataPtr + tokBalance) - amt ∧
  rd m' (mint.dataPtr + 36) = rd mem (mint.dataPtr + 36) - amt ∧
  (¬ Unowned mem acct.dataPtr → DelegatePath mem acct.dataPtr auth.keyPtr →
    rd m' (acct.dataPtr + tokAllowance) = rd mem (acct.dataPtr + tokAllowance) - amt) ∧
  ∀ x, ¬ BurnMay acct mint x → m' x = mem x

/-- The token program's `Burn` (opcode 8, infos `[account, mint, authority]`), with all three paths, as a
property of a call handler. -/
def TokenBurnSpec (h : Mem → CpiInvocation → UInt64 × Mem) (tokenProgram : UInt64 × UInt64 × UInt64 × UInt64) :
    Prop :=
  ∀ mem inv acct mint auth rest,
    key { mem := mem } inv.progKeyPtr = tokenProgram → 9 ≤ inv.dataLen → mem inv.dataPtr = 8 →
    inv.infos = acct :: mint :: auth :: rest → (h mem inv).1 = 0 →
    BurnDoneX mem inv acct mint auth (h mem inv).2

/-- The token program's `BurnChecked` (opcode 15, data `[15, amount, decimals]`), on mints whose bytes have `P`:
what `Burn` does, and the decimals given are the mint's. -/
def TokenBurnCheckedSpec (P : ByteArray → Prop) (h : Mem → CpiInvocation → UInt64 × Mem)
    (tokenProgram : UInt64 × UInt64 × UInt64 × UInt64) : Prop :=
  ∀ mem inv acct mint auth rest,
    key { mem := mem } inv.progKeyPtr = tokenProgram → 10 ≤ inv.dataLen → mem inv.dataPtr = 15 →
    inv.infos = acct :: mint :: auth :: rest → P (bytesAt mem mint.dataPtr mint.dataLen.toNat) →
    (h mem inv).1 = 0 →
    BurnDoneX mem inv acct mint auth (h mem inv).2 ∧ mem (mint.dataPtr + 44) = mem (inv.dataPtr + 9)

/-- A burn that succeeds through `sysInvokeSignedC`, the handler having done what `BurnDoneX` says: the checks
held of the caller's memory, the balance and supply fell by exactly the amount (on the delegate path, the
allowance too), and no byte `BurnMay` does not name changed. -/
theorem sysInvoke_burnX {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s s' : SvmState}
    {inv : CpiInvocation} {acct mint auth : CpiAccountInfo} {rest : List CpiAccountInfo}
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s')
    (hinv : inv = decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen)
    (hinfos : inv.infos = acct :: mint :: auth :: rest)
    (hD : BurnDoneX s.mem inv acct mint auth (s.cpiHandler s.mem inv).2)
    (hmax : acct.dataLen ≤ 10485760 ∧ mint.dataLen ≤ 10485760) :
    let amt := s.readU64 (inv.dataPtr + 1)
    bytesAt s.mem acct.dataPtr 32 = bytesAt s.mem mint.keyPtr 32 ∧
    82 ≤ mint.dataLen ∧ s.mem (mint.dataPtr + 45) = 1 ∧
    (Unowned s.mem acct.dataPtr ∨ AuthOk s.mem acct.dataPtr auth.keyPtr amt) ∧
    amt.toNat ≤ (s.readU64 (acct.dataPtr + tokBalance)).toNat ∧
    amt.toNat ≤ (s.readU64 (mint.dataPtr + 36)).toNat ∧
    (s'.readU64 (acct.dataPtr + tokBalance)).toNat = (s.readU64 (acct.dataPtr + tokBalance)).toNat - amt.toNat ∧
    (s'.readU64 (mint.dataPtr + 36)).toNat = (s.readU64 (mint.dataPtr + 36)).toNat - amt.toNat ∧
    (¬ Unowned s.mem acct.dataPtr → DelegatePath s.mem acct.dataPtr auth.keyPtr →
      (s'.readU64 (acct.dataPtr + tokAllowance)).toNat =
        (s.readU64 (acct.dataPtr + tokAllowance)).toNat - amt.toNat) ∧
    (∀ x, ¬ BurnMay acct mint x → s'.mem x = s.mem x) := by
  obtain ⟨-, hs⟩ := sysInvoke_ran h
  rw [← hinv] at hs
  subst hs
  obtain ⟨c1, cl, ci, wa, wm, la, hauth, le1, le2, vB, vS, vA, fr⟩ := hD
  generalize hp : (s.cpiHandler s.mem inv).2 = m' at vB vS vA fr ⊢
  have hs : ∀ a, rd s.mem a = s.readU64 a := fun _ => rfl
  simp only [hs] at le1 le2 vB vS vA hauth
  have hin1 : acct ∈ inv.infos := by rw [hinfos]; simp
  have hin2 : mint ∈ inv.infos := by rw [hinfos]; simp
  have wB := rd_back (s := s) (m' := m') (infos := inv.infos) (p := acct.dataPtr + tokBalance)
    fun k hk => writable_field hin1 wa (by have := UInt64.le_iff_toNat_le.mp la; simp [tokBalance] at this ⊢; omega)
      hmax.1 hk
  have wS := rd_back (s := s) (m' := m') (infos := inv.infos) (p := mint.dataPtr + 36)
    fun k hk => writable_field hin2 wm (by have := UInt64.le_iff_toNat_le.mp cl; simp at this ⊢; omega)
      hmax.2 hk
  refine ⟨c1, cl, ci, hauth, le1, le2, ?_, ?_, fun hu hd => ?_, fun x hx => ?_⟩
  · rw [wB, vB, sub_toNat le1]
  · rw [wS, vS, sub_toNat le2]
  · rcases hauth with u | ⟨-, ha⟩ | ⟨nd, -⟩
    · exact absurd u hu
    · rw [rd_back (fun k hk => writable_field hin1 wa
        (by have := UInt64.le_iff_toNat_le.mp la; simp [tokAllowance] at this ⊢; omega) hmax.1 hk), vA hu hd]
      exact sub_toNat ha
    · exact absurd hd nd
  · show (if _ then _ else _) = _
    split
    · exact fr x hx
    · rfl

/-- The bytes a burn from the account at `acct` of the mint at `mint` may change, in account terms. -/
def BurnAt (acct mint : Ptr) (x : UInt64) : Prop :=
  In x (acct + 152) 8 ∨ In x (mint + 124) 8 ∨ In x (acct + 160) 36 ∨ In x (acct + 209) 8

/-- What a successful burn of `amt` from the account at `acct` (mint at `mint`, authority at `auth`) checked and
did, seen from the state `s` before it: the account is of the mint, the mint initialized; the account is
`Unowned` or the authority may move `amt` from it (`AuthOk`); balance and supply held `amt` and fell by it; on the
delegate path the allowance fell by it; outside `[lo, hi)` no byte changed that `BurnAt` does not name. -/
def Burnt (s s' : SvmState) (lo hi : UInt64) (acct mint auth : Ptr) (amt : UInt64) : Prop :=
  bytesAt s.mem (acct + 88) 32 = bytesAt s.mem (mint + 8) 32 ∧
  82 ≤ s.readU64 (mint + 80) ∧ s.mem (mint + 133) = 1 ∧
  (Unowned s.mem (acct + 88) ∨ AuthOk s.mem (acct + 88) (auth + 8) amt) ∧
  amt.toNat ≤ (s.readU64 (acct + 152)).toNat ∧ amt.toNat ≤ (s.readU64 (mint + 124)).toNat ∧
  (s'.readU64 (acct + 152)).toNat = (s.readU64 (acct + 152)).toNat - amt.toNat ∧
  (s'.readU64 (mint + 124)).toNat = (s.readU64 (mint + 124)).toNat - amt.toNat ∧
  (¬ Unowned s.mem (acct + 88) → DelegatePath s.mem (acct + 88) (auth + 8) →
    (s'.readU64 (acct + 209)).toNat = (s.readU64 (acct + 209)).toNat - amt.toNat) ∧
  (∀ x : UInt64, x.toNat < lo.toNat ∨ hi.toNat ≤ x.toNat → ¬ BurnAt acct mint x → s'.mem x = s.mem x)

/-- Two memories that agree from `sp` up agree on what a burn's paths read of accounts above `sp`. -/
theorem burnPaths_congr {m1 m2 : Mem} {sp acct auth : UInt64}
    (fr : ∀ x : UInt64, sp.toNat ≤ x.toNat → m1 x = m2 x)
    (hacct : AboveStack sp acct) (hauth : AboveStack sp auth) (amt : UInt64) :
    (Unowned m1 (acct + 88) ↔ Unowned m2 (acct + 88)) ∧
    (AuthOk m1 (acct + 88) (auth + 8) amt ↔ AuthOk m2 (acct + 88) (auth + 8) amt) ∧
    (DelegatePath m1 (acct + 88) (auth + 8) ↔ DelegatePath m2 (acct + 88) (auth + 8)) := by
  obtain ⟨pA, pD, -⟩ := paths_congr fr hacct hauth amt
  refine ⟨?_, pA, pD⟩
  obtain ⟨s1, s2⟩ := hacct
  have e : (acct + 88 + 32).toNat = acct.toNat + 120 := by
    simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have fb : bytesAt m1 (acct + 88 + 32) 32 = bytesAt m2 (acct + 88 + 32) 32 :=
    bytesAt_congr fun i hi => fr _ (by
      have : (i.toUInt64).toNat = i := by simp; omega
      rw [UInt64.toNat_add, this, e]; omega)
  unfold Unowned; rw [fb]

open LeanSVM.CPI in
/-- A `Burn` call at stack frame `[b, sp)` laid out as lean-svm's `tokenBurn` lays it out (`Kit.tokenBurn_frame`),
succeeding under `TokenBurnSpec`: `Burnt`, in terms of the state `s` before the frame was written. -/
theorem invoke_burnX {s t s1 : SvmState} {tp acct mint auth : AccountView} {b sp sig sl amt : UInt64}
    {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hT : TokenBurnSpec s.cpiHandler K) (hh : t.cpiHandler = s.cpiHandler)
    (h : sysInvokeSignedC b (b + 88) 3 sig sl t = .ok 0 s1)
    (htp : AboveStack sp tp) (hacct : AboveStack sp acct) (hmint : AboveStack sp mint) (hauth : AboveStack sp auth)
    (frame : ∀ x : UInt64, x.toNat < b.toNat ∨ sp.toNat ≤ x.toNat → t.mem x = s.mem x)
    (f0 : t.readU64 b = tp + 8) (f1 : t.readU64 (b + 24) = b + 256) (f2 : t.readU64 (b + 32) = 9)
    (f3 : t.mem (b + 256) = 8) (f4 : t.readU64 (b + 257) = amt)
    (i0l : t.readU64 (b + 104) = s.readU64 (acct + 80)) (i0d : t.readU64 (b + 112) = acct + 88)
    (i1k : t.readU64 (b + 144) = mint + 8) (i1l : t.readU64 (b + 160) = s.readU64 (mint + 80))
    (i1d : t.readU64 (b + 168) = mint + 88)
    (i2k : t.readU64 (b + 200) = auth + 8)
    (hprog : key s (tp + 8) = K)
    (hmax : s.readU64 (acct + 80) ≤ 10485760 ∧ s.readU64 (mint + 80) ≤ 10485760) :
    Burnt s s1 b sp acct mint auth amt := by
  have e (a : UInt64) (c d : UInt64) : a + c + d = a + (c + d) := UInt64.add_assoc _ _ _
  have r : ∀ p, memReadU64 t.mem p = t.readU64 p := fun _ => rfl
  have hinfos : (decodeCpiInvocation t.mem b (b + 88) 3 sig sl).infos = decodeCpiInfos t.mem (b + 88) 3 := rfl
  simp only [decodeCpiInfos, r, e, UInt64.reduceAdd] at hinfos
  rw [i0l, i0d, i1k, i1l, i1d, i2k] at hinfos
  have hkey : key t (decodeCpiInvocation t.mem b (b + 88) 3 sig sl).progKeyPtr = K := by
    show key t (memReadU64 t.mem b) = _
    rw [r, f0, ← hprog]; unfold key
    simp only [e, UInt64.reduceAdd]
    rw [frame_word frame (by have := htp.add 8 (by decide); omega),
      frame_word frame (by have := htp.add 16 (by decide); omega),
      frame_word frame (by have := htp.add 24 (by decide); omega),
      frame_word frame (by have := htp.add 32 (by decide); omega)]
  obtain ⟨h0, -⟩ := sysInvoke_ran h
  have hD := (hh ▸ hT) t.mem _ _ _ _ _ hkey (by show 9 ≤ memReadU64 t.mem (b + 32); rw [r, f2]; decide)
    (by show t.mem (memReadU64 t.mem (b + 24)) = 8; rw [r, f1, f3]) hinfos h0
  obtain ⟨c1, cl, ci, ca, l1, l2, b1, b2, ba, fr⟩ := sysInvoke_burnX h rfl hinfos hD (by simpa using hmax)
  have hd : (decodeCpiInvocation t.mem b (b + 88) 3 sig sl).dataPtr = b + 256 := by
    show memReadU64 t.mem (b + 24) = _; rw [r, f1]
  simp only [hd, e, UInt64.reduceAdd, tokBalance, tokAllowance] at c1 cl ci ca l1 l2 b1 b2 ba fr
  rw [f4] at ca l1 l2 b1 b2 ba
  have fr' : ∀ x : UInt64, sp.toNat ≤ x.toNat → t.mem x = s.mem x := fun x hx => frame x (Or.inr hx)
  have fb : ∀ a : UInt64, sp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 →
      bytesAt t.mem a 32 = bytesAt s.mem a 32 := fun a ha => frame_bytes frame (by omega)
  have fw : ∀ a : UInt64, sp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 → t.readU64 a = s.readU64 a :=
    fun a ha => frame_word frame (by omega)
  obtain ⟨pU, pA, pD⟩ := burnPaths_congr fr' hacct hauth amt
  rw [fb _ (hacct.add 88 (by decide)), fb _ (hmint.add 8 (by decide))] at c1
  rw [fr' _ (hmint.add 133 (by decide)).1] at ci
  rw [fw _ (hacct.add 152 (by decide))] at l1 b1
  rw [fw _ (hmint.add 124 (by decide))] at l2 b2
  have ee : ∀ (a : UInt64) (c d : UInt64), a + c + d = a + (c + d) := fun a c d => UInt64.add_assoc _ _ _
  refine ⟨c1, cl, ci, ?_, l1, l2, b1, b2, fun hu hdp => ?_, fun x hx hm => ?_⟩
  · rcases ca with u | a
    · exact Or.inl (pU.mp u)
    · exact Or.inr (pA.mp a)
  · have := ba (fun u => hu (pU.mp u)) (pD.mpr hdp)
    rw [fw _ (hacct.add 209 (by decide))] at this
    exact this
  · rw [fr x ?_]
    · exact frame x hx
    · intro hx'
      apply hm
      unfold BurnMay at hx'
      simp only [ee, UInt64.reduceAdd, tokBalance, tokDelegate, tokAllowance] at hx'
      exact hx'

open LeanSVM.CPI in
/-- lean-svm's `tokenBurn`, signed by a transaction signer, under `TokenBurnSpec`: `Burnt`, with the call's 272
bytes of stack the only other bytes written. -/
theorem tokenBurn_burnt {tp acct mint auth : AccountView} {amt : UInt64} {s s' : SvmState} {u : Unit}
    {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hsp : 272 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hacct : AboveStack s.stackSp acct) (hmint : AboveStack s.stackSp mint)
    (hauth : AboveStack s.stackSp auth)
    (hT : TokenBurnSpec s.cpiHandler K) (hprog : key s (tp + 8) = K)
    (hmax : s.readU64 (acct + 80) ≤ 10485760 ∧ s.readU64 (mint + 80) ≤ 10485760)
    (h : tokenBurn tp acct mint auth amt s = .ok u s') :
    Burnt s s' (s.stackSp - 272) s.stackSp acct mint auth amt ∧
      s'.stackSp = s.stackSp - 272 ∧ s'.cpiHandler = s.cpiHandler := by
  obtain ⟨t, hh, hts, fr, f0, f1, f2, f3, f4, i0l, i0d, i1k, i1l, i1d, i2k, heq⟩ :=
    tokenBurn_frame hsp htp hacct hmint hauth h
  rw [UInt64.add_zero] at f0
  obtain ⟨e1, e2⟩ := sysInvokeSignedC_fields heq
  exact ⟨invoke_burnX hT hh heq htp hacct hmint hauth fr f0 f1 f2 f3 f4 i0l i0d i1k i1l i1d i2k hprog hmax,
    e1.trans hts, e2.trans hh⟩

/-! ## A mint's policy -/

/-- `P` holds of the mint's data: its bytes, wherever the mint lies (`P` sees nothing but them). -/
def MintLocal (P : ByteArray → Prop) (s : SvmState) (mint : Ptr) : Prop :=
  P (bytesAt s.mem (mint + 88) (s.readU64 (mint + 80)).toNat)

/-- `MintLocal` carries over to a state that agrees on the mint's length and data. -/
theorem MintLocal.move {P : ByteArray → Prop} {s t : SvmState} {mint : Ptr} (h : MintLocal P s mint)
    (hlen : t.readU64 (mint + 80) = s.readU64 (mint + 80))
    (hl : (mint + 88).toNat + (s.readU64 (mint + 80)).toNat < 2 ^ 64)
    (hag : ∀ x : UInt64, (mint + 88).toNat ≤ x.toNat → x.toNat < (mint + 88).toNat + (s.readU64 (mint + 80)).toNat →
      t.mem x = s.mem x) : MintLocal P t mint := by
  unfold MintLocal; rw [hlen]
  have : bytesAt t.mem (mint + 88) (s.readU64 (mint + 80)).toNat =
      bytesAt s.mem (mint + 88) (s.readU64 (mint + 80)).toNat :=
    bytesAt_congr fun i hi => by
      have e : (mint + 88 + i.toUInt64).toNat = (mint + 88).toNat + i := by
        rw [UInt64.toNat_add (mint + 88), toNat_toUInt64_lt (by omega)]; omega
      exact hag _ (by rw [e]; omega) (by rw [e]; omega)
  rw [this]; exact h

end LaunchpadProofs
