import LaunchpadProofs.Witness

/-!
# The witness handler admits a successful run of every instruction

`Witness.lean` proves one handler, `witH`, meets every contract the theorems take. Here the source entrypoint runs
under it on the inputs the Rust tests recorded (`witness/<name>.bin`, written by `tests` with
`LAUNCHPAD_DUMP=witness`: the loader's input as Agave serializes it, the clock, and the data LiteSVM left in each
account the program owns). Every run must succeed, and leave every account the program owns byte for byte as the
compiled program (build/launchpad.so) left it in LiteSVM; otherwise checking this file fails, and with it the
build and `make audit`. So the contracts are not only consistent but admit the program's own calls: a contract
that no successful run could meet would make this file fail.

The runs are evaluated by Lean (the compiler's interpreter), not by the kernel. They run under `witFast`, which is
`witH` (`witFast_eq`) with each call's proposal read once into a table, so that a run's cost does not grow
exponentially in its number of calls.
-/

namespace LaunchpadProofs.WitnessRuns

open LeanSVM Kit LaunchpadProofs LaunchpadProofs.Witness

/-- A little-endian word of the file. -/
def u64le (b : ByteArray) (o : Nat) : UInt64 :=
  (List.range 8).foldr (fun i acc => (acc <<< 8) ||| (b.get! (o + i)).toUInt64) 0

/-- Where the loader puts the input. -/
def base : UInt64 := 0x400000000

/-- A recorded run: the clock, the input, and each program account's data after it (where it lies, and its
bytes). -/
structure Fixture where
  ts : UInt64
  slot : UInt64
  input : ByteArray
  post : List (Nat × ByteArray)

def parse (f : ByteArray) : Except String Fixture := do
  unless f.extract 0 4 == "LPW2".toUTF8 do throw "not a witness file"
  let ts := u64le f 4
  let slot := u64le f 12
  let total := (u64le f 20).toNat
  let n := (u64le f 28 &&& 0xFFFFFFFF).toNat
  let mut o := 32
  let mut input := ByteArray.mk (Array.replicate total 0)
  for _ in [0:n] do
    let off := (u64le f o).toNat
    let len := (u64le f (o + 8) &&& 0xFFFFFFFF).toNat
    input := f.copySlice (o + 12) input off len
    o := o + 12 + len
  let np := (u64le f o &&& 0xFFFFFFFF).toNat
  o := o + 4
  let mut post := []
  for _ in [0:np] do
    let off := (u64le f o).toNat
    let len := (u64le f (o + 8) &&& 0xFFFFFFFF).toNat
    post := post ++ [(off, f.extract (o + 12) (o + 12 + len))]
    o := o + 12 + len
  return { ts, slot, input, post }

/-- The state the loader gives the program: the input at `base`, the loader's stack, the clock, and `witH`. -/
def stateOf (x : Fixture) : SvmState :=
  { mem := fun a => if base ≤ a ∧ (a - base).toNat < x.input.size then x.input.get! (a - base).toNat else 0,
    unixTimestamp := x.ts, slot := x.slot, cpiHandler := witFast }

/-- Run one recorded input through the source; refuse, or differ from LiteSVM, and it throws. -/
def runOne (name : String) : IO String := do
  let f ← IO.FS.readBinFile s!"witness/{name}.bin"
  let x ← IO.ofExcept (parse f)
  match Launchpad.entrypoint base (stateOf x) with
  | .err e _ => throw (IO.userError s!"{name}: the source refused with {e}")
  | .ok _ s' =>
    for (off, bytes) in x.post do
      for i in [0:bytes.size] do
        let a := base + (off + i).toUInt64
        if s'.mem a != bytes.get! i then
          throw (IO.userError s!"{name}: byte {i} of the account at {off} is {s'.mem a}, LiteSVM has {bytes.get! i}")
    return s!"{name}: ok, {x.post.length} program accounts match"

/-- Every instruction, and Launch with and without the creator's buy. -/
def names : List String :=
  ["init-config", "update-params", "set-role-1", "set-lean-pool", "launch-no-buy", "launch-with-buy", "buy", "sell",
    "graduate", "open-pool", "deposit", "withdraw", "swap", "sweep", "claim", "buyback"]

-- Run them all; any refusal or difference is an error, so checking this file fails.
#eval show IO Unit from do
  for n in names do
    IO.println (← runOne n)

end LaunchpadProofs.WitnessRuns
