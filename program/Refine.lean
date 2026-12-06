import LeanAmm.Program

/-!
# The Lean source, run on what the compiled program was given
`lake exe refine BEFORE AFTER` runs `LeanAmm.entrypoint`, the Lean definition that lean-svm compiles to
`build/lean_amm.so` and that `LeanAmm/Verify.lean` proves things about, on the input region in BEFORE (laid at
the address the virtual machine gives it), and writes the input region as it leaves it to AFTER; it prints
its exit code. The other half (leanClient's `conformance/Image.lean`) runs the compiled program in an
execution model checked against Agave on the same input: the two must agree, byte for byte
(`scripts/refine.sh`).
-/

open LeanSVM

def base : UInt64 := 0x400000000

def main (args : List String) : IO UInt32 := do
  let before ← IO.FS.readBinFile (args.getD 0 "")
  let size := before.size.toUInt64
  let s : SvmState := { mem := fun a => if a >= base && a - base < size then before.get! (a - base).toNat else 0 }
  let (code, after) := SolanaM.runEntry (LeanAmm.entrypoint base) s
  let mut out := ByteArray.emptyWithCapacity before.size
  for i in [0:before.size] do
    out := out.push (after.mem (base + i.toUInt64))
  IO.FS.writeBinFile (args.getD 1 "") out
  IO.println s!"code {code}"
  return 0
