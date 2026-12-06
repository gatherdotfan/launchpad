import Spec.Sbpf
import RefineRuntime

/-!
# The reference semantics against leanClient's model, input by input
`spec-image PROGRAM.so BEFORE AFTER COMPILED_AFTER`: runs the program's instructions in `Spec` on the input
BEFORE (with calls to other programs answered as in `Refine2.lean`) and writes what the runtime takes back
over COMPILED_AFTER, the model's own result, so that the two files are equal exactly when the runs agree.
Prints `code C` as `refine-ex` does (`scripts/refine-ex.sh RUNNER=spec-image`).
-/

open LeanSVM

def base : UInt64 := 0x400000000

def main (args : List String) : IO UInt32 := do
  let p := Spec.ofElf (← IO.FS.readBinFile (args.getD 3 ""))
  let before ← IO.FS.readBinFile (args.getD 0 "")
  let size := before.size.toUInt64
  let ro := p.ro
  let (accounts, programId) := RefineRuntime.parse before
  let env : SvmState := { mem := fun a => if a >= base && a - base < size then before.get! (a - base).toNat
                                          else if a < ro.size.toUInt64 then ro.get! a.toNat else 0,
                          cpiHandler := RefineRuntime.handler accounts programId,
                          slot := 1000000000 }
  let (code, after) := match Spec.run p 1400000 (Spec.start p env) with
    | some (.exit r0 env') => (some r0, env')
    | _ => (none, env)
  let other := args.getD 2 ""
  let mut out ← if other != "" then IO.FS.readBinFile other else pure before
  if out.size != before.size then out := before
  for e in accounts do
    let lenAt (b : ByteArray) := RefineRuntime.u64 b e.dataLenAt
    let srcLen := (RefineRuntime.readU64 after.mem (base + e.dataLenAt.toUInt64)).toNat
    let stop := min (e.dataAt + e.dataLen + 10240) (e.dataAt + max srcLen (max (lenAt out) e.dataLen))
    for i in [e.lamportsAt - 32:min stop before.size] do
      out := out.set! i (after.mem (base + i.toUInt64))
  IO.FS.writeBinFile (args.getD 1 "") out
  let shown := match code with
    | none => "fault"
    | some c => if c >>> 48 == 0xFFFF then s!"status{c &&& 0xFFFF}"
      else if c == RefineRuntime.tokenRefused then "tokenRefused"
      else if c == 0 then (match RefineRuntime.afterRun accounts programId before out with
        | some st => s!"status{st}" | none => "0")
      else toString c
  IO.println s!"code {shown}"
  return 0
