import Examples
import RefineRuntime

/-!
# lean-svm's example programs, compiled and as Lean, on the same inputs
`refine-ex BEFORE AFTER COMPILED_AFTER NAME`: as `Refine2.lean`, for the example program NAME (its build name,
e.g. `lending`) instead of the AMM. `scripts/refine-ex.sh` runs it on every case lean-svm's own tests give
(captured with `scripts/svm-runner-capture.patch`) and on mutations of them.
-/

open LeanSVM

def base : UInt64 := 0x400000000

/-- The example program named (as its build/*.so is). -/
def entry (name : String) : Ptr → SolanaM Unit :=
  match name with
  | "noop" => Examples.Noop.entrypoint | "counter" => Examples.Counter.entrypoint | "vault" => Examples.Vault.entrypoint
  | "hashcheck" => Examples.HashCheck.entrypoint | "amm" => Examples.Amm.entrypoint | "lending" => Examples.Lending.entrypoint
  | "dutch_auction" => Examples.DutchAuction.entrypoint | "bonding_curve" => Examples.BondingCurve.entrypoint
  | "compiler_regression" => Examples.CompilerRegression.entrypoint | _ => fun _ => SolanaM.fail 99

def main (args : List String) : IO UInt32 := do
  let before ← IO.FS.readBinFile (args.getD 0 "")
  let size := before.size.toUInt64
  let (accounts, programId) := RefineRuntime.parse before
  let s : SvmState := { mem := fun a => if a >= base && a - base < size then before.get! (a - base).toNat else 0,
                        cpiHandler := RefineRuntime.handler accounts programId,
                        -- (the clock leanClient's side runs at: build/image's)
                        slot := 1000000000 }
  let (code, after) := SolanaM.runEntry (entry (args.getD 3 "") base) s
  -- What the runtime takes back of each account: owner, lamports, data length and data. The rest of the region
  -- (keys, flags, padding, the instruction) is not taken back; and each read here walks every write the
  -- program made, so only these are read. With the compiled program's AFTER given, it is the base, and the two
  -- files are equal exactly when what the runtime takes back is.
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
  let shown := if code >>> 48 == 0xFFFF then s!"status{code &&& 0xFFFF}"
    else if code == RefineRuntime.tokenRefused then "tokenRefused"
    else if code == 0 then (match RefineRuntime.afterRun accounts programId before out with
      | some st => s!"status{st}" | none => "0")
    else toString code
  IO.println s!"code {shown}"
  return 0
