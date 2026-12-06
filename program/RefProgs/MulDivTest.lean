import LeanSVM

/-!
# The smallest program that calls lean-svm's multiply-and-divide

The entrypoint reads three words from the first account's data, computes ⌊a·b/d⌋ with `LeanSVM.Math.mulDiv64`
(compiled as a function of its own, reached by `call`), and writes the result back.
-/

namespace RefProgs.MulDivTest

open LeanSVM

def entrypoint (input : Ptr) : SolanaM Unit := do
  let acc := Input.firstAccount input
  let a ← AccountView.readDataU64 acc 0
  let b ← AccountView.readDataU64 acc 8
  let d ← AccountView.readDataU64 acc 16
  let q ← LeanSVM.Math.mulDiv64 a b d
  AccountView.writeDataU64 acc 0 q

end RefProgs.MulDivTest
