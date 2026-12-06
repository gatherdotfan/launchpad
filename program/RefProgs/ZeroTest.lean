import LeanSVM

/-!
# lean-svm's `zeroWords`, in the smallest program

The first account, writable: its data zeroed word by word (`zeroWords`, a function of its own in the build, its
tail call a loop), as many whole words as it holds; then a marker written into the first word.
-/

namespace RefProgs.ZeroTest

open LeanSVM

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (acc, _, _) ← Input.parse1 input
  let w ← AccountView.isWritable acc
  SolanaM.require w Err.invalidAccountData
  let len ← AccountView.dataLen acc
  SolanaM.require (len ≥ 8) Err.invalidAccountData
  CPI.zeroWords (AccountView.dataPtr acc) 0 (len >>> 3)
  AccountView.writeDataU64 acc 0 7

end RefProgs.ZeroTest
