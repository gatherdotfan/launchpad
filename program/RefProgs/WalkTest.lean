import LeanSVM

/-!
# lean-svm's account walk with `nextCursor` as a function of its own

With four accounts parsed (`parse4`), lean-svm keeps `nextCursor` as a function and its account walk calls it in a
loop, as the larger programs (the AMM among them) are compiled. The instruction's first word is added to the fourth
account's lamports, the sum checked.
-/

namespace RefProgs.WalkTest

open LeanSVM

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (_, _, _, a3, ix, _) ← Input.parse4 input
  SolanaM.require (ix.len ≥ 8) Err.invalidInstructionData
  let v ← loadU64 ix.ptr 0
  let w ← AccountView.isWritable a3
  SolanaM.require w Err.invalidAccountData
  let l ← AccountView.lamports a3
  let l' ← checkedAdd64 l v
  AccountView.setLamports a3 l'

end RefProgs.WalkTest
