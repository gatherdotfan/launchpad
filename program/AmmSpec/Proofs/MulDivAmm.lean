import Spec.MulDiv
import AmmSpec.Built.lean_amm

/-!
# The AMM build carries the same multiply-and-divide

build/lean_amm.so has lean-svm's `mulDiv128Slow` at instruction 961 and its `div128Loop` at 938, instruction for
instruction the block `SlowAt`/`DivLoopAt` describe, so `Spec.slow_call` and `Spec.div_loop` apply to every
call to them in the AMM.
-/

namespace Spec.Proofs

theorem lean_amm_mulDiv_at : SlowAt Built.lean_amm.insns 961 938 ∧ DivLoopAt Built.lean_amm.insns 938 := by
  have hs : Built.lean_amm.code.size = 2759 := by decide +kernel
  simp (disch := (rw [hs]; decide)) only [SlowAt, DivLoopAt, insns_getD]
  and_intros <;> decide +kernel

end Spec.Proofs
