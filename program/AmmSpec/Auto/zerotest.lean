import Spec.Auto
import AmmSpec.Built.zerotest
import RefProgs.ZeroTest

/-! zerotest: the build refines its Lean source, proven by `refine_auto` (scripts/proof-gen.mjs). -/

namespace Spec.Auto
open LeanSVM

theorem zerotest_loop_16 : SkipLoop2At Built.zerotestIs 16 30 1 2 3 := by simp [SkipLoop2At]
theorem zerotest_zero_50 : ZeroLoopAt Built.zerotestIs 50 1 2 3 4 := by simp [ZeroLoopAt]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem zerotest_refines : Refines Built.zerotest RefProgs.ZeroTest.entrypoint := by
  refine_auto zerotest RefProgs.ZeroTest [zerotest_loop_16, zerotest_zero_50]
    [6 => 15, 18 => 27]

end Spec.Auto
