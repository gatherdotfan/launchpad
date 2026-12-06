import Spec.Auto
import AmmSpec.Built.muldivtest
import RefProgs.MulDivTest

/-! muldivtest: the build refines its Lean source, proven by `refine_auto` (scripts/proof-gen.mjs). -/

namespace Spec.Auto
open LeanSVM

theorem muldivtest_slow_73 : SlowAt Built.muldivtestIs 73 50 := by simp [SlowAt]
theorem muldivtest_div_50 : DivLoopAt Built.muldivtestIs 50 := by simp [DivLoopAt]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem muldivtest_refines : Refines Built.muldivtest RefProgs.MulDivTest.entrypoint := by
  refine_auto muldivtest RefProgs.MulDivTest []
    [18 => 42, 26 => 30, 61 => 50, 62 => 50, 119 => 123] calls [muldivtest_slow_73 muldivtest_div_50]

end Spec.Auto
