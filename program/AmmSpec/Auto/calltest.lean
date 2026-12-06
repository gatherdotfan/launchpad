import Spec.Auto
import AmmSpec.Built.calltest
import RefProgs.CallTest

/-! calltest: the build refines its Lean source, proven by `refine_auto` (scripts/proof-gen.mjs). -/

namespace Spec.Auto
open LeanSVM


set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem calltest_refines : Refines Built.calltest RefProgs.CallTest.entrypoint := by
  refine_auto calltest RefProgs.CallTest []
    []

end Spec.Auto
