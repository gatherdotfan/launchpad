import Spec.Auto
import AmmSpec.Built.noop
import Examples.Noop

/-! noop: the build refines its Lean source, proven by `refine_auto` (scripts/proof-gen.mjs). -/

namespace Spec.Auto
open LeanSVM


set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem noop_refines : Refines Built.noop Examples.Noop.entrypoint := by
  refine_auto noop Examples.Noop []
    []

end Spec.Auto
