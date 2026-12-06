import Spec.Auto
import AmmSpec.Built.counter
import Examples.Counter

/-! counter: the build refines its Lean source, proven by `refine_auto` (scripts/proof-gen.mjs). -/

namespace Spec.Auto
open LeanSVM

theorem counter_loop_15 : SkipLoopAt Built.counterIs 15 28 2 3 4 := by simp [SkipLoopAt]
theorem counter_key_34 : KeyEqAt Built.counterIs 34 5 6 7 3 3 1 3 0x30 0x0 := by simp [KeyEqAt]
theorem counter_keyr_34 : KeyRegs 5 6 7 3 3 1 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem counter_refines : Refines Built.counter Examples.Counter.entrypoint := by
  refine_auto counter Examples.Counter [counter_loop_15, counter_key_34]
    [5 => 14, 17 => 25]

end Spec.Auto
