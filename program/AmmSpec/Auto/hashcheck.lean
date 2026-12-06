import Spec.Auto
import AmmSpec.Built.hashcheck
import Examples.HashCheck

/-! hashcheck: the build refines its Lean source, proven by `refine_auto` (scripts/proof-gen.mjs). -/

namespace Spec.Auto
open LeanSVM

theorem hashcheck_loop_16 : SkipLoopAt Built.hashcheckIs 16 29 1 2 3 := by simp [SkipLoopAt]
theorem hashcheck_key_35 : KeyEqAt Built.hashcheckIs 35 4 5 7 2 2 6 2 0x30 0x0 := by simp [KeyEqAt]
theorem hashcheck_keyr_35 : KeyRegs 4 5 7 2 2 6 2 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem hashcheck_refines : Refines Built.hashcheck Examples.HashCheck.entrypoint := by
  refine_auto hashcheck Examples.HashCheck [hashcheck_loop_16, hashcheck_key_35]
    [6 => 15, 18 => 26]

end Spec.Auto
