import Spec.Auto
import AmmSpec.Built.vault
import Examples.Vault

/-! vault: the build refines its Lean source, proven by `refine_auto` (scripts/proof-gen.mjs). -/

namespace Spec.Auto
open LeanSVM

theorem vault_loop_33 : SkipLoopAt Built.vaultIs 33 46 2 6 5 := by simp [SkipLoopAt]
theorem vault_key_59 : KeyEqAt Built.vaultIs 59 7 8 9 6 6 4 6 0x28 0x0 := by simp [KeyEqAt]
theorem vault_keyr_59 : KeyRegs 7 8 9 6 6 4 6 := by decide
theorem vault_key_86 : KeyEqAt Built.vaultIs 86 6 7 8 7 6 4 3 0x8 0x8 := by simp [KeyEqAt]
theorem vault_keyr_86 : KeyRegs 6 7 8 7 6 4 3 := by decide
theorem vault_key_115 : KeyEqAt Built.vaultIs 115 6 7 8 1 1 4 1 0x58 0x10 := by simp [KeyEqAt]
theorem vault_keyr_115 : KeyRegs 6 7 8 1 1 4 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem vault_refines : Refines Built.vault Examples.Vault.entrypoint := by
  refine_auto vault Examples.Vault [vault_loop_33, vault_key_59, vault_key_86, vault_key_115]
    [5 => 14, 15 => 23, 24 => 32, 35 => 43]

end Spec.Auto
