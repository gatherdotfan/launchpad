import AmmSpec.Amm.SwapProof

/-!
# The AMM build refines its source on every swap

`amm_swap_refines_cpi`: build/lean_amm.so refines `LeanAmm.entrypoint` on every swap input (`SwapIx`) whose CPI
handler sees only what a called program sees (`CpiSeesContents`).
-/

namespace Spec.Amm

theorem amm_swap_refines_cpi :
    RefinesOn (fun env => SwapIx env ∧ CpiSeesContents env.cpiHandler) Built.lean_amm LeanAmm.entrypoint :=
  amm_swap_refines _ swap_refines

end Spec.Amm
