import Spec.Refine
import AmmSpec.Built.noop
import Examples.Noop

namespace Spec.Proofs

open LeanSVM

theorem noop_refines : Refines Built.noop Examples.Noop.entrypoint := by
  intro env env' fuel r0 _ h
  unfold run at h
  rw [Built.noop_insns] at h
  match fuel with
  | 0 => simp [runI] at h
  | 1 => simp [runI, step, start, Built.noop] at h
  | fuel + 2 =>
    simp [runI, step, start, Built.noop, set, alu64] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ _ => rfl⟩

end Spec.Proofs
