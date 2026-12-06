import AmmSpec.Amm.Helpers
import AmmSpec.Proofs.MulDivAmm
import AmmSpec.Proofs.MulDivTest

/-!
# The AMM build's `mulDiv64`

lean-svm outlines `mulDiv64` once per binary when it is used more than once: in build/lean_amm.so it is the
function at 1014, the factors and divisor in r1..r3, where to put the quotient in r4; its slow path calls
`mulDiv128Slow` at 961 (`Spec.slow_call`). `mulDiv64_does`: it stores ⌊a·b/d⌋ and returns 0, or returns the
overflow error exactly when d = 0 or the quotient does not fit, touching nothing else but the 8 bytes below its
own frame pointer.
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

/-- `m` is `env` but for the 8 bytes at `p`. -/
def Below (m env : SvmState) (p : UInt64) : Prop :=
  { env with mem := m.mem } = m ∧ ∀ x, (∀ k : UInt64, k.toNat < 8 → x ≠ p + k) → m.mem x = env.mem x

theorem Below.refl (env : SvmState) (p : UInt64) : Below env env p := ⟨rfl, fun _ _ => rfl⟩

theorem Below.write (env : SvmState) (p v : UInt64) : Below (env.writeU64 p v) env p :=
  ⟨rfl, fun x hx => Kit.mem_writeU64_outside' env p x v hx⟩

theorem mulDiv64_does :
    CallDoes is 1014 3 (fun _ _ => True) (fun reg env v env' =>
      (v = 0 ∧ 0 < (reg 3).toNat ∧ ∃ q m, q.toNat = (reg 1).toNat * (reg 2).toNat / (reg 3).toNat ∧
          Below m env (reg 10 + 0xFFFFFFFFFFFFFFF8) ∧ env' = m.writeU64 (reg 4) q) ∨
      (v = Err.arithmeticOverflow ∧ (reg 3 = 0 ∨ 2 ^ 64 ≤ (reg 1).toNat * (reg 2).toNat / (reg 3).toNat) ∧
          env' = env)) := by
  intro reg f fs env o hd _ h
  have hd' : ¬ 62 ≤ fs.length := by omega
  callee_sym 961
  · -- d = 0
    refine ⟨_, _, Or.inr ⟨?_, Or.inl ‹_›, rfl⟩, h⟩; simp [set_apply]
  · -- a = 0
    refine ⟨_, _, Or.inl ⟨?_, ?_, 0, env, ?_, Below.refl _ _, rfl⟩, h⟩
    · simp [set_apply]
    · have : (reg 3).toNat ≠ 0 := fun e => ‹¬reg 3 = 0› (UInt64.toNat_inj.mp e); omega
    · simp [‹reg 1 = 0›]
  · -- b = 0
    refine ⟨_, _, Or.inl ⟨?_, ?_, 0, env, ?_, Below.refl _ _, rfl⟩, h⟩
    · simp [set_apply]
    · have : (reg 3).toNat ≠ 0 := fun e => ‹¬reg 3 = 0› (UInt64.toNat_inj.mp e); omega
    · simp [‹reg 2 = 0›]
  · -- both factors below 2^32
    rename_i hd0 _ _ hsm
    refine ⟨_, _, Or.inl ⟨?_, ?_, _, env, ?_, Below.refl _ _, rfl⟩, h⟩
    · simp [set_apply]
    · have : (reg 3).toNat ≠ 0 := fun e => hd0 (UInt64.toNat_inj.mp e); omega
    · have ha : (reg 1).toNat < 2 ^ 32 := by
        have := UInt64.le_iff_toNat_le.mp hsm; rw [UInt64.toNat_or] at this
        have := Nat.left_le_or (n := (reg 1).toNat) (m := (reg 2).toNat); simp at *; omega
      have hb : (reg 2).toNat < 2 ^ 32 := by
        have := UInt64.le_iff_toNat_le.mp hsm; rw [UInt64.toNat_or] at this
        have := Nat.right_le_or (n := (reg 1).toNat) (m := (reg 2).toNat); simp at *; omega
      have hm : (reg 1).toNat * (reg 2).toNat < 2 ^ 64 := by
        have := Nat.mul_le_mul (show (reg 1).toNat ≤ 2 ^ 32 - 1 by omega) (show (reg 2).toNat ≤ 2 ^ 32 - 1 by omega)
        simp at this; omega
      simp [set_apply, UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt hm]
  · -- the slow path: mulDiv128Slow at 961
    rename_i hd0 _ _ _
    have hc := slow_call Spec.Proofs.lean_amm_mulDiv_at.1 Spec.Proofs.lean_amm_mulDiv_at.2 (by simp; omega) h
    simp only [set_apply] at hc; simp at hc
    cases hm : Kit.MD.mulDiv128Slow (reg 1) (reg 2) (reg 3) (reg 10 + 18446744073709551608) env with
    | ok u env2 =>
      obtain ⟨q, rfl, hq⟩ := Kit.MD.mulDiv128Slow_ok _ _ _ _ u env _ hd0 hm
      rw [hm] at hc
      obtain ⟨reg', e0, e6, e7, e8, e9, e10, h⟩ := hc
      simp at e6 e7 e8 e9 e10
      callee_sym 100000
      refine ⟨_, _, Or.inl ⟨?_, ?_, q, _, hq, Below.write env _ q, ?_⟩, h⟩
      · simp [set_apply]
      · have : (reg 3).toNat ≠ 0 := fun e => hd0 (UInt64.toNat_inj.mp e); omega
      · simp [store, Kit.readU64_writeU64_same]
    | err e env2 =>
      have he := Spec.Proofs.slow_err hm
      obtain ⟨hbig, rfl⟩ := Kit.MD.mulDiv128Slow_err _ _ _ _ _ env _ hd0 hm
      rw [hm] at hc
      obtain ⟨reg', e0, e6, e7, e8, e9, e10, h⟩ := hc
      subst he
      simp only [Err.arithmeticOverflow] at e0
      callee_sym 100000
      refine ⟨_, _, Or.inr ⟨?_, Or.inr hbig, rfl⟩, h⟩
      simp [set_apply, e0]

end Spec.Amm
