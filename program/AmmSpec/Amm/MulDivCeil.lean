import AmmSpec.Amm.SwapLemmas
import AmmSpec.Amm.MulDiv

/-!
# The AMM build's `mulDiv64Ceil`

lean-svm's `mulDiv64Ceil` is the build's function at 1797 (the factors and divisor in r1..r3, where to put the
result in r4); it calls `mulDiv64` (1014). Build and source take the same branches; `ceilRes` is the result both
compute (`none` for the overflow error): `mulDivCeil_does` for the build, `mulDivCeil_src` for the source.
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

/-- `mulDiv64Ceil`'s result, `none` for the overflow error. -/
def ceilRes (a b d : UInt64) : Option UInt64 :=
  if d = 0 then none else if a = 0 ∨ b = 0 then some 0 else
  if 2 ^ 64 ≤ a.toNat * b.toNat / d.toNat then none else
  if (if a ||| b ≤ 0xFFFFFFFF then (a * b) % d = 0 else
      UInt64.ofNat (a.toNat * b.toNat / d.toNat) * d = a * b) then some (UInt64.ofNat (a.toNat * b.toNat / d.toNat))
  else if UInt64.ofNat (a.toNat * b.toNat / d.toNat) + 1 < UInt64.ofNat (a.toNat * b.toNat / d.toNat) then none
  else some (UInt64.ofNat (a.toNat * b.toNat / d.toNat) + 1)

theorem ofNat_of_toNat {q : UInt64} {n : Nat} (h : q.toNat = n) : UInt64.ofNat n = q := by
  apply UInt64.toNat_inj.mp; rw [← h]; simp

/-- The source's `mulDiv64Ceil`. -/
theorem mulDivCeil_src (a b d : UInt64) (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat)
    (hin : s.stackSp.toNat ≤ inputStart.toNat) :
    (∃ q s', Math.mulDiv64Ceil a b d s = .ok q s' ∧ ceilRes a b d = some q ∧
      AgreeFrom inputStart s' s ∧ s'.cpiHandler = s.cpiHandler ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 8 ∧
      s'.stackSp.toNat ≤ s.stackSp.toNat) ∨
    (∃ s', Math.mulDiv64Ceil a b d s = .err Err.arithmeticOverflow s' ∧ ceilRes a b d = none ∧
      AgreeFrom inputStart s' s ∧ s'.cpiHandler = s.cpiHandler) := by
  unfold Math.mulDiv64Ceil ceilRes
  simp only [↓bind_apply, SolanaM.require]
  by_cases hd : d = 0
  · right; refine ⟨s, ?_, by simp [hd], AgreeFrom.refl _ _, rfl⟩; simp [hd, SolanaM.fail, andThen_err]
  have hdne : (d != 0) = true := by simpa using hd
  simp only [hdne, ite_true, SolanaM.pure, andThen_ok, hd, ite_false]
  by_cases hab : a = 0 ∨ b = 0
  · left
    have : (a == 0 || b == 0) = true := by rcases hab with h | h <;> simp [h]
    exact ⟨0, s, by simp [this, Pure.pure, SolanaM.pure], by simp [hab], AgreeFrom.refl _ _, rfl, by omega,
      Nat.le_refl _⟩
  have hab' : (a == 0 || b == 0) = false := by simp at hab ⊢; exact hab
  simp only [hab', Bool.false_eq_true, ite_false, hab, ↓bind_apply]
  rcases mulDiv64_src a b d s hsp hin with ⟨q, t, hm, -, hq, hag, hcpi, hsp1, hsp2⟩ | ⟨t, hm, hbad, hag, hcpi⟩
  · rw [hm]; simp only [andThen_ok]
    have hlt : ¬ 2 ^ 64 ≤ a.toNat * b.toNat / d.toNat := by have := q.toNat_lt; omega
    rw [ofNat_of_toNat hq]
    simp only [hlt, ite_false]
    by_cases hf : a ||| b ≤ 0xFFFFFFFF
    · simp only [hf, ite_true, beq_iff_eq]
      by_cases hr : a * b % d = 0
      · left; exact ⟨q, t, by simp [hr, Pure.pure, SolanaM.pure], by simp [hr], hag, hcpi, hsp1, hsp2⟩
      · simp only [hr, ite_false, checkedAdd64, ↓bind_apply, Pure.pure, SolanaM.pure, andThen_ok, SolanaM.require,
          GE.ge]
        by_cases hov : q ≤ q + 1
        · left; exact ⟨q + 1, t, by simp [hov, andThen_ok, SolanaM.pure], by simp [UInt64.not_lt.mpr hov], hag, hcpi,
            hsp1, hsp2⟩
        · right; exact ⟨t, by simp [hov, andThen_err, SolanaM.fail], by simp [UInt64.not_le.mp hov], hag, hcpi⟩
    · simp only [hf, ite_false, beq_iff_eq]
      by_cases hr : q * d = a * b
      · left; exact ⟨q, t, by simp [hr, Pure.pure, SolanaM.pure], by simp [hr], hag, hcpi, hsp1, hsp2⟩
      · simp only [hr, ite_false, checkedAdd64, ↓bind_apply, Pure.pure, SolanaM.pure, andThen_ok, SolanaM.require,
          GE.ge]
        by_cases hov : q ≤ q + 1
        · left; exact ⟨q + 1, t, by simp [hov, andThen_ok, SolanaM.pure], by simp [UInt64.not_lt.mpr hov], hag, hcpi,
            hsp1, hsp2⟩
        · right; exact ⟨t, by simp [hov, andThen_err, SolanaM.fail], by simp [UInt64.not_le.mp hov], hag, hcpi⟩
  · rw [hm]; simp only [andThen_err]
    have hbig : 2 ^ 64 ≤ a.toNat * b.toNat / d.toNat := hbad.resolve_left hd
    right; exact ⟨t, rfl, by simp [hbig], hag, hcpi⟩

/-- `mulDiv64Ceil` (1797..1855): the factors and divisor in r1..r3, the result stored at r4. Besides that store, it
writes only its callee `mulDiv64`'s 8-byte result below its own frame and `mulDiv64`'s 8 bytes below that one's. -/
theorem mulDivCeil_does :
    CallDoes is 1797 5 (fun reg _ => 4096 ≤ (reg 10).toNat ∧ (reg 10).toNat + 8192 < 2 ^ 64) (fun reg env v env' =>
      ∃ m : SvmState, { env with mem := m.mem } = m ∧
        (∀ x : UInt64, x.toNat < (reg 10).toNat - 8 ∨ (reg 10).toNat + 4096 ≤ x.toNat → m.mem x = env.mem x) ∧
        ((∃ q, ceilRes (reg 1) (reg 2) (reg 3) = some q ∧ v = 0 ∧ env' = m.writeU64 (reg 4) q) ∨
         (ceilRes (reg 1) (reg 2) (reg 3) = none ∧ v = Err.arithmeticOverflow ∧ env' = m))) := by
  intro reg f fs env o hd ⟨hr1, hr2⟩ h
  have hd' : ¬ 62 ≤ fs.length := by omega
  callee_sym 1809
  · refine ⟨_, _, ⟨env, rfl, fun _ _ => rfl, Or.inr ⟨by simp [ceilRes, *], ?_, rfl⟩⟩, h⟩; simp [set_apply]
  · refine ⟨_, _, ⟨env, rfl, fun _ _ => rfl, Or.inl ⟨0, by simp [ceilRes, *], ?_, ?_⟩⟩, h⟩
    · simp [set_apply]
    · simp [set_apply, store]
  · refine ⟨_, _, ⟨env, rfl, fun _ _ => rfl, Or.inl ⟨0, by simp [ceilRes, *], ?_, ?_⟩⟩, h⟩
    · simp [set_apply]
    · simp [set_apply, store]
  rename_i hd0 ha0 hb0
  obtain ⟨v1, e1, rg1, hQ, x0, x6, x7, x8, x9, x10, h⟩ := call_step (by simp) mulDiv64_does (by simp; omega) trivial h
  simp only [set_apply] at hQ x0 x6 x7 x8 x9 x10
  simp at hQ x6 x7 x8 x9 x10
  rcases hQ with ⟨hv, hdpos, q, hq, m, hB, he⟩ | ⟨hv, hbad, he⟩
  case inr =>
    rw [hv] at x0; rw [he] at h
    iterate 1 (rw [halts_iff] at h; simp [step, Src.get, set_apply, x0, x6, x7, x8, x9, x10, jumpTaken, Err.arithmeticOverflow] at h)
    exact ⟨_, _, ⟨env, rfl, fun _ _ => rfl, Or.inr ⟨by simp [ceilRes, hd0, ha0, hb0, hbad.resolve_left hd0],
      by simp [set_apply, x0], rfl⟩⟩, exit_returns (by simp) h⟩
  rw [hv] at x0; rw [he] at h
  have hlt : ¬ 2 ^ 64 ≤ (reg 1).toNat * (reg 2).toNat / (reg 3).toNat := by have := q.toNat_lt; omega
  have hq' := ofNat_of_toNat hq
  have hceil : ceilRes (reg 1) (reg 2) (reg 3) = if (if reg 1 ||| reg 2 ≤ 0xFFFFFFFF then reg 1 * reg 2 % reg 3 = 0
      else q * reg 3 = reg 1 * reg 2) then some q else if q + 1 < q then none else some (q + 1) := by
    simp only [ceilRes, hd0, ha0, hb0, hlt, hq', ite_false, false_or]
  have heta : { env with mem := (m.writeU64 (reg 10 + 18446744073709551608) q).mem } =
      m.writeU64 (reg 10 + 18446744073709551608) q := by rw [← hB.1]; rfl
  have hp : (reg 10 + 18446744073709551608).toNat = (reg 10).toNat - 8 := by
    rw [UInt64.toNat_add]; simp; omega
  have hfr : ∀ x : UInt64, x.toNat < (reg 10).toNat - 8 ∨ (reg 10).toNat + 4096 ≤ x.toNat →
      (m.writeU64 (reg 10 + 18446744073709551608) q).mem x = env.mem x := by
    intro x hx
    rw [Kit.mem_writeU64_outside _ _ _ _ (by simp only [UInt64.le_iff_toNat_le, hp]; simp; omega) (by
        rw [UInt64.add_assoc]; simp only [UInt64.reduceAdd, UInt64.add_zero]
        simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, hp]; omega)]
    refine hB.2 x fun k hk e => ?_
    have := congrArg UInt64.toNat e
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add] at this; simp at this; omega
  clear hB hq hdpos hlt
  iterate 6 (rw [halts_iff] at h; simp [step, Src.get, alu64, load, set_apply, x0, x6, x7, x8, x9, x10, mov32_ones,
    jumpTaken, Kit.readU64_writeU64_same] at h)
  by_cases hf : reg 1 ||| reg 2 ≤ 4294967295
  · simp only [hf, ite_true] at h hceil
    iterate 5 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply, x0, x6, x7, x8, x9, x10, jumpTaken, hd0] at h)
    by_cases hr : reg 1 * reg 2 % reg 3 = 0
    · simp only [hr, ite_true] at h hceil
      iterate 3 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply, x0, x6, x7, x8, x9, x10, store, jumpTaken] at h)
      exact ⟨_, _, ⟨_, heta, hfr, Or.inl ⟨q, hceil, by simp [set_apply], rfl⟩⟩, exit_returns (by simp) h⟩
    · simp only [hr, ite_false] at h hceil
      iterate 3 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply, x0, x6, x7, x8, x9, x10, jumpTaken, hr] at h)
      by_cases hov : q + 1 < q
      · simp only [hov, ite_true] at h hceil
        iterate 1 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply, x0, x6, x7, x8, x9, x10] at h)
        exact ⟨_, _, ⟨_, heta, hfr, Or.inr ⟨hceil, by simp [set_apply], rfl⟩⟩, exit_returns (by simp) h⟩
      · simp only [hov, ite_false] at h hceil
        iterate 2 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply, x0, x6, x7, x8, x9, x10, store] at h)
        exact ⟨_, _, ⟨_, heta, hfr, Or.inl ⟨q + 1, hceil, by simp [set_apply], rfl⟩⟩, exit_returns (by simp) h⟩
  · simp only [hf, ite_false] at h hceil
    iterate 5 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply, x0, x6, x7, x8, x9, x10, jumpTaken] at h)
    by_cases hr : q * reg 3 = reg 1 * reg 2
    · simp only [hr, ite_true] at h hceil
      iterate 2 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply, x0, x6, x7, x8, x9, x10, store, jumpTaken] at h)
      exact ⟨_, _, ⟨_, heta, hfr, Or.inl ⟨q, hceil, by simp [set_apply], rfl⟩⟩, exit_returns (by simp) h⟩
    · simp only [hr, ite_false] at h hceil
      iterate 3 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply, x0, x6, x7, x8, x9, x10, jumpTaken, hr] at h)
      by_cases hov : q + 1 < q
      · simp only [hov, ite_true] at h hceil
        iterate 1 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply, x0, x6, x7, x8, x9, x10] at h)
        exact ⟨_, _, ⟨_, heta, hfr, Or.inr ⟨hceil, by simp [set_apply], rfl⟩⟩, exit_returns (by simp) h⟩
      · simp only [hov, ite_false] at h hceil
        iterate 2 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply, x0, x6, x7, x8, x9, x10, store] at h)
        exact ⟨_, _, ⟨_, heta, hfr, Or.inl ⟨q + 1, hceil, by simp [set_apply], rfl⟩⟩, exit_returns (by simp) h⟩

end Spec.Amm
