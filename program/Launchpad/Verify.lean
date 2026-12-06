import LeanAmm.Verify
import Launchpad.Program

/-!
# The launchpad's arithmetic, verified (spec §10.1, Layer 1)

About the functions `Launchpad.Program` is compiled from, as lean-svm runs them, in the style of
`LeanAmm.Verify` (whose stepping lemmas these proofs reuse):

* `feeSplit_ok`: the fee is `⌈leg · bps / 10 000⌉`, so never less than the exact fee; the creator's,
  buyback's and treasury's shares add up to it exactly; the treasury gets the buyback's share or one
  lamport more; the creator gets no more than their rate.
* `surcharge_le`, `surcharge_zero`, `surcharge_antitone`: the anti-snipe surcharge is at most its
  start, never rises from one slot to the next, and is 0 from `snipeSlots` on.
* `curveSellStep_ok`: a sale takes from the reserve exactly `⌊x · t / (y + t)⌋`, never more than it
  holds, and leaves the curve's effective product no lower.

lean-amm's `swapStep_ok`, `depositStep_ok` and `withdrawStep_ok` (LeanAmm/Verify.lean) cover the step
functions the launchpad's AMM reuses unchanged. Still to come (spec §10): the curve buy, the whole
instructions (Layer 2) and the bytecode (Layer 3).
-/

namespace Launchpad.Verify

open LeanSVM LeanSVM.Math
open LeanAmm.Verify (bind_ok require_ok pure_ok checkedAdd64_ok mulDiv64_ok mulDiv64Ceil_ok toNat_lt)

/-! ## The fee and its split -/

theorem feeSplit_ok (leg feeBps creatorBps : UInt64) (s s' : SvmState) (fee c b t : UInt64)
    (hsp : 32 ≤ s.stackSp.toNat)
    (h : feeSplit leg feeBps creatorBps s = .ok (fee, c, b, t) s') :
    fee.toNat = (leg.toNat * feeBps.toNat + 9999) / 10000 ∧
    leg.toNat * feeBps.toNat ≤ fee.toNat * 10000 ∧
    c.toNat + b.toNat + t.toNat = fee.toNat ∧
    (t.toNat = b.toNat ∨ t.toNat = b.toNat + 1) ∧
    c.toNat ≤ leg.toNat * creatorBps.toNat / 10000 := by
  unfold feeSplit at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨_, rfl⟩ := require_ok h1
  obtain ⟨f, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, hf, hsp2⟩ := mulDiv64Ceil_ok 32 hsp (by omega) h2
  obtain ⟨c0, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨_, hc0, _⟩ := mulDiv64_ok 24 hsp2 (by omega) h3
  obtain ⟨hpure, rfl⟩ := pure_ok k3
  simp only [Prod.mk.injEq] at hpure
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hpure
  simp only [show (10000 : UInt64).toNat = 10000 from rfl] at hf hc0
  -- the creator's share, at most the fee
  have hcle : (if c0 ≤ f then c0 else f) ≤ f := by
    split
    · assumption
    · exact UInt64.le_refl f
  have hcN : (if c0 ≤ f then c0 else f).toNat ≤ f.toNat := UInt64.le_iff_toNat_le.mp hcle
  have hcc0 : (if c0 ≤ f then c0 else f).toNat ≤ c0.toNat := by
    split
    · exact Nat.le_refl _
    · rename_i hn; have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hn); omega
  generalize hcr : (if c0 ≤ f then c0 else f) = cr at hcN hcc0 ⊢
  have hp : (f - cr).toNat = f.toNat - cr.toNat := UInt64.toNat_sub_of_le f cr (UInt64.le_iff_toNat_le.mpr hcN)
  have hb : ((f - cr) / 2).toNat = (f.toNat - cr.toNat) / 2 := by rw [UInt64.toNat_div, hp]; rfl
  have hble : (f - cr) / 2 ≤ f - cr := UInt64.le_iff_toNat_le.mpr (by rw [hb, hp]; omega)
  have ht : (f - cr - (f - cr) / 2).toNat = (f.toNat - cr.toNat) - (f.toNat - cr.toNat) / 2 := by
    rw [UInt64.toNat_sub_of_le _ _ hble, hb, hp]
  refine ⟨hf, ?_, ?_, ?_, ?_⟩
  · rw [hf]; have := Nat.div_add_mod (leg.toNat * feeBps.toNat + 9999) 10000
    have := Nat.mod_lt (leg.toNat * feeBps.toNat + 9999) (by omega : 10000 > 0); omega
  · rw [ht, hb]; omega
  · rw [ht, hb]; omega
  · rw [← hc0]; exact hcc0

/-! ## The anti-snipe surcharge (its parameters are u16 in the pool, so the product fits) -/

theorem surcharge_zero (start slots elapsed : UInt64) (h : slots ≤ elapsed) :
    surcharge start slots elapsed = 0 := by
  unfold surcharge; simp [h]

theorem surcharge_le (start slots elapsed : UInt64) (hs : start.toNat < 65536) (hn : slots.toNat < 65536) :
    (surcharge start slots elapsed).toNat ≤ start.toNat := by
  unfold surcharge
  split
  · simp
  · rename_i he
    have he' : elapsed.toNat < slots.toNat := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp he)
    have hsub : (slots - elapsed).toNat = slots.toNat - elapsed.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    have hmul : (start * (slots - elapsed)).toNat = start.toNat * (slots.toNat - elapsed.toNat) := by
      rw [UInt64.toNat_mul, hsub]
      apply Nat.mod_eq_of_lt
      have : start.toNat * (slots.toNat - elapsed.toNat) ≤ 65535 * 65535 :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    rw [UInt64.toNat_div, hmul]
    apply Nat.div_le_of_le_mul
    have : start.toNat * (slots.toNat - elapsed.toNat) ≤ start.toNat * slots.toNat :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_comm slots.toNat]; exact this

/-- One slot later, the surcharge is no higher. -/
theorem surcharge_antitone (start slots elapsed : UInt64) (hs : start.toNat < 65536) (hn : slots.toNat < 65536)
    (he : elapsed.toNat < 18446744073709551615) :
    (surcharge start slots (elapsed + 1)).toNat ≤ (surcharge start slots elapsed).toNat := by
  have h1 : (elapsed + 1).toNat = elapsed.toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  unfold surcharge
  by_cases ha : slots ≤ elapsed + 1
  · simp [ha]
  · have ha' : (elapsed + 1).toNat < slots.toNat := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp ha)
    have hb : ¬ slots ≤ elapsed := fun hle => by
      have := UInt64.le_iff_toNat_le.mp hle; omega
    simp only [ha, hb, if_false]
    have hsub1 : (slots - (elapsed + 1)).toNat = slots.toNat - (elapsed.toNat + 1) := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
    have hsub0 : (slots - elapsed).toNat = slots.toNat - elapsed.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    have fits : ∀ k, k ≤ slots.toNat → (start.toNat * k) % 18446744073709551616 = start.toNat * k := by
      intro k hk; apply Nat.mod_eq_of_lt
      have : start.toNat * k ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
      omega
    rw [UInt64.toNat_div, UInt64.toNat_div, UInt64.toNat_mul, UInt64.toNat_mul, hsub1, hsub0,
      fits _ (by omega), fits _ (by omega)]
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

/-! ## A sale on the curve -/

theorem curveSellStep_ok (x y realSol tokens gross : UInt64) (s s' : SvmState) (hsp : 32 ≤ s.stackSp.toNat)
    (h : curveSellStep x y realSol tokens s = .ok gross s') :
    gross.toNat = x.toNat * tokens.toNat / (y.toNat + tokens.toNat) ∧
    0 < gross.toNat ∧ gross.toNat ≤ realSol.toNat ∧
    (x.toNat - gross.toNat) * (y.toNat + tokens.toNat) ≥ x.toNat * y.toNat := by
  unfold curveSellStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨_, rfl⟩ := require_ok h1
  obtain ⟨total, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨ht, rfl⟩ := checkedAdd64_ok h2
  obtain ⟨g, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hd, hg, _⟩ := mulDiv64_ok 32 hsp (by omega) h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hc, rfl⟩ := require_ok h4
  obtain ⟨rfl, rfl⟩ := pure_ok k4
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hpos, hle⟩ := hc
  rw [ht] at hg hd
  refine ⟨hg, UInt64.lt_iff_toNat_lt.mp hpos, UInt64.le_iff_toNat_le.mp hle, ?_⟩
  -- (x − ⌊x·t/(y+t)⌋)·(y+t) ≥ x·(y+t) − x·t = x·y
  have hfloor : g.toNat * (y.toNat + tokens.toNat) ≤ x.toNat * tokens.toNat := by
    rw [hg]; exact Nat.div_mul_le_self _ _
  have hgx : g.toNat ≤ x.toNat := by
    rw [hg]; apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (y.toNat + tokens.toNat)]; exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.sub_mul]
  have : x.toNat * (y.toNat + tokens.toNat) = x.toNat * y.toNat + x.toNat * tokens.toNat := Nat.mul_add _ _ _
  omega

end Launchpad.Verify
