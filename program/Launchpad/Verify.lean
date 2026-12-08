import Kit
import LeanAmm.Verify
import Launchpad.Program

/-!
# The launchpad's arithmetic, verified (spec §10.1, Layer 1)

About the functions `Launchpad.Program` is compiled from, as lean-svm runs them, in the style of
`LeanAmm.Verify` (whose stepping lemmas these proofs reuse):

* `feeSplit_ok`: the rates were checked (the fee's at most 10 000 bps, the creator's at most the fee's); the fee
  is `⌈leg · bps / 10 000⌉`, so never less than the exact fee; the creator gets exactly `⌊leg · creatorBps /
  10 000⌋`, the buyback half of the rest rounded down, the treasury the rest (the buyback's share or one lamport
  more); the three add up to the fee exactly.
* `surcharge_eq`: the anti-snipe surcharge is `⌊start · (slots − elapsed) / slots⌋` before `slots`, 0 from then on;
  `surcharge_le`, `surcharge_zero`, `surcharge_antitone`: so it is at most its start, never rises from one slot to
  the next, and is 0 from `snipeSlots` on.
* `curveSellStep_ok`: a sale takes from the reserve exactly `⌊x · t / (y + t)⌋`, never more than it
  holds, and leaves the curve's effective product no lower.
* `curveBuyStep_ok`: a buy sells at least one token and at least the buyer's minimum, never more than the
  curve has left; the effective product never falls; an ordinary buy pays the fee on its whole amount and
  gets `⌊y · net / (x + net)⌋`; the final buy gets every token left for exactly `⌈x · real / (y − real)⌉`,
  which with its fee is within what the buyer offered.

All of them rest on Lean's three standard axioms only: the multiply-and-divide lemmas are Kit's
kernel-checked ones, not lean-svm's (which use `bv_decide`'s native-code checks). lean-amm's
`swapStep_ok`, `depositStep_ok` and `withdrawStep_ok` cover the step functions the launchpad's AMM reuses
unchanged (kernel-checked again in `AmmProofs.Checks`). Still to come: the whole instructions (Layer 2)
and the bytecode (Layer 3).
-/

namespace Launchpad.Verify

open LeanSVM LeanSVM.Math
open LeanAmm.Verify (bind_ok require_ok pure_ok toNat_lt)

/-! The arithmetic lemmas, from Kit's kernel-checked multiply-and-divide (lean-svm's own specification of it
rests on `bv_decide`, whose native-code checks add axioms): every theorem below rests on Lean's standard
axioms only (`make proofs`). -/

theorem checkedAdd64_ok {a b r : UInt64} {s s' : SvmState} (h : checkedAdd64 a b s = .ok r s') :
    r.toNat = a.toNat + b.toNat ∧ s' = s :=
  let ⟨h1, _, h3⟩ := Kit.checkedAdd64_ok h; ⟨h1, h3⟩

theorem mulDiv64_ok {a b d q : UInt64} {s s' : SvmState} (n : Nat) (hsp : n ≤ s.stackSp.toNat) (h8 : 8 ≤ n)
    (h : mulDiv64 a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = a.toNat * b.toNat / d.toNat ∧ n - 8 ≤ s'.stackSp.toNat :=
  let ⟨h1, h2, h3, _⟩ := Kit.mulDiv64_ok n hsp h8 h; ⟨h1, h2, h3⟩

theorem mulDiv64Ceil_ok {a b d q : UInt64} {s s' : SvmState} (n : Nat) (hsp : n ≤ s.stackSp.toNat) (h8 : 8 ≤ n)
    (h : mulDiv64Ceil a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ n - 8 ≤ s'.stackSp.toNat :=
  Kit.mulDiv64Ceil_ok n hsp h8 h

/-! ## The fee and its split -/

theorem feeSplit_ok (leg feeBps creatorBps : UInt64) (s s' : SvmState) (fee c b t : UInt64)
    (hsp : 32 ≤ s.stackSp.toNat)
    (h : feeSplit leg feeBps creatorBps s = .ok (fee, c, b, t) s') :
    fee.toNat = (leg.toNat * feeBps.toNat + 9999) / 10000 ∧
    leg.toNat * feeBps.toNat ≤ fee.toNat * 10000 ∧
    c.toNat + b.toNat + t.toNat = fee.toNat ∧
    (t.toNat = b.toNat ∨ t.toNat = b.toNat + 1) ∧
    c.toNat = leg.toNat * creatorBps.toNat / 10000 ∧
    b.toNat = (fee.toNat - c.toNat) / 2 ∧
    feeBps.toNat ≤ 10000 ∧ creatorBps.toNat ≤ feeBps.toNat := by
  unfold feeSplit at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hr, rfl⟩ := require_ok h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨hr1, hr2⟩ := hr
  have hr1' : feeBps.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp hr1
  have hr2' : creatorBps.toNat ≤ feeBps.toNat := UInt64.le_iff_toNat_le.mp hr2
  obtain ⟨f, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, hf, hsp2⟩ := mulDiv64Ceil_ok 32 hsp (by omega) h2
  obtain ⟨c0, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨_, hc0, _⟩ := mulDiv64_ok 24 hsp2 (by omega) h3
  obtain ⟨hpure, rfl⟩ := pure_ok k3
  simp only [Prod.mk.injEq] at hpure
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hpure
  simp only [show (10000 : UInt64).toNat = 10000 from rfl] at hf hc0
  -- the creator's share at their rate is at most the fee (their rate is at most the fee's)
  have hc0f : c0 ≤ f := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [hc0, hf]
    exact Nat.div_le_div_right (Nat.le_trans (Nat.mul_le_mul_left _ hr2') (Nat.le_add_right _ _))
  have hcr0 : (if c0 ≤ f then c0 else f) = c0 := if_pos hc0f
  -- the creator's share, at most the fee
  have hcle : (if c0 ≤ f then c0 else f) ≤ f := by rw [hcr0]; exact hc0f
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
  rw [hcr0] at hcr
  subst hcr
  refine ⟨hf, ?_, ?_, ?_, hc0, hb, hr1', hr2'⟩
  · rw [hf]; have := Nat.div_add_mod (leg.toNat * feeBps.toNat + 9999) 10000
    have := Nat.mod_lt (leg.toNat * feeBps.toNat + 9999) (by omega : 10000 > 0); omega
  · rw [ht, hb]; omega
  · rw [ht, hb]; omega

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

/-- The surcharge, exactly, for the u16 parameters a pool stores: `start · (slots − elapsed) / slots` rounded down
while `elapsed < slots`, and 0 from `slots` on (so always 0 when `slots` is 0). -/
theorem surcharge_eq (start slots elapsed : UInt64) (hs : start.toNat < 65536) (hn : slots.toNat < 65536) :
    (surcharge start slots elapsed).toNat =
      if slots.toNat ≤ elapsed.toNat then 0 else start.toNat * (slots.toNat - elapsed.toNat) / slots.toNat := by
  unfold surcharge
  by_cases he : slots ≤ elapsed
  · have := UInt64.le_iff_toNat_le.mp he
    simp [he, this]
  · have he' : elapsed.toNat < slots.toNat := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp he)
    have hsub : (slots - elapsed).toNat = slots.toNat - elapsed.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    have hmul : (start * (slots - elapsed)).toNat = start.toNat * (slots.toNat - elapsed.toNat) := by
      rw [UInt64.toNat_mul, hsub]
      apply Nat.mod_eq_of_lt
      have : start.toNat * (slots.toNat - elapsed.toNat) ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
      omega
    rw [if_neg (show ¬ (elapsed ≥ slots) from he), if_neg (show ¬ (slots.toNat ≤ elapsed.toNat) by omega),
      UInt64.toNat_div, hmul]

/-- `feeSplit`'s fee, and the stack it leaves (for chaining it inside other steps). -/
theorem feeSplit_fee (leg feeBps creatorBps : UInt64) (s s' : SvmState) (fee c b t : UInt64)
    (n : Nat) (hsp : n ≤ s.stackSp.toNat) (h16 : 16 ≤ n)
    (h : feeSplit leg feeBps creatorBps s = .ok (fee, c, b, t) s') :
    fee.toNat = (leg.toNat * feeBps.toNat + 9999) / 10000 ∧ n - 16 ≤ s'.stackSp.toNat := by
  unfold feeSplit at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨_, rfl⟩ := require_ok h1
  obtain ⟨f, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, hf, hsp2⟩ := mulDiv64Ceil_ok n hsp (by omega) h2
  obtain ⟨c0, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨_, _, hsp3⟩ := mulDiv64_ok (n - 8) hsp2 (by omega) h3
  obtain ⟨hpure, rfl⟩ := pure_ok k3
  simp only [Prod.mk.injEq] at hpure
  obtain ⟨rfl, -, -, -⟩ := hpure
  simp only [show (10000 : UInt64).toNat = 10000 from rfl] at hf
  exact ⟨hf, by omega⟩

/-- `⌈a / d⌉ · d ≥ a`. -/
theorem ceil_mul_ge (a d : Nat) (hd : 0 < d) : (a + d - 1) / d * d ≥ a := by
  have h1 := Nat.div_add_mod (a + d - 1) d
  have h2 := Nat.mod_lt (a + d - 1) hd
  have h3 : (a + d - 1) / d * d = d * ((a + d - 1) / d) := Nat.mul_comm _ _
  omega

/-! ## A buy on the curve -/

/-- A buy on the curve that succeeds: it sells at least one token, never more than the curve has left
for sale and at least the buyer's minimum; the curve's effective product `x · y` never falls; and either
it is an ordinary buy (the fee on `gross` rounded up, the rest in, `⌊y · net / (x + net)⌋` out, fewer than
are left) or it is the final buy (every token left, for exactly `⌈x · real / (y − real)⌉`, which with its
fee is within what the buyer offered, for more than 0, taken only when the ordinary quote on `gross` would have
sold every token left). The branch is the program's: the ordinary quote below what is left, or not. -/
theorem curveBuyStep_ok (x y real gross feeBps creatorBps minOut out net leg : UInt64) (s s' : SvmState)
    (hsp : 64 ≤ s.stackSp.toNat)
    (h : curveBuyStep x y real gross feeBps creatorBps minOut s = .ok (out, net, leg) s') :
    0 < out.toNat ∧ out.toNat ≤ real.toNat ∧ minOut.toNat ≤ out.toNat ∧ out.toNat < y.toNat ∧
    (x.toNat + net.toNat) * (y.toNat - out.toNat) ≥ x.toNat * y.toNat ∧
    ((out.toNat < real.toNat ∧ leg = gross ∧
        net.toNat = gross.toNat - (gross.toNat * feeBps.toNat + 9999) / 10000 ∧
        out.toNat = y.toNat * net.toNat / (x.toNat + net.toNat)) ∨
     (out = real ∧ leg = net ∧
        net.toNat = (x.toNat * real.toNat + (y.toNat - real.toNat) - 1) / (y.toNat - real.toNat) ∧
        net.toNat + (net.toNat * feeBps.toNat + 9999) / 10000 ≤ gross.toNat ∧ 0 < net.toNat ∧
        real.toNat ≤ y.toNat * (gross.toNat - (gross.toNat * feeBps.toNat + 9999) / 10000) /
          (x.toNat + (gross.toNat - (gross.toNat * feeBps.toNat + 9999) / 10000)))) := by
  unfold curveBuyStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hc1, rfl⟩ := require_ok h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
  obtain ⟨hreal0, hyr⟩ := hc1
  have hreal0' := UInt64.lt_iff_toNat_lt.mp hreal0
  have hyr' := UInt64.lt_iff_toNat_lt.mp hyr
  obtain ⟨⟨fee, c, b, t⟩, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hfee, hsp2⟩ := feeSplit_fee gross feeBps creatorBps s1 s2 fee c b t 64 hsp (by omega) h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hc2, rfl⟩ := require_ok h3
  simp only [decide_eq_true_eq] at hc2
  have hfg := UInt64.lt_iff_toNat_lt.mp hc2
  have hnet : (gross - fee).toNat = gross.toNat - fee.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  obtain ⟨total, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨htot, rfl⟩ := checkedAdd64_ok h4
  obtain ⟨o, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨_, ho, hsp5⟩ := mulDiv64_ok 48 hsp2 (by omega) h5
  split at k5
  · -- the final buy
    rename_i hge
    have hge' := UInt64.le_iff_toNat_le.mp hge
    have hd : (y - real).toNat = y.toNat - real.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    obtain ⟨need, s6, h6, k6⟩ := bind_ok k5
    obtain ⟨_, hneed, hsp6⟩ := mulDiv64Ceil_ok 40 hsp5 (by omega) h6
    obtain ⟨⟨fee2, c2, b2, t2⟩, s7, h7, k7⟩ := bind_ok k6
    obtain ⟨hfee2, _⟩ := feeSplit_fee need feeBps creatorBps s6 s7 fee2 c2 b2 t2 32 hsp6 (by omega) h7
    obtain ⟨paid, s8, h8, k8⟩ := bind_ok k7
    obtain ⟨hpaid, rfl⟩ := checkedAdd64_ok h8
    obtain ⟨_, s9, h9, k9⟩ := bind_ok k8
    obtain ⟨hc3, rfl⟩ := require_ok h9
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc3
    obtain ⟨⟨hn0, hpg⟩, hmin⟩ := hc3
    have hpg' := UInt64.le_iff_toNat_le.mp hpg
    have hmin' := UInt64.le_iff_toNat_le.mp hmin
    obtain ⟨hp, rfl⟩ := pure_ok k9
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    rw [hd] at hneed
    -- (x + need)(y − real) = x(y − real) + need(y − real) ≥ x·y − x·real + x·real
    have hceil := ceil_mul_ge (x.toNat * real.toNat) (y.toNat - real.toNat) (by omega)
    rw [← hneed] at hceil
    have hxr : x.toNat * real.toNat ≤ x.toNat * y.toNat := Nat.mul_le_mul_left _ (by omega)
    have hexp : (x.toNat + need.toNat) * (y.toNat - real.toNat) =
        x.toNat * (y.toNat - real.toNat) + need.toNat * (y.toNat - real.toNat) := Nat.add_mul _ _ _
    have hsub : x.toNat * (y.toNat - real.toNat) = x.toNat * y.toNat - x.toNat * real.toNat := Nat.mul_sub _ _ _
    have hge2 : real.toNat ≤ y.toNat * (gross.toNat - (gross.toNat * feeBps.toNat + 9999) / 10000) /
        (x.toNat + (gross.toNat - (gross.toNat * feeBps.toNat + 9999) / 10000)) := by
      rw [← hfee, ← hnet, ← htot, ← ho]; exact hge'
    refine ⟨hreal0', Nat.le_refl _, hmin', hyr', by omega, Or.inr ⟨rfl, rfl, hneed, ?_,
      UInt64.lt_iff_toNat_lt.mp hn0, hge2⟩⟩
    rw [← hfee2]; omega
  · -- an ordinary buy
    rename_i hlt
    have hlt' : o.toNat < real.toNat := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hlt)
    obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
    obtain ⟨hc3, rfl⟩ := require_ok h6
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc3
    obtain ⟨ho0, hmin⟩ := hc3
    obtain ⟨hp, rfl⟩ := pure_ok k6
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    rw [htot, hnet] at ho
    have hfloor : o.toNat * (x.toNat + (gross.toNat - fee.toNat)) ≤ y.toNat * (gross.toNat - fee.toNat) := by
      rw [ho]; exact Nat.div_mul_le_self _ _
    have hexp : (x.toNat + (gross.toNat - fee.toNat)) * (y.toNat - o.toNat) =
        (x.toNat + (gross.toNat - fee.toNat)) * y.toNat - (x.toNat + (gross.toNat - fee.toNat)) * o.toNat := Nat.mul_sub _ _ _
    have hexp2 : (x.toNat + (gross.toNat - fee.toNat)) * y.toNat = x.toNat * y.toNat + y.toNat * (gross.toNat - fee.toNat) := by
      rw [Nat.add_mul, Nat.mul_comm (gross.toNat - fee.toNat)]
    have hcomm : (x.toNat + (gross.toNat - fee.toNat)) * o.toNat = o.toNat * (x.toNat + (gross.toNat - fee.toNat)) := Nat.mul_comm _ _
    refine ⟨UInt64.lt_iff_toNat_lt.mp ho0, by omega, UInt64.le_iff_toNat_le.mp hmin, by omega, ?_,
      Or.inl ⟨hlt', rfl, ?_, ?_⟩⟩
    · rw [hnet]; omega
    · rw [hnet, hfee]
    · rw [hnet]; exact ho

/-! ## A sale on the curve -/

theorem curveSellStep_ok (x y realSol tokens gross : UInt64) (s s' : SvmState) (hsp : 32 ≤ s.stackSp.toNat)
    (h : curveSellStep x y realSol tokens s = .ok gross s') :
    gross.toNat = x.toNat * tokens.toNat / (y.toNat + tokens.toNat) ∧
    0 < gross.toNat ∧ gross.toNat ≤ realSol.toNat ∧
    (x.toNat - gross.toNat) * (y.toNat + tokens.toNat) ≥ x.toNat * y.toNat ∧
    0 < tokens.toNat ∧ y.toNat + tokens.toNat < 2 ^ 64 := by
  unfold curveSellStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨htk, rfl⟩ := require_ok h1
  simp only [decide_eq_true_eq] at htk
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
  refine ⟨hg, UInt64.lt_iff_toNat_lt.mp hpos, UInt64.le_iff_toNat_le.mp hle, ?_, UInt64.lt_iff_toNat_lt.mp htk,
    by rw [← ht]; exact total.toNat_lt⟩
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
