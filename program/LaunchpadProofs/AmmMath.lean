import Launchpad.Verify
import LeanAmm.Math
import LaunchpadProofs.Omega

/-!
# lean-amm's steps, on the kit's multiply-and-divide

lean-amm's `LeanAmm.Verify` proves its swap, deposit and withdraw steps from lean-svm's specification of the
128-bit multiply-and-divide, whose bit-level lemmas rest on `bv_decide`'s native certificates. The same proofs
here use the kit's copies (`Launchpad.Verify.mulDiv64_ok`, shown equal to lean-svm's), so they rest on Lean's
three standard axioms only.
-/

namespace LaunchpadProofs

open LeanSVM Kit LeanAmm

theorem swapStep_ok (resIn resOut amountIn minOut : UInt64) (fee : UInt16) (s s' : SvmState)
    (out newIn newOut : UInt64) (hsp : 32 ≤ s.stackSp.toNat)
    (h : swapStep resIn resOut amountIn minOut fee s = .ok (out, newIn, newOut) s') :
    out.toNat = Math.swapOut resIn.toNat resOut.toNat amountIn.toNat fee.toNat ∧
    newIn.toNat = resIn.toNat + amountIn.toNat ∧
    newOut.toNat = resOut.toNat - out.toNat ∧
    newIn.toNat * newOut.toNat ≥ resIn.toNat * resOut.toNat ∧
    0 < newOut.toNat ∧ minOut.toNat ≤ out.toNat ∧
    0 < resIn.toNat ∧ 0 < resOut.toNat ∧ fee.toNat ≤ 1000 ∧ 0 < out.toNat := by
  unfold swapStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hres, rfl⟩ := require_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hfee, rfl⟩ := require_ok h2
  obtain ⟨inAfterFee, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨_, hq1, hsp3⟩ := Launchpad.Verify.mulDiv64_ok 32 hsp (by omega) h3
  obtain ⟨total, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨ht, rfl⟩ := Launchpad.Verify.checkedAdd64_ok h4
  obtain ⟨o, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨_, hq2, _⟩ := Launchpad.Verify.mulDiv64_ok 24 hsp3 (by omega) h5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨hcheck, rfl⟩ := require_ok h6
  obtain ⟨ni, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨hni, rfl⟩ := Launchpad.Verify.checkedAdd64_ok h7
  obtain ⟨hpure, rfl⟩ := pure_ok k7
  simp only [Prod.mk.injEq] at hpure
  obtain ⟨h_o, h_ni, h_no⟩ := hpure
  subst o; subst ni; subst newOut
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hres hcheck
  obtain ⟨⟨hpos, hge⟩, hlt⟩ := hcheck
  have hfeeN : fee.toNat ≤ 1000 := by
    simp only [decide_eq_true_eq] at hfee
    exact UInt16.le_iff_toNat_le.mp hfee
  have hfactor : (10000 - fee.toUInt64).toNat = 10000 - fee.toNat := by
    rw [UInt64.toNat_sub_of_le]
    · simp
    · exact UInt64.le_iff_toNat_le.mpr (by simp; omega)
  have hout : out.toNat = Math.swapOut resIn.toNat resOut.toNat amountIn.toNat fee.toNat := by
    unfold Math.swapOut Math.feeDenom
    rw [hq2, ht, hq1, hfactor]
    simp
  have hltN := UInt64.lt_iff_toNat_lt.mp hlt
  have hnewOut : (resOut - out).toNat = resOut.toNat - out.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hlt)
  obtain ⟨hr1, hr2⟩ := hres
  refine ⟨hout, hni, hnewOut, ?_, by omega, UInt64.le_iff_toNat_le.mp hge, UInt64.lt_iff_toNat_lt.mp hr1,
    UInt64.lt_iff_toNat_lt.mp hr2, hfeeN, UInt64.lt_iff_toNat_lt.mp hpos⟩
  rw [hni, hnewOut, hout]
  exact Math.swap_keeps_k _ _ _ _

private theorem le_toNat' {a b : UInt64} (h : a ≤ b) : a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le.mp h
private theorem lt_toNat' {a b : UInt64} (h : a < b) : a.toNat < b.toNat := UInt64.lt_iff_toNat_lt.mp h

theorem depositStep_ok (maxA maxB resA resB supply minShares : UInt64) (s s' : SvmState)
    (shares payA payB newA newB newSupply : UInt64) (hsp : 32 ≤ s.stackSp.toNat)
    (h : depositStep maxA maxB resA resB supply minShares s = .ok (shares, payA, payB, newA, newB, newSupply) s') :
    shares.toNat = Math.sharesFor maxA.toNat maxB.toNat resA.toNat resB.toNat supply.toNat ∧
    payA.toNat = Math.cost shares.toNat resA.toNat supply.toNat ∧
    payB.toNat = Math.cost shares.toNat resB.toNat supply.toNat ∧
    payA.toNat ≤ maxA.toNat ∧ payB.toNat ≤ maxB.toNat ∧ minShares.toNat ≤ shares.toNat ∧
    newA.toNat = resA.toNat + payA.toNat ∧ newB.toNat = resB.toNat + payB.toNat ∧
    newSupply.toNat = supply.toNat + shares.toNat ∧
    newA.toNat * supply.toNat ≥ resA.toNat * newSupply.toNat ∧
    newB.toNat * supply.toNat ≥ resB.toNat * newSupply.toNat ∧
    0 < supply.toNat ∧ 0 < resA.toNat ∧ 0 < resB.toNat ∧ 0 < shares.toNat ∧
    maxA.toNat * supply.toNat / resA.toNat < 2 ^ 64 ∧ maxB.toNat * supply.toNat / resB.toNat < 2 ^ 64 := by
  unfold depositStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hsup, rfl⟩ := require_ok h1
  obtain ⟨sA, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hrA, hqA, hsp2⟩ := Launchpad.Verify.mulDiv64_ok 32 hsp (by omega) h2
  obtain ⟨sB, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hrB, hqB, hsp3⟩ := Launchpad.Verify.mulDiv64_ok 24 hsp2 (by omega) h3
  have fitA : maxA.toNat * supply.toNat / resA.toNat < 2 ^ 64 := by rw [← hqA]; exact sA.toNat_lt
  have fitB : maxB.toNat * supply.toNat / resB.toNat < 2 ^ 64 := by rw [← hqB]; exact sB.toNat_lt
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hmin, rfl⟩ := require_ok h4
  obtain ⟨pA, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨hsP, hpA, hsp5⟩ := Launchpad.Verify.mulDiv64Ceil_ok 16 hsp3 (by omega) h5
  obtain ⟨pB, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨_, hpB, _⟩ := Launchpad.Verify.mulDiv64Ceil_ok 8 hsp5 (by omega) h6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨hmax, rfl⟩ := require_ok h7
  obtain ⟨nA, s8, h8, k8⟩ := bind_ok k7
  obtain ⟨hnA, rfl⟩ := Launchpad.Verify.checkedAdd64_ok h8
  obtain ⟨nB, s9, h9, k9⟩ := bind_ok k8
  obtain ⟨hnB, rfl⟩ := Launchpad.Verify.checkedAdd64_ok h9
  obtain ⟨nS, s10, h10, k10⟩ := bind_ok k9
  obtain ⟨hnS, rfl⟩ := Launchpad.Verify.checkedAdd64_ok h10
  obtain ⟨hpure, rfl⟩ := pure_ok k10
  simp only [Prod.mk.injEq] at hpure
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hpure
  subst pA; subst pB; subst nA; subst nB; subst nS
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmin hmax
  -- the shares: the smaller of the two proportions
  have hshares : shares.toNat = Math.sharesFor maxA.toNat maxB.toNat resA.toNat resB.toNat supply.toNat := by
    unfold Math.sharesFor
    rw [← e1, ← hqA, ← hqB]
    by_cases hle : sA ≤ sB
    · simp only [hle, ite_true]; exact (Nat.min_eq_left (le_toNat' hle)).symm
    · simp only [hle, ite_false]
      have : sB.toNat < sA.toNat := by
        have := mt UInt64.le_iff_toNat_le.mpr hle
        omega
      exact (Nat.min_eq_right (Nat.le_of_lt this)).symm
  subst shares
  simp only [decide_eq_true_eq] at hsup
  refine ⟨hshares, hpA, hpB, le_toNat' hmax.1, le_toNat' hmax.2, le_toNat' hmin.2, hnA, hnB, hnS, ?_, ?_,
    lt_toNat' hsup, hrA, hrB, lt_toNat' hmin.1, fitA, fitB⟩
  · rw [hnA, hnS, hpA]; exact Math.deposit_keeps_share_value _ _ _ hsP
  · rw [hnB, hnS, hpB]; exact Math.deposit_keeps_share_value _ _ _ hsP

theorem withdrawStep_ok (shares resA resB supply minA minB : UInt64) (s s' : SvmState)
    (outA outB newA newB newSupply : UInt64) (hsp : 32 ≤ s.stackSp.toNat)
    (h : withdrawStep shares resA resB supply minA minB s = .ok (outA, outB, newA, newB, newSupply) s') :
    outA.toNat = Math.payout shares.toNat resA.toNat supply.toNat ∧
    outB.toNat = Math.payout shares.toNat resB.toNat supply.toNat ∧
    minA.toNat ≤ outA.toNat ∧ minB.toNat ≤ outB.toNat ∧
    outA.toNat ≤ resA.toNat ∧ outB.toNat ≤ resB.toNat ∧
    newA.toNat = resA.toNat - outA.toNat ∧ newB.toNat = resB.toNat - outB.toNat ∧
    newSupply.toNat = supply.toNat - shares.toNat ∧ Math.locked ≤ newSupply.toNat ∧
    (0 < resA.toNat → 0 < newA.toNat) ∧ (0 < resB.toNat → 0 < newB.toNat) ∧
    newA.toNat * supply.toNat ≥ resA.toNat * newSupply.toNat ∧
    newB.toNat * supply.toNat ≥ resB.toNat * newSupply.toNat ∧
    0 < shares.toNat ∧ shares.toNat + Math.locked ≤ supply.toNat := by
  unfold withdrawStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hreq, rfl⟩ := require_ok h1
  obtain ⟨oA, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hsP, hoA, hsp2⟩ := Launchpad.Verify.mulDiv64_ok 32 hsp (by omega) h2
  obtain ⟨oB, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨_, hoB, _⟩ := Launchpad.Verify.mulDiv64_ok 24 hsp2 (by omega) h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hmins, rfl⟩ := require_ok h4
  obtain ⟨hpure, rfl⟩ := pure_ok k4
  simp only [Prod.mk.injEq] at hpure
  obtain ⟨e1, e2, e3, e4, e5⟩ := hpure
  subst oA; subst oB; subst newA; subst newB; subst newSupply
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hreq hmins
  obtain ⟨⟨hsh, hlock⟩, hle⟩ := hreq
  have hlockN : (locked : UInt64).toNat = 1000 := rfl
  have hlockLt := lt_toNat' hlock
  rw [hlockN] at hlockLt
  have hcap : (supply - locked).toNat = supply.toNat - 1000 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hlock), hlockN]
  have hleN : shares.toNat ≤ supply.toNat - 1000 := by have := le_toNat' hle; omega
  have hshN := lt_toNat' hsh
  simp only [UInt64.toNat_zero] at hshN
  -- each payout is at most the shares' worth, and less than the reserve
  have hA := Math.payout_at_most_worth shares.toNat resA.toNat supply.toNat
  have hB := Math.payout_at_most_worth shares.toNat resB.toNat supply.toNat
  have hAr := Math.payout_within_reserve shares.toNat resA.toNat supply.toNat (by omega)
  have hBr := Math.payout_within_reserve shares.toNat resB.toNat supply.toNat (by omega)
  have hpA : outA.toNat = Math.payout shares.toNat resA.toNat supply.toNat := hoA
  have hpB : outB.toNat = Math.payout shares.toNat resB.toNat supply.toNat := hoB
  have hleA : outA ≤ resA := UInt64.le_iff_toNat_le.mpr (by rw [hpA]; exact hAr)
  have hleB : outB ≤ resB := UInt64.le_iff_toNat_le.mpr (by rw [hpB]; exact hBr)
  have hnA : (resA - outA).toNat = resA.toNat - outA.toNat := UInt64.toNat_sub_of_le _ _ hleA
  have hnB : (resB - outB).toNat = resB.toNat - outB.toNat := UInt64.toNat_sub_of_le _ _ hleB
  have hnS : (supply - shares).toNat = supply.toNat - shares.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  -- a withdrawal leaves something behind: the locked shares are never paid out
  have keeps (out res : Nat) (hout : out * supply.toNat ≤ shares.toNat * res) (hres : 0 < res) : out < res := by
    have hlt : shares.toNat * res < supply.toNat * res := Nat.mul_lt_mul_of_pos_right (by omega) hres
    exact Nat.lt_of_mul_lt_mul_right (by rw [Nat.mul_comm res]; omega : out * supply.toNat < res * supply.toNat)
  refine ⟨hpA, hpB, le_toNat' hmins.1, le_toNat' hmins.2, by rw [hpA]; exact hAr, by rw [hpB]; exact hBr,
    hnA, hnB, hnS, by unfold Math.locked; omega, ?_, ?_, ?_, ?_, hshN, by unfold Math.locked; omega⟩
  · intro hr; rw [hnA]; have := keeps outA.toNat resA.toNat (by rw [hpA]; exact hA) hr; omega
  · intro hr; rw [hnB]; have := keeps outB.toNat resB.toNat (by rw [hpB]; exact hB) hr; omega
  · rw [hnA, hnS, hpA]; exact Math.withdrawal_keeps_share_value _ _ _ (by omega)
  · rw [hnB, hnS, hpB]; exact Math.withdrawal_keeps_share_value _ _ _ (by omega)

end LaunchpadProofs
