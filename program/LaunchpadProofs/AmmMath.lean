import Launchpad.Verify
import LeanAmm.Math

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
    0 < newOut.toNat ∧ minOut.toNat ≤ out.toNat := by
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
  refine ⟨hout, hni, hnewOut, ?_, by omega, UInt64.le_iff_toNat_le.mp hge⟩
  rw [hni, hnewOut, hout]
  exact Math.swap_keeps_k _ _ _ _

end LaunchpadProofs
