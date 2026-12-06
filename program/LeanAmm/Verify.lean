import LeanAmm.Math
import LeanAmm.Program

/-!
# The program's arithmetic, verified

`LeanAmm.Program` works out every amount it moves and every count it writes with three functions:
`swapStep`, `depositStep` and `withdrawStep`. These theorems are about those functions themselves, as
lean-svm runs them (its `SolanaM` over its machine state `SvmState`), not about a model of them: they
take the definitions the program is compiled from and step through them, with lean-svm's own proven
specifications of the 128-bit multiply-and-divide (`mulDiv64_ok_spec`, `mulDiv64Ceil_ok_spec`).

For each: whenever it succeeds, its results are the formulas of `LeanAmm.Math` on the inputs read as
unbounded numbers (no step overflowed or rounded otherwise), and so the pool's invariants hold of what
the instruction then writes:

* a swap leaves the product of the reserves no lower, the reserve paid from not empty, and pays at
  least the minimum asked;
* a deposit pays at most the maxima given, and leaves what each share is worth in either token no lower;
* a withdrawal pays no more than the reserves hold, leaves neither reserve empty nor fewer than the
  1,000 locked shares, and leaves what each remaining share is worth no lower.

The only assumption is that the program has 32 bytes of stack below its stack pointer, as it always does
(lean-svm's multiply-and-divide may use 8 bytes of it per call).
-/

namespace LeanAmm.Verify

open LeanSVM LeanSVM.Math

/-! ## Stepping through `SolanaM` -/

theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s' : SvmState} {b : β}
    (h : (m >>= f) s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  simp only [Bind.bind, SolanaM.bind] at h
  cases hm : m s with
  | ok a s1 => rw [hm] at h; exact ⟨a, s1, rfl, h⟩
  | err c s1 => rw [hm] at h; cases h

theorem require_ok {c : Bool} {e : UInt64} {s s' : SvmState} {u : Unit}
    (h : SolanaM.require c e s = .ok u s') : c = true ∧ s' = s := by
  unfold SolanaM.require at h
  by_cases hc : c = true
  · simp only [hc, if_true, SolanaM.pure] at h
    cases h; exact ⟨hc, rfl⟩
  · simp only [hc] at h
    cases h

theorem pure_ok {α : Type} {a b : α} {s s' : SvmState} (h : (pure a : SolanaM α) s = .ok b s') : a = b ∧ s' = s := by
  simp only [Pure.pure, SolanaM.pure] at h
  cases h; exact ⟨rfl, rfl⟩

theorem toNat_lt (x : UInt64) : x.toNat < 18446744073709551616 := x.toNat_lt

/-- A checked sum that succeeds did not overflow. -/
theorem checkedAdd64_ok {a b r : UInt64} {s s' : SvmState} (h : checkedAdd64 a b s = .ok r s') :
    r.toNat = a.toNat + b.toNat ∧ s' = s := by
  unfold checkedAdd64 at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  obtain ⟨hc, rfl⟩ := require_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok h2
  refine ⟨?_, rfl⟩
  have hge : (a + b).toNat ≥ a.toNat := by
    simp only [ge_iff_le, decide_eq_true_eq] at hc
    exact UInt64.le_iff_toNat_le.mp hc
  have hsum : (a + b).toNat = (a.toNat + b.toNat) % 18446744073709551616 := UInt64.toNat_add a b
  have := toNat_lt a
  have := toNat_lt b
  omega

/-- A multiply-and-divide that succeeds is exact, and leaves at least `n - 8` bytes of stack of `n`. -/
theorem mulDiv64_ok {a b d q : UInt64} {s s' : SvmState} (n : Nat) (hsp : n ≤ s.stackSp.toNat) (h8 : 8 ≤ n)
    (h : mulDiv64 a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = a.toNat * b.toNat / d.toNat ∧ n - 8 ≤ s'.stackSp.toNat := by
  obtain ⟨hd, hq, hst, _⟩ := mulDiv64_ok_spec a b d q s s' (by omega) h
  refine ⟨hd, hq, ?_⟩
  rcases hst with h1 | h1
  · rw [h1]; omega
  · rw [h1, UInt64.toNat_sub_of_le]
    · simp; omega
    · exact UInt64.le_iff_toNat_le.mpr (by simp; omega)

theorem mulDiv64Ceil_ok {a b d q : UInt64} {s s' : SvmState} (n : Nat) (hsp : n ≤ s.stackSp.toNat) (h8 : 8 ≤ n)
    (h : mulDiv64Ceil a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ n - 8 ≤ s'.stackSp.toNat := by
  obtain ⟨hd, hq, hst, _⟩ := mulDiv64Ceil_ok_spec a b d q s s' (by omega) h
  refine ⟨hd, hq, ?_⟩
  rcases hst with h1 | h1
  · rw [h1]; omega
  · rw [h1, UInt64.toNat_sub_of_le]
    · simp; omega
    · exact UInt64.le_iff_toNat_le.mpr (by simp; omega)

theorem le_toNat {a b : UInt64} (h : a ≤ b) : a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le.mp h
theorem lt_toNat {a b : UInt64} (h : a < b) : a.toNat < b.toNat := UInt64.lt_iff_toNat_lt.mp h

/-! ## Swaps -/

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
  obtain ⟨_, hq1, hsp3⟩ := mulDiv64_ok 32 hsp (by omega) h3
  obtain ⟨total, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨ht, rfl⟩ := checkedAdd64_ok h4
  obtain ⟨o, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨_, hq2, _⟩ := mulDiv64_ok 24 hsp3 (by omega) h5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨hcheck, rfl⟩ := require_ok h6
  obtain ⟨ni, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨hni, rfl⟩ := checkedAdd64_ok h7
  obtain ⟨hpure, rfl⟩ := pure_ok k7
  simp only [Prod.mk.injEq] at hpure
  obtain ⟨h_o, h_ni, h_no⟩ := hpure
  subst o; subst ni; subst newOut
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hres hcheck
  obtain ⟨⟨hpos, hge⟩, hlt⟩ := hcheck
  have hfeeN : fee.toNat ≤ 1000 := by
    simp only [decide_eq_true_eq] at hfee
    exact UInt16.le_iff_toNat_le.mp hfee
  -- the fee factor did not wrap: 10000 - fee, as a number
  have hfactor : (10000 - fee.toUInt64).toNat = 10000 - fee.toNat := by
    rw [UInt64.toNat_sub_of_le]
    · simp
    · exact UInt64.le_iff_toNat_le.mpr (by simp; omega)
  have hout : out.toNat = Math.swapOut resIn.toNat resOut.toNat amountIn.toNat fee.toNat := by
    unfold Math.swapOut Math.feeDenom
    rw [hq2, ht, hq1, hfactor]
    simp
  have hltN := lt_toNat hlt
  have hnewOut : (resOut - out).toNat = resOut.toNat - out.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hlt)
  refine ⟨hout, hni, hnewOut, ?_, by omega, le_toNat hge⟩
  rw [hni, hnewOut, hout]
  exact Math.swap_keeps_k _ _ _ _

/-! ## Deposits -/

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
    newB.toNat * supply.toNat ≥ resB.toNat * newSupply.toNat := by
  unfold depositStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hsup, rfl⟩ := require_ok h1
  obtain ⟨sA, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, hqA, hsp2⟩ := mulDiv64_ok 32 hsp (by omega) h2
  obtain ⟨sB, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨_, hqB, hsp3⟩ := mulDiv64_ok 24 hsp2 (by omega) h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hmin, rfl⟩ := require_ok h4
  obtain ⟨pA, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨hsP, hpA, hsp5⟩ := mulDiv64Ceil_ok 16 hsp3 (by omega) h5
  obtain ⟨pB, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨_, hpB, _⟩ := mulDiv64Ceil_ok 8 hsp5 (by omega) h6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨hmax, rfl⟩ := require_ok h7
  obtain ⟨nA, s8, h8, k8⟩ := bind_ok k7
  obtain ⟨hnA, rfl⟩ := checkedAdd64_ok h8
  obtain ⟨nB, s9, h9, k9⟩ := bind_ok k8
  obtain ⟨hnB, rfl⟩ := checkedAdd64_ok h9
  obtain ⟨nS, s10, h10, k10⟩ := bind_ok k9
  obtain ⟨hnS, rfl⟩ := checkedAdd64_ok h10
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
    · simp only [hle, if_true]; exact (Nat.min_eq_left (le_toNat hle)).symm
    · simp only [hle, if_false]
      have : sB.toNat < sA.toNat := by
        have := mt UInt64.le_iff_toNat_le.mpr hle
        omega
      exact (Nat.min_eq_right (Nat.le_of_lt this)).symm
  subst shares
  refine ⟨hshares, hpA, hpB, le_toNat hmax.1, le_toNat hmax.2, le_toNat hmin.2, hnA, hnB, hnS, ?_, ?_⟩
  · rw [hnA, hnS, hpA]; exact Math.deposit_keeps_share_value _ _ _ hsP
  · rw [hnB, hnS, hpB]; exact Math.deposit_keeps_share_value _ _ _ hsP

/-! ## Withdrawals -/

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
    newB.toNat * supply.toNat ≥ resB.toNat * newSupply.toNat := by
  unfold withdrawStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hreq, rfl⟩ := require_ok h1
  obtain ⟨oA, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hsP, hoA, hsp2⟩ := mulDiv64_ok 32 hsp (by omega) h2
  obtain ⟨oB, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨_, hoB, _⟩ := mulDiv64_ok 24 hsp2 (by omega) h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hmins, rfl⟩ := require_ok h4
  obtain ⟨hpure, rfl⟩ := pure_ok k4
  simp only [Prod.mk.injEq] at hpure
  obtain ⟨e1, e2, e3, e4, e5⟩ := hpure
  subst oA; subst oB; subst newA; subst newB; subst newSupply
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hreq hmins
  obtain ⟨⟨hsh, hlock⟩, hle⟩ := hreq
  have hlockN : (locked : UInt64).toNat = 1000 := rfl
  have hlockLt := lt_toNat hlock
  rw [hlockN] at hlockLt
  have hcap : (supply - locked).toNat = supply.toNat - 1000 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hlock), hlockN]
  have hleN : shares.toNat ≤ supply.toNat - 1000 := by have := le_toNat hle; omega
  have hshN := lt_toNat hsh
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
  refine ⟨hpA, hpB, le_toNat hmins.1, le_toNat hmins.2, by rw [hpA]; exact hAr, by rw [hpB]; exact hBr,
    hnA, hnB, hnS, by unfold Math.locked; omega, ?_, ?_, ?_, ?_⟩
  · intro hr; rw [hnA]; have := keeps outA.toNat resA.toNat (by rw [hpA]; exact hA) hr; omega
  · intro hr; rw [hnB]; have := keeps outB.toNat resB.toNat (by rw [hpB]; exact hB) hr; omega
  · rw [hnA, hnS, hpA]; exact Math.withdrawal_keeps_share_value _ _ _ (by omega)
  · rw [hnB, hnS, hpB]; exact Math.withdrawal_keeps_share_value _ _ _ (by omega)

end LeanAmm.Verify
