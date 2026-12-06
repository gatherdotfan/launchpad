import Kit
import LeanAmm.Verify

/-!
# The AMM's checks, as Kit specifications

What each of `LeanAmm.Program`'s account checks, run inside a swap, tells a proof when it succeeds: it changed
nothing, and the fact it checked. Also the swap's arithmetic step: it keeps the call handler, and writes only
the 16 bytes of stack lean-svm's multiply-and-divide may use.
-/

namespace AmmProofs

open LeanSVM LeanSVM.CPI Kit LeanAmm

/-- The SPL Token-2022 program's id, as four words. -/
def token2022Key : UInt64 × UInt64 × UInt64 × UInt64 :=
  (TOKEN_2022_W0, TOKEN_2022_W1, TOKEN_2022_W2, TOKEN_2022_W3)

@[simp] theorem rawLoadU16_apply (p : Ptr) (s : SvmState) : rawLoadU16 p s = .ok (s.readU16 p) s := rfl

theorem load16_ok {β : Type} {p : Ptr} {f : UInt16 → SolanaM β} {s s' : SvmState} {b : β}
    (h : (rawLoadU16 p >>= f) s = .ok b s') : f (s.readU16 p) s = .ok b s' := h

theorem nextCursor_ok {acc r : AccountView} {s s' : SvmState} (h : AccountView.nextCursor acc s = .ok r s') :
    s' = s := by
  unfold AccountView.nextCursor at h
  obtain ⟨d, s1, h1, h2⟩ := bind_ok h
  simp only [rawLoadU8_apply, SvmStep.ok.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
  split at h2
  · obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
    simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
    exact (pure_ok h4).2
  · exact (pure_ok h2).2

theorem requireNonDup_ok {acc : AccountView} {e : UInt64} {s s' : SvmState} {u : Unit}
    (h : AccountView.requireNonDup acc e s = .ok u s') : s' = s ∧ s.mem acc = ABI.nonDupMarker := by
  unfold AccountView.requireNonDup at h
  simp only [bind_apply, rawLoadU8_apply, require_apply] at h
  split at h
  · rename_i hc; cases h; exact ⟨rfl, by simpa [SvmState.readU8] using hc⟩
  · cases h

theorem nextDistinct_ok {acc r : AccountView} {s s' : SvmState} (h : nextDistinct acc s = .ok r s') :
    s' = s ∧ s.mem r = ABI.nonDupMarker := by
  unfold nextDistinct at h
  obtain ⟨n, s1, h1, h2⟩ := bind_ok h
  have := nextCursor_ok h1; subst this
  obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨rfl, hn⟩ := requireNonDup_ok h3
  obtain ⟨rfl, rfl⟩ := pure_ok h4
  exact ⟨rfl, hn⟩

/-- lean-svm's check that an account is SPL Token or Token-2022. -/
theorem checkTokenOr2022Prog_ok {tp : AccountView} {s s' : SvmState} {u : Unit}
    (h : checkTokenOr2022Prog tp s = .ok u s') :
    (key s (tp + 8) = tokenProgramKey ∨ key s (tp + 8) = token2022Key) ∧ s' = s := by
  unfold checkTokenOr2022Prog loadU64 AccountView.keyPtr at h
  simp only [bind_apply, rawLoadU64_apply, require_apply] at h
  split at h
  · rename_i hc; cases h
    refine ⟨?_, rfl⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    unfold key tokenProgramKey token2022Key
    simp only [ABI.accKeyOffset, UInt64.add_zero] at hc ⊢
    rcases hc with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    · left; rw [h0, h1, h2, h3]
    · right; rw [h0, h1, h2, h3]
  · cases h

/-- The second token program slot of a swap: either the first one repeated, or a token program itself. -/
theorem tokenProgramAt_ok {acc a1 r : AccountView} {s s' : SvmState}
    (h : tokenProgramAt acc 9 a1 9 a1 s = .ok r s') :
    s' = s ∧ (r = a1 ∨ (r = acc ∧ (key s (acc + 8) = tokenProgramKey ∨ key s (acc + 8) = token2022Key))) := by
  unfold tokenProgramAt at h
  obtain ⟨d, s1, h1, h2⟩ := bind_ok h
  simp only [rawLoadU8_apply, SvmStep.ok.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
  split at h2
  · obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨hk, rfl⟩ := checkTokenOr2022Prog_ok h3
    simp only [pure_apply, SvmStep.ok.injEq] at h4; obtain ⟨rfl, rfl⟩ := h4
    exact ⟨rfl, Or.inr ⟨rfl, hk⟩⟩
  · split at h2
    · simp only [pure_apply, SvmStep.ok.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2; exact ⟨rfl, Or.inl rfl⟩
    · obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
      obtain ⟨-, rfl⟩ := require_ok h3
      simp only [pure_apply, SvmStep.ok.injEq] at h4; obtain ⟨rfl, rfl⟩ := h4; exact ⟨rfl, Or.inl rfl⟩

theorem checkPool_ok {pool : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : checkPool pool progId s = .ok u s') : s' = s ∧ key s (pool + 40) = key s progId := by
  unfold checkPool AccountView.ownerPtr AccountView.dataLen loadU64 at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  rw [show AccountView.isWritable pool s = .ok (s.readU8 (pool + 2) != 0) s from rfl] at h1
  simp only [SvmStep.ok.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨_, s2, h3, h4⟩ := bind_ok h2; obtain ⟨-, rfl⟩ := require_ok h3
  obtain ⟨_, s1, h1, h5⟩ := bind_ok h4
  rw [pubkeyEq_eq] at h1; simp only [SvmStep.ok.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨_, s2, h3, h6⟩ := bind_ok h5; obtain ⟨hk, rfl⟩ := require_ok h3
  obtain ⟨_, s1, h1, h7⟩ := bind_ok h6
  simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨_, s2, h3, h8⟩ := bind_ok h7; obtain ⟨-, rfl⟩ := require_ok h3
  obtain ⟨_, s1, h1, h9⟩ := bind_ok h8
  simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨-, rfl⟩ := require_ok h9
  exact ⟨rfl, by simpa [ABI.accOwnerOffset] using hk⟩

theorem requireRecorded_ok {pool acc : AccountView} {off : UInt64} {s s' : SvmState} {u : Unit}
    (h : requireRecorded pool acc off s = .ok u s') : s' = s ∧ key s (pool + 88 + off) = key s (acc + 8) := by
  unfold requireRecorded AccountView.dataPtr AccountView.keyPtr at h
  simp only [bind_apply, pubkeyEq_eq, require_apply] at h
  split at h
  · rename_i hk; cases h; exact ⟨rfl, by simpa using hk⟩
  · cases h

theorem mulDiv64_handler {a b d q : UInt64} {s s' : SvmState} (h : LeanSVM.Math.mulDiv64 a b d s = .ok q s') :
    s'.cpiHandler = s.cpiHandler := by
  rw [MD.slow_eq] at h
  unfold MD.mulDiv64 at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h; obtain ⟨-, rfl⟩ := require_ok h1
  split at h2
  · exact (pure_ok h2).2 ▸ rfl
  · split at h2
    · exact (pure_ok h2).2 ▸ rfl
    · obtain ⟨p, s3, h3, h4⟩ := bind_ok h2
      unfold stackAlloc rawStackAlloc at h3; simp only [SvmStep.ok.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
      obtain ⟨_, s5, h5, h6⟩ := bind_ok h4
      simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h6; obtain ⟨-, rfl⟩ := h6
      unfold MD.mulDiv128Slow at h5
      split at h5
      · simp only [rawStoreU64, SvmStep.ok.injEq] at h5; obtain ⟨-, rfl⟩ := h5; rfl
      · obtain ⟨_, s7, h7, h8⟩ := bind_ok h5; obtain ⟨-, rfl⟩ := require_ok h7
        simp only [rawStoreU64, SvmStep.ok.injEq] at h8; obtain ⟨-, rfl⟩ := h8; rfl

/-- What lean-svm's multiply-and-divide leaves of the state: the handler, a stack pointer at most 8 lower,
and memory but for the 8 bytes below the stack pointer. -/
theorem mulDiv64_frame {a b d q : UInt64} {s s' : SvmState} (hsp : 8 ≤ s.stackSp.toNat)
    (h : LeanSVM.Math.mulDiv64 a b d s = .ok q s') :
    s'.cpiHandler = s.cpiHandler ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 8 ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    ∀ x : UInt64, x.toNat + 8 < s.stackSp.toNat + 0 ∨ s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  have hh := mulDiv64_handler h
  obtain ⟨-, -, hst, hm⟩ := MD.mulDiv64_ok_spec a b d q s s' hsp (MD.slow_eq ▸ h)
  have h8 : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))
  refine ⟨hh, ?_, ?_, fun x hx => hm x ?_⟩
  · rcases hst with e | e <;> rw [e] <;> omega
  · rcases hst with e | e <;> rw [e] <;> omega
  · rcases hx with hx | hx
    · left; exact UInt64.lt_iff_toNat_lt.mpr (by omega)
    · right; exact UInt64.le_iff_toNat_le.mpr hx

/-- What the swap's arithmetic leaves of the state: the handler, a stack pointer at most 16 lower, and
memory but for the 16 bytes below the stack pointer. -/
theorem swapStep_frame {resIn resOut amountIn minOut : UInt64} {fee : UInt16} {r : UInt64 × UInt64 × UInt64}
    {s s' : SvmState} (hsp : 32 ≤ s.stackSp.toNat)
    (h : swapStep resIn resOut amountIn minOut fee s = .ok r s') :
    s'.cpiHandler = s.cpiHandler ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 16 ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    ∀ x : UInt64, x.toNat + 16 < s.stackSp.toNat ∨ s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold swapStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h; obtain ⟨-, rfl⟩ := require_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1; obtain ⟨-, rfl⟩ := require_ok h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨c1, l1, u1, m1⟩ := mulDiv64_frame (by omega) h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3; obtain ⟨-, -, rfl⟩ := Kit.checkedAdd64_ok h4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨c2, l2, u2, m2⟩ := mulDiv64_frame (by omega) h5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok k5; obtain ⟨-, rfl⟩ := require_ok h6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok k6; obtain ⟨-, -, rfl⟩ := Kit.checkedAdd64_ok h7
  obtain ⟨-, rfl⟩ := pure_ok k7
  refine ⟨c2.trans c1, by omega, by omega, fun x hx => (m2 x (by omega)).trans (m1 x (by omega))⟩

/-- `LeanAmm.Verify.swapStep_ok`, proven again with Kit's kernel-checked multiply-and-divide (lean-svm's
specification of it rests on `bv_decide`). -/
theorem swapStep_ok (resIn resOut amountIn minOut : UInt64) (fee : UInt16) (s s' : SvmState)
    (out newIn newOut : UInt64) (hsp : 32 ≤ s.stackSp.toNat)
    (h : swapStep resIn resOut amountIn minOut fee s = .ok (out, newIn, newOut) s') :
    out.toNat = Math.swapOut resIn.toNat resOut.toNat amountIn.toNat fee.toNat ∧
    newIn.toNat = resIn.toNat + amountIn.toNat ∧
    newOut.toNat = resOut.toNat - out.toNat ∧
    newIn.toNat * newOut.toNat ≥ resIn.toNat * resOut.toNat ∧
    0 < newOut.toNat ∧ minOut.toNat ≤ out.toNat := by
  unfold swapStep at h
  obtain ⟨_, s1, h1, k1⟩ := LeanAmm.Verify.bind_ok h
  obtain ⟨hres, rfl⟩ := LeanAmm.Verify.require_ok h1
  obtain ⟨_, s2, h2, k2⟩ := LeanAmm.Verify.bind_ok k1
  obtain ⟨hfee, rfl⟩ := LeanAmm.Verify.require_ok h2
  obtain ⟨inAfterFee, s3, h3, k3⟩ := LeanAmm.Verify.bind_ok k2
  obtain ⟨_, hq1, hsp3, -⟩ := Kit.mulDiv64_ok 32 hsp (by omega) h3
  obtain ⟨total, s4, h4, k4⟩ := LeanAmm.Verify.bind_ok k3
  obtain ⟨ht, rfl⟩ := LeanAmm.Verify.checkedAdd64_ok h4
  obtain ⟨o, s5, h5, k5⟩ := LeanAmm.Verify.bind_ok k4
  obtain ⟨_, hq2, -, -⟩ := Kit.mulDiv64_ok 24 hsp3 (by omega) h5
  obtain ⟨_, s6, h6, k6⟩ := LeanAmm.Verify.bind_ok k5
  obtain ⟨hcheck, rfl⟩ := LeanAmm.Verify.require_ok h6
  obtain ⟨ni, s7, h7, k7⟩ := LeanAmm.Verify.bind_ok k6
  obtain ⟨hni, rfl⟩ := LeanAmm.Verify.checkedAdd64_ok h7
  obtain ⟨hpure, rfl⟩ := LeanAmm.Verify.pure_ok k7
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
  have hltN := LeanAmm.Verify.lt_toNat hlt
  have hnewOut : (resOut - out).toNat = resOut.toNat - out.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hlt)
  refine ⟨hout, hni, hnewOut, ?_, by omega, LeanAmm.Verify.le_toNat hge⟩
  rw [hni, hnewOut, hout]
  exact Math.swap_keeps_k _ _ _ _


/-! ## Deposits and withdrawals: their arithmetic, kernel-checked, and what it leaves of the state -/

/-- `LeanAmm.Verify.depositStep_ok`, proven again with Kit's kernel-checked multiply-and-divide. -/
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
  obtain ⟨_, s1, h1, k1⟩ := LeanAmm.Verify.bind_ok h
  obtain ⟨hsup, rfl⟩ := LeanAmm.Verify.require_ok h1
  obtain ⟨sA, s2, h2, k2⟩ := LeanAmm.Verify.bind_ok k1
  obtain ⟨_, hqA, hsp2, -⟩ := Kit.mulDiv64_ok 32 hsp (by omega) h2
  obtain ⟨sB, s3, h3, k3⟩ := LeanAmm.Verify.bind_ok k2
  obtain ⟨_, hqB, hsp3, -⟩ := Kit.mulDiv64_ok 24 hsp2 (by omega) h3
  obtain ⟨_, s4, h4, k4⟩ := LeanAmm.Verify.bind_ok k3
  obtain ⟨hmin, rfl⟩ := LeanAmm.Verify.require_ok h4
  obtain ⟨pA, s5, h5, k5⟩ := LeanAmm.Verify.bind_ok k4
  obtain ⟨hsP, hpA, hsp5⟩ := Kit.mulDiv64Ceil_ok 16 hsp3 (by omega) h5
  obtain ⟨pB, s6, h6, k6⟩ := LeanAmm.Verify.bind_ok k5
  obtain ⟨_, hpB, _⟩ := Kit.mulDiv64Ceil_ok 8 hsp5 (by omega) h6
  obtain ⟨_, s7, h7, k7⟩ := LeanAmm.Verify.bind_ok k6
  obtain ⟨hmax, rfl⟩ := LeanAmm.Verify.require_ok h7
  obtain ⟨nA, s8, h8, k8⟩ := LeanAmm.Verify.bind_ok k7
  obtain ⟨hnA, rfl⟩ := LeanAmm.Verify.checkedAdd64_ok h8
  obtain ⟨nB, s9, h9, k9⟩ := LeanAmm.Verify.bind_ok k8
  obtain ⟨hnB, rfl⟩ := LeanAmm.Verify.checkedAdd64_ok h9
  obtain ⟨nS, s10, h10, k10⟩ := LeanAmm.Verify.bind_ok k9
  obtain ⟨hnS, rfl⟩ := LeanAmm.Verify.checkedAdd64_ok h10
  obtain ⟨hpure, rfl⟩ := LeanAmm.Verify.pure_ok k10
  simp only [Prod.mk.injEq] at hpure
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hpure
  subst pA; subst pB; subst nA; subst nB; subst nS
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmin hmax
  -- the shares: the smaller of the two proportions
  have hshares : shares.toNat = Math.sharesFor maxA.toNat maxB.toNat resA.toNat resB.toNat supply.toNat := by
    unfold Math.sharesFor
    rw [← e1, ← hqA, ← hqB]
    by_cases hle : sA ≤ sB
    · simp only [hle, ite_true]; exact (Nat.min_eq_left (LeanAmm.Verify.le_toNat hle)).symm
    · simp only [hle, ite_false]
      have : sB.toNat < sA.toNat := by
        have := mt UInt64.le_iff_toNat_le.mpr hle
        omega
      exact (Nat.min_eq_right (Nat.le_of_lt this)).symm
  subst shares
  refine ⟨hshares, hpA, hpB, LeanAmm.Verify.le_toNat hmax.1, LeanAmm.Verify.le_toNat hmax.2, LeanAmm.Verify.le_toNat hmin.2, hnA, hnB, hnS, ?_, ?_⟩
  · rw [hnA, hnS, hpA]; exact Math.deposit_keeps_share_value _ _ _ hsP
  · rw [hnB, hnS, hpB]; exact Math.deposit_keeps_share_value _ _ _ hsP

/-- `LeanAmm.Verify.withdrawStep_ok`, proven again with Kit's kernel-checked multiply-and-divide. -/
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
  obtain ⟨_, s1, h1, k1⟩ := LeanAmm.Verify.bind_ok h
  obtain ⟨hreq, rfl⟩ := LeanAmm.Verify.require_ok h1
  obtain ⟨oA, s2, h2, k2⟩ := LeanAmm.Verify.bind_ok k1
  obtain ⟨hsP, hoA, hsp2, -⟩ := Kit.mulDiv64_ok 32 hsp (by omega) h2
  obtain ⟨oB, s3, h3, k3⟩ := LeanAmm.Verify.bind_ok k2
  obtain ⟨_, hoB, -, -⟩ := Kit.mulDiv64_ok 24 hsp2 (by omega) h3
  obtain ⟨_, s4, h4, k4⟩ := LeanAmm.Verify.bind_ok k3
  obtain ⟨hmins, rfl⟩ := LeanAmm.Verify.require_ok h4
  obtain ⟨hpure, rfl⟩ := LeanAmm.Verify.pure_ok k4
  simp only [Prod.mk.injEq] at hpure
  obtain ⟨e1, e2, e3, e4, e5⟩ := hpure
  subst oA; subst oB; subst newA; subst newB; subst newSupply
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hreq hmins
  obtain ⟨⟨hsh, hlock⟩, hle⟩ := hreq
  have hlockN : (locked : UInt64).toNat = 1000 := rfl
  have hlockLt := LeanAmm.Verify.lt_toNat hlock
  rw [hlockN] at hlockLt
  have hcap : (supply - locked).toNat = supply.toNat - 1000 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hlock), hlockN]
  have hleN : shares.toNat ≤ supply.toNat - 1000 := by have := LeanAmm.Verify.le_toNat hle; omega
  have hshN := LeanAmm.Verify.lt_toNat hsh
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
  refine ⟨hpA, hpB, LeanAmm.Verify.le_toNat hmins.1, LeanAmm.Verify.le_toNat hmins.2, by rw [hpA]; exact hAr, by rw [hpB]; exact hBr,
    hnA, hnB, hnS, by unfold Math.locked; omega, ?_, ?_, ?_, ?_⟩
  · intro hr; rw [hnA]; have := keeps outA.toNat resA.toNat (by rw [hpA]; exact hA) hr; omega
  · intro hr; rw [hnB]; have := keeps outB.toNat resB.toNat (by rw [hpB]; exact hB) hr; omega
  · rw [hnA, hnS, hpA]; exact Math.withdrawal_keeps_share_value _ _ _ (by omega)
  · rw [hnB, hnS, hpB]; exact Math.withdrawal_keeps_share_value _ _ _ (by omega)


theorem mulDiv64Ceil_handler {a b d q : UInt64} {s s' : SvmState}
    (h : LeanSVM.Math.mulDiv64Ceil a b d s = .ok q s') : s'.cpiHandler = s.cpiHandler := by
  rw [MD.ceil_eq] at h
  unfold MD.mulDiv64Ceil at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h; obtain ⟨-, rfl⟩ := require_ok h1
  split at h2
  · exact (pure_ok h2).2 ▸ rfl
  · obtain ⟨q0, s3, h3, h4⟩ := bind_ok h2
    have hh := mulDiv64_handler (MD.slow_eq ▸ h3)
    have fin : ∀ {m : SolanaM UInt64}, (m = pure q0 ∨ m = checkedAdd64 q0 1) → m s3 = .ok q s' → s' = s3 := by
      intro m hm hm'
      rcases hm with rfl | rfl
      · exact (pure_ok hm').2
      · exact (Kit.checkedAdd64_ok hm').2.2
    split at h4
    · split at h4
      · rw [fin (Or.inl rfl) h4]; exact hh
      · rw [fin (Or.inr rfl) h4]; exact hh
    · split at h4
      · rw [fin (Or.inl rfl) h4]; exact hh
      · rw [fin (Or.inr rfl) h4]; exact hh

theorem mulDiv64Ceil_frame {a b d q : UInt64} {s s' : SvmState} (hsp : 8 ≤ s.stackSp.toNat)
    (h : LeanSVM.Math.mulDiv64Ceil a b d s = .ok q s') :
    s'.cpiHandler = s.cpiHandler ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 8 ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    ∀ x : UInt64, x.toNat + 8 < s.stackSp.toNat + 0 ∨ s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  have hh := mulDiv64Ceil_handler h
  obtain ⟨-, -, hst, hm⟩ := MD.mulDiv64Ceil_ok_spec a b d q s s' hsp (MD.ceil_eq ▸ h)
  have h8 : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))
  refine ⟨hh, ?_, ?_, fun x hx => hm x ?_⟩
  · rcases hst with e | e <;> rw [e] <;> omega
  · rcases hst with e | e <;> rw [e] <;> omega
  · rcases hx with hx | hx
    · left; exact UInt64.lt_iff_toNat_lt.mpr (by omega)
    · right; exact UInt64.le_iff_toNat_le.mpr hx

theorem depositStep_frame {maxA maxB resA resB supply minShares : UInt64}
    {r : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64} {s s' : SvmState} (hsp : 32 ≤ s.stackSp.toNat)
    (h : depositStep maxA maxB resA resB supply minShares s = .ok r s') :
    s'.cpiHandler = s.cpiHandler ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 32 ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    ∀ x : UInt64, x.toNat + 32 < s.stackSp.toNat ∨ s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold depositStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h; obtain ⟨-, rfl⟩ := require_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨c1, l1, u1, m1⟩ := mulDiv64_frame (by omega) h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨c2, l2, u2, m2⟩ := mulDiv64_frame (by omega) h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3; obtain ⟨-, rfl⟩ := require_ok h4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨c3, l3, u3, m3⟩ := mulDiv64Ceil_frame (by omega) h5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨c4, l4, u4, m4⟩ := mulDiv64Ceil_frame (by omega) h6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok k6; obtain ⟨-, rfl⟩ := require_ok h7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok k7; obtain ⟨-, -, rfl⟩ := Kit.checkedAdd64_ok h8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok k8; obtain ⟨-, -, rfl⟩ := Kit.checkedAdd64_ok h9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok k9; obtain ⟨-, -, rfl⟩ := Kit.checkedAdd64_ok h10
  obtain ⟨-, rfl⟩ := pure_ok k10
  refine ⟨c4.trans (c3.trans (c2.trans c1)), by omega, by omega, fun x hx => ?_⟩
  rw [m4 x (by omega), m3 x (by omega), m2 x (by omega), m1 x (by omega)]

theorem withdrawStep_frame {shares resA resB supply minA minB : UInt64}
    {r : UInt64 × UInt64 × UInt64 × UInt64 × UInt64} {s s' : SvmState} (hsp : 32 ≤ s.stackSp.toNat)
    (h : withdrawStep shares resA resB supply minA minB s = .ok r s') :
    s'.cpiHandler = s.cpiHandler ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 16 ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    ∀ x : UInt64, x.toNat + 16 < s.stackSp.toNat ∨ s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold withdrawStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h; obtain ⟨-, rfl⟩ := require_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨c1, l1, u1, m1⟩ := mulDiv64_frame (by omega) h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨c2, l2, u2, m2⟩ := mulDiv64_frame (by omega) h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3; obtain ⟨-, rfl⟩ := require_ok h4
  obtain ⟨-, rfl⟩ := pure_ok k4
  refine ⟨c2.trans c1, by omega, by omega, fun x hx => ?_⟩
  rw [m2 x (by omega), m1 x (by omega)]

/-- A token program slot that may repeat the one at index `i1` (`a1`) or `i2` (`a2`). -/
theorem tokenProgramAt_ok' {acc a1 a2 r : AccountView} {i1 i2 : UInt8} {s s' : SvmState}
    (h : tokenProgramAt acc i1 a1 i2 a2 s = .ok r s') :
    s' = s ∧ (r = a1 ∨ r = a2 ∨ (r = acc ∧ (key s (acc + 8) = tokenProgramKey ∨ key s (acc + 8) = token2022Key))) := by
  unfold tokenProgramAt at h
  obtain ⟨d, s1, h1, h2⟩ := bind_ok h
  simp only [rawLoadU8_apply, SvmStep.ok.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
  split at h2
  · obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨hk, rfl⟩ := checkTokenOr2022Prog_ok h3
    simp only [pure_apply, SvmStep.ok.injEq] at h4; obtain ⟨rfl, rfl⟩ := h4
    exact ⟨rfl, Or.inr (Or.inr ⟨rfl, hk⟩)⟩
  · split at h2
    · simp only [pure_apply, SvmStep.ok.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2; exact ⟨rfl, Or.inl rfl⟩
    · obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
      obtain ⟨-, rfl⟩ := require_ok h3
      simp only [pure_apply, SvmStep.ok.injEq] at h4; obtain ⟨rfl, rfl⟩ := h4; exact ⟨rfl, Or.inr (Or.inl rfl)⟩

end AmmProofs
