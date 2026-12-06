import AmmSpec.Amm.DepositP5n

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- A deposit's normal branch: `depositStep`, then `drest5`'s text. -/
def drest4n (a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB : UInt64) (maxA maxB minShares resA resB supply : UInt64)
    (bump decA decB : UInt8) : SolanaM Unit := do
  let d := AccountView.dataPtr c1
  let (shares, payA, payB, newA, newB, newSupply) ← depositStep maxA maxB resA resB supply minShares
  tokenTransferChecked pA c7 c3 c5 a0 payA decA
  tokenTransferChecked pB c8 c4 c6 a0 payB decB
  tokenMintToSigned c11 c9 c10 c2 shares tagAuth (AccountView.keyPtr c1) bump
  storeU64 d offResA newA
  storeU64 d offResB newB
  storeU64 d offShares newSupply

end

theorem ceil_rd {m env : SvmState} {L U : Nat}
    (hfr : ∀ x : UInt64, x.toNat < L ∨ U ≤ x.toNat → m.mem x = env.mem x)
    (A : UInt64) (hA : A.toNat + 8 ≤ L) : m.readU64 A = env.readU64 A :=
  Kit.readU64_congr fun k hk => hfr _ (Or.inl (by
    have := UInt64.lt_iff_toNat_lt.mp hk; simp at this; rw [UInt64.toNat_add]; omega))

theorem ceil_agree {m env : SvmState} {L U : Nat}
    (hfr : ∀ x : UInt64, x.toNat < L ∨ U ≤ x.toNat → m.mem x = env.mem x)
    (hR : U ≤ inputStart.toNat) : AgreeFrom inputStart m env := fun x hx => hfr x (Or.inr (by omega))

set_option maxHeartbeats 8000000 in
/-- A deposit's normal branch from 2159 (the pool's words read, its supply not 0) to its end, against `drest4n`. -/
theorem dphase4n {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB maxA maxB minShares resA resB supply : UInt64}
    {bump decA decB : UInt8}
    (hH : CpiSeesContents s.cpiHandler) (hK : CpiKeepsLens s.cpiHandler) (htA : tokenProg s pA = true) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : s.stackSp = 0x200001000) (hag : AgreeFrom inputStart E s)
    (hc0 : InInput a0) (hc1 : InInput c1) (hc2 : InInput c2) (hc3 : InInput c3) (hc4 : InInput c4)
    (hc5 : InInput c5) (hc6 : InInput c6) (hc7 : InInput c7) (hc8 : InInput c8) (hc9 : InInput c9)
    (hc10 : InInput c10) (hc11 : InInput c11) (hpA : InInput pA) (hpB : InInput pB)
    (hl0 : (s.readU64 (a0 + 80)).toNat ≤ 10485760) (hl2 : (s.readU64 (c2 + 80)).toNat ≤ 10485760)
    (hl3 : (s.readU64 (c3 + 80)).toNat ≤ 10485760) (hl4 : (s.readU64 (c4 + 80)).toNat ≤ 10485760)
    (hl5 : (s.readU64 (c5 + 80)).toNat ≤ 10485760) (hl6 : (s.readU64 (c6 + 80)).toNat ≤ 10485760)
    (hl7 : (s.readU64 (c7 + 80)).toNat ≤ 10485760) (hl8 : (s.readU64 (c8 + 80)).toNat ≤ 10485760)
    (hl9 : (s.readU64 (c9 + 80)).toNat ≤ 10485760) (hl10 : (s.readU64 (c10 + 80)).toNat ≤ 10485760)
    (hg0 : Gap s a0 c1) (hg1 : Gap s c1 c2) (hg2 : Gap s c2 c3) (hg3 : Gap s c3 c4) (hg4 : Gap s c4 c5)
    (hg5 : Gap s c5 c6) (hg6 : Gap s c6 c7) (hg7 : Gap s c7 c8) (hg8 : Gap s c8 c9) (hg9 : Gap s c9 c10)
    (hsu : supply ≠ 0)
    (r6 : rg 6 = supply) (r7 : rg 7 = maxB) (r8 : rg 8 = maxA) (r9 : rg 9 = c1) (r10 : rg 10 = 0x200002000)
    (s0 : E.readU64 8589942488 = a0) (s2 : E.readU64 8589942592 = c2) (s3 : E.readU64 8589942512 = c3)
    (s4 : E.readU64 8589942536 = c4) (s5 : E.readU64 8589942584 = c5) (s6 : E.readU64 8589942576 = c6)
    (s7 : E.readU64 8589942568 = c7) (s8 : E.readU64 8589942560 = c8) (s9 : E.readU64 8589942552 = c9)
    (s10 : E.readU64 8589942544 = c10) (s11 : E.readU64 8589942504 = c11) (s12 : E.readU64 8589942520 = pA)
    (s13 : E.readU64 8589942528 = pB) (sm : E.readU64 8589942608 = minShares) (sa : E.readU64 8589942600 = resA)
    (sb : E.readU64 8589942496 = resB) (s20 : E.readU64 8589942480 = bump.toUInt64)
    (s21 : E.readU64 8589942472 = decA.toUInt64) (s22 : E.readU64 8589942464 = decB.toUInt64)
    (h : Halts is ⟨rg, 2159, [f], E⟩ o) :
    Fin f o (drest4n a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB maxA maxB minShares resA resB supply bump decA decB s) := by
  unfold drest4n
  have hin := inputStart.toNat_lt
  have hinN : inputStart.toNat = 17179869184 := rfl
  have hspN : s.stackSp.toNat = 8589938688 := by rw [hsp]; rfl
  have hsu' : 0 < supply := by
    rw [UInt64.lt_iff_toNat_lt]; have : supply.toNat ≠ 0 := fun e => hsu (UInt64.toNat_inj.mp (by simpa using e))
    simp; omega
  sstep [LeanAmm.depositStep, hsu']
  iterate 6 bstep [hsu', r6, r7, r8, r9, r10, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, sa, sb, s20, s21, s22]
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) mulDiv64_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, r6, r7, r8, r9, r10, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, sa, sb, s20, s21, s22] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  rcases mulDiv64_src maxA supply resA s (by rw [hsp]; decide) (by rw [hsp]; decide) with
    ⟨q1, t1, hm1, hdp1, hq1, hag1, hcpi1, hsp1, hsp1'⟩ | ⟨t1, hm1, hbad1, hag1, hcpi1⟩
  case inr =>
    rcases hQ1 with ⟨-, hdpos, q, hq, m, -, -⟩ | ⟨hv, -, he⟩
    · exfalso; have := q.toNat_lt; rcases hbad1 with h0 | h0
      · subst h0; simp at hdpos
      · omega
    rw [hv] at x1_0; rw [he] at h
    iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10]
    sstep [hm1]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x1_0]) (by simp only [after, fail_apply, andThen_err]; exact (by agree_tac hag : AgreeFrom inputStart _ s).trans hag1.symm)
  rcases hQ1 with ⟨hv, -, q, hq, m1, hB1, he⟩ | ⟨-, hbad, -⟩
  case inr =>
    exfalso; have := q1.toNat_lt; rcases hbad with h0 | h0
    · subst h0; simp at hdp1
    · omega
  obtain rfl : q1 = q := UInt64.toNat_inj.mp (hq1.trans hq.symm)
  rw [hv] at x1_0; rw [he] at h
  have hagm1 : AgreeFrom inputStart m1 t1 := ((below_agree hB1 (by decide)).trans (by agree_tac hag)).trans hag1.symm
  sstep [hm1]
  iterate 9 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, below_rd hB1, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, sa, sb, s20, s21, s22]
  obtain ⟨v2, e2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
    call_step (by simp) mulDiv64_does (by simp) trivial h
  simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, r6, r7, r8, r9, r10] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
  have hs1a : 8 ≤ t1.stackSp.toNat := by rw [hsp] at hsp1; simp at hsp1; omega
  have hs1b : t1.stackSp.toNat ≤ inputStart.toNat := by rw [hsp] at hsp1'; simp [inputStart] at hsp1' ⊢; omega
  rcases mulDiv64_src maxB supply resB t1 hs1a hs1b with
    ⟨q2, t2, hm2, hdp2, hq2, hag2, hcpi2, hsp2, hsp2'⟩ | ⟨t2, hm2, hbad2, hag2, hcpi2⟩
  case inr =>
    rcases hQ2 with ⟨-, hdpos, q, hq, m, -, -⟩ | ⟨hv, -, he⟩
    · exfalso; have := q.toNat_lt; rcases hbad2 with h0 | h0
      · subst h0; simp at hdpos
      · omega
    rw [hv] at x2_0; rw [he] at h
    iterate 1 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, Err.arithmeticOverflow]
    sstep [hm2]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x2_0]) (by simp only [after, fail_apply, andThen_err]; exact (by agree_tac hagm1 : AgreeFrom inputStart _ t1).trans hag2.symm)
  rcases hQ2 with ⟨hv, -, q, hq, m2, hB2, he⟩ | ⟨-, hbad, -⟩
  case inr =>
    exfalso; have := q2.toNat_lt; rcases hbad with h0 | h0
    · subst h0; simp at hdp2
    · omega
  obtain rfl : q2 = q := UInt64.toNat_inj.mp (hq2.trans hq.symm)
  rw [hv] at x2_0; rw [he] at h
  have hagm2 : AgreeFrom inputStart m2 t2 := ((below_agree hB2 (by decide)).trans (by agree_tac hagm1)).trans hag2.symm
  sstep [hm2]
  iterate 4 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, below_rd hB2, below_rd hB1, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, sa, sb, s20, s21, s22]
  gen_env_as h M hM
  have hagM : AgreeFrom inputStart M t2 := by rw [← hM]; agree_tac hagm2
  have hcM : M.cpiHandler = s.cpiHandler := by
    rw [← hM]; simp only [writeU64_cpiHandler]; rw [below_cpi hB2]; simp only [writeU64_cpiHandler]
    rw [below_cpi hB1]; exact hcpi
  have m0 : M.readU64 8589942488 = a0 := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0]
  have m2 : M.readU64 8589942592 = c2 := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s2]
  have m3 : M.readU64 8589942512 = c3 := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s3]
  have m4 : M.readU64 8589942536 = c4 := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s4]
  have m5 : M.readU64 8589942584 = c5 := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s5]
  have m6 : M.readU64 8589942576 = c6 := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s6]
  have m7 : M.readU64 8589942568 = c7 := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s7]
  have m8 : M.readU64 8589942560 = c8 := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s8]
  have m9 : M.readU64 8589942552 = c9 := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s9]
  have m10 : M.readU64 8589942544 = c10 := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s10]
  have m11 : M.readU64 8589942504 = c11 := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s11]
  have m12 : M.readU64 8589942520 = pA := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s12]
  have m13 : M.readU64 8589942528 = pB := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s13]
  have mm : M.readU64 8589942608 = minShares := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, sm]
  have ma : M.readU64 8589942600 = resA := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, sa]
  have mb : M.readU64 8589942496 = resB := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, sb]
  have m20 : M.readU64 8589942480 = bump.toUInt64 := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s20]
  have m21 : M.readU64 8589942472 = decA.toUInt64 := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s21]
  have m22 : M.readU64 8589942464 = decB.toUInt64 := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s22]
  have mq1 : M.readU64 8589942456 = q1 := by
    rw [← hM]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1]
  -- the two ways to the shares meet at 2185, the shares in their slot
  obtain ⟨E5, rg5, h, hag5, hc5', y6, y7, y8, y9, y10, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22⟩ : ∃ (E5 : SvmState) (rg5 : Nat → UInt64),
      Halts is ⟨rg5, 2185, [f], E5⟩ o ∧ AgreeFrom inputStart E5 t2 ∧ E5.cpiHandler = s.cpiHandler ∧
      rg5 6 = supply ∧ rg5 7 = maxB ∧ rg5 8 = maxA ∧ rg5 9 = c1 ∧ rg5 10 = 0x200002000 ∧
      E5.readU64 8589942456 = (if q1 ≤ q2 then q1 else q2) ∧ E5.readU64 8589942488 = a0 ∧ E5.readU64 8589942592 = c2 ∧ E5.readU64 8589942512 = c3 ∧ E5.readU64 8589942536 = c4 ∧ E5.readU64 8589942584 = c5 ∧ E5.readU64 8589942576 = c6 ∧ E5.readU64 8589942568 = c7 ∧ E5.readU64 8589942560 = c8 ∧ E5.readU64 8589942552 = c9 ∧ E5.readU64 8589942544 = c10 ∧ E5.readU64 8589942504 = c11 ∧ E5.readU64 8589942520 = pA ∧ E5.readU64 8589942528 = pB ∧ E5.readU64 8589942608 = minShares ∧ E5.readU64 8589942600 = resA ∧ E5.readU64 8589942496 = resB ∧ E5.readU64 8589942480 = bump.toUInt64 ∧ E5.readU64 8589942472 = decA.toUInt64 ∧ E5.readU64 8589942464 = decB.toUInt64 := by
    by_cases hmin : q1 ≤ q2
    · simp only [hmin, ite_true] at h ⊢
      exact ⟨_, _, h, hagM, hcM, by simp [set_apply, x2_6, x1_6, r6], by simp [set_apply, x2_7, x1_7, r7],
        by simp [set_apply, x2_8, x1_8, r8], by simp [set_apply, x2_9, x1_9, r9], by simp [set_apply, x2_10, x1_10, r10],
        mq1, m0, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, mm, ma, mb, m20, m21, m22⟩
    · simp only [hmin, ite_false] at h ⊢
      iterate 2 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, Kit.readU64_writeU64_same]
      exact ⟨_, _, h, (by agree_tac hagM), hcM, by simp [set_apply, x2_6, x1_6, r6], by simp [set_apply, x2_7, x1_7, r7],
        by simp [set_apply, x2_8, x1_8, r8], by simp [set_apply, x2_9, x1_9, r9], by simp [set_apply, x2_10, x1_10, r10],
        by simp [set_apply, x2_0, Kit.readU64_writeU64_same], by simp (disch := decide) only [rdlit64, m0], by simp (disch := decide) only [rdlit64, m2], by simp (disch := decide) only [rdlit64, m3], by simp (disch := decide) only [rdlit64, m4], by simp (disch := decide) only [rdlit64, m5], by simp (disch := decide) only [rdlit64, m6], by simp (disch := decide) only [rdlit64, m7], by simp (disch := decide) only [rdlit64, m8], by simp (disch := decide) only [rdlit64, m9], by simp (disch := decide) only [rdlit64, m10], by simp (disch := decide) only [rdlit64, m11], by simp (disch := decide) only [rdlit64, m12], by simp (disch := decide) only [rdlit64, m13], by simp (disch := decide) only [rdlit64, mm], by simp (disch := decide) only [rdlit64, ma], by simp (disch := decide) only [rdlit64, mb], by simp (disch := decide) only [rdlit64, m20], by simp (disch := decide) only [rdlit64, m21], by simp (disch := decide) only [rdlit64, m22]⟩
  clear hM
  generalize hsh : (if q1 ≤ q2 then q1 else q2) = shares at *
  have hs21 : AgreeFrom inputStart t2 s := hag2.trans hag1
  have ht2a : 8 ≤ t2.stackSp.toNat := by rw [hsp] at hsp1; simp at hsp1; omega
  have ht2b : t2.stackSp.toNat ≤ inputStart.toNat := by rw [hsp] at hsp1'; simp at hsp1'; omega
  iterate 2 bstep [y6, y7, y8, y9, y10, yS]
  by_cases hz : shares = 0
  case pos =>
    iterate 3 bstep [hz]
    have : ¬ 0 < shares := by rw [hz]; exact UInt64.lt_irrefl 0
    sstep [this]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag5)
  have hz' : 0 < shares := by
    rw [UInt64.lt_iff_toNat_lt]; have : shares.toNat ≠ 0 := fun e => hz (UInt64.toNat_inj.mp (by simpa using e))
    simp; omega
  iterate 3 bstep [hz', y6, y7, y8, y9, y10, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22]
  by_cases hms : minShares ≤ shares
  case neg =>
    iterate 3 bstep [hms]
    sstep [hz', hms]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag5)
  sstep [hz', hms]
  iterate 5 bstep [hms, y6, y7, y8, y9, y10, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22]
  -- payA: mulDiv64Ceil
  obtain ⟨v3, e3, rg3, hQ3, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, h⟩ :=
    call_step (by simp) mulDivCeil_does (by simp) (by simp [set_apply, y10]) h
  simp only [set_apply] at hQ3 x3_0 x3_6 x3_7 x3_8 x3_9 x3_10
  simp [y6, y7, y8, y9, y10, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22] at hQ3 x3_6 x3_7 x3_8 x3_9 x3_10
  obtain ⟨m3, hm3e, hm3f, hQ3⟩ := hQ3
  rcases mulDivCeil_src shares resA supply t2 ht2a ht2b with
    ⟨p1, t3, hce1, hr1, hag3, hcpi3, hsp3, hsp3'⟩ | ⟨t3, hce1, hr1, hag3, hcpi3⟩
  case inr =>
    rcases hQ3 with ⟨q, hq, -, -⟩ | ⟨-, hv, he⟩
    · rw [hr1] at hq; cases hq
    rw [hv] at x3_0; rw [he] at h
    iterate 3 bstep [x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, Err.arithmeticOverflow]
    sstep [hce1]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x3_0]) (by
      simp only [after, fail_apply, andThen_err]; exact ((ceil_agree hm3f (by decide)).trans hag5).trans hag3.symm)
  rcases hQ3 with ⟨q, hq, hv, he⟩ | ⟨hn, -, -⟩
  case inr => rw [hr1] at hn; cases hn
  obtain rfl : p1 = q := Option.some.inj (hr1.symm.trans hq)
  rw [hv] at x3_0; rw [he] at h
  sstep [hce1]
  have ht3a : 8 ≤ t3.stackSp.toNat := by omega
  have ht3b : t3.stackSp.toNat ≤ inputStart.toNat := by omega
  iterate 9 bstep [x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22]
  -- payB: mulDiv64Ceil
  obtain ⟨v4, e4, rg4, hQ4, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, h⟩ :=
    call_step (by simp) mulDivCeil_does (by simp) (by simp [set_apply, x3_10]) h
  simp only [set_apply] at hQ4 x4_0 x4_6 x4_7 x4_8 x4_9 x4_10
  simp (disch := decide) [x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, rdlit64, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22] at hQ4 x4_6 x4_7 x4_8 x4_9 x4_10
  obtain ⟨m4, hm4e, hm4f, hQ4⟩ := hQ4
  rcases mulDivCeil_src shares resB supply t3 ht3a ht3b with
    ⟨p2, t4, hce2, hr2, hag4, hcpi4, hsp4, hsp4'⟩ | ⟨t4, hce2, hr2, hag4, hcpi4⟩
  case inr =>
    rcases hQ4 with ⟨q, hq, -, -⟩ | ⟨-, hv, he⟩
    · rw [hr2] at hq; cases hq
    rw [hv] at x4_0; rw [he] at h
    iterate 3 bstep [x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, Err.arithmeticOverflow]
    sstep [hce2]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x4_0]) (by
      simp only [after, fail_apply, andThen_err]
      exact ((ceil_agree hm4f (by decide)).trans ((by agree_tac ((ceil_agree hm3f (by decide)).trans hag5) : AgreeFrom inputStart _ t2).trans hag3.symm)).trans hag4.symm)
  rcases hQ4 with ⟨q, hq, hv, he⟩ | ⟨hn, -, -⟩
  case inr => rw [hr2] at hn; cases hn
  obtain rfl : p2 = q := Option.some.inj (hr2.symm.trans hq)
  rw [hv] at x4_0; rw [he] at h
  sstep [hce2]
  have hag4' : AgreeFrom inputStart m4 t4 := (ceil_agree hm4f (by decide)).trans
    (((by agree_tac ((ceil_agree hm3f (by decide)).trans hag5) : AgreeFrom inputStart _ t2).trans hag3.symm).trans hag4.symm)
  iterate 6 bstep [x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22]
  by_cases hpa : p1 ≤ maxA
  case neg =>
    iterate 3 bstep [hpa]
    sstep [hpa]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag4')
  iterate 2 bstep [hpa, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22]
  by_cases hpb : p2 ≤ maxB
  case neg =>
    iterate 3 bstep [hpb]
    sstep [hpa, hpb]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag4')
  sstep [hpa, hpb, checkedAdd64]
  iterate 7 bstep [hpb, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22]
  by_cases hov1 : resA ≤ resA + p1
  case neg =>
    have : resA + p1 < resA := UInt64.not_le.mp hov1
    iterate 1 bstep [this]
    sstep [hov1]
    exact fin_exit (pc := 2325) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag4')
  have hov1' : ¬ resA + p1 < resA := UInt64.not_lt.mpr hov1
  sstep [hov1, checkedAdd64]
  bstep [hov1']
  iterate 6 bstep [x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22]
  by_cases hov2 : resB ≤ resB + p2
  case neg =>
    have : resB + p2 < resB := UInt64.not_le.mp hov2
    iterate 1 bstep [this]
    sstep [hov2]
    exact fin_exit (pc := 2325) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag4')
  have hov2' : ¬ resB + p2 < resB := UInt64.not_lt.mpr hov2
  sstep [hov2, checkedAdd64]
  bstep [hov2']
  iterate 5 bstep [x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22]
  by_cases hov3 : supply ≤ supply + shares
  case neg =>
    have : supply + shares < supply := UInt64.not_le.mp hov3
    iterate 1 bstep [this]
    sstep [hov3]
    exact fin_exit (pc := 2325) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag4')
  have hov3' : ¬ supply + shares < supply := UInt64.not_lt.mpr hov3
  sstep [hov3]
  simp only [hov3', ite_false] at h
  have hs41 : AgreeFrom inputStart t4 s := (hag4.trans hag3).trans hs21
  have key := dphase5n (s := t4) (payA := p1) (payB := p2) (shares := shares) (newA := resA + p1) (newB := resB + p2)
    (newSupply := supply + shares) (bump := bump) (decA := decA) (decB := decB)
    (by rw [hcpi4, hcpi3, hcpi2, hcpi1]; exact hH) (by rw [hcpi4, hcpi3, hcpi2, hcpi1]; exact hK) (by rw [tokenProg_agree hs41 hpA]; exact htA)
    (by
      simp only [writeU64_cpiHandler]; rw [← hm4e]; simp only [writeU64_cpiHandler]; rw [← hm3e]
      rw [hc5', hcpi4, hcpi3, hcpi2, hcpi1])
    (by omega) (by omega)
    (by agree_tac hag4') hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hpA hpB
    (len_agree hs41 hc0 hl0) (len_agree hs41 hc2 hl2) (len_agree hs41 hc3 hl3) (len_agree hs41 hc4 hl4)
    (len_agree hs41 hc5 hl5) (len_agree hs41 hc6 hl6) (len_agree hs41 hc7 hl7) (len_agree hs41 hc8 hl8)
    (len_agree hs41 hc9 hl9) (len_agree hs41 hc10 hl10)
    (gap_agree hs41 hc0 hg0) (gap_agree hs41 hc1 hg1) (gap_agree hs41 hc2 hg2) (gap_agree hs41 hc3 hg3)
    (gap_agree hs41 hc4 hg4) (gap_agree hs41 hc5 hg5) (gap_agree hs41 hc6 hg6) (gap_agree hs41 hc7 hg7)
    (gap_agree hs41 hc8 hg8) (gap_agree hs41 hc9 hg9)
    (by simp [set_apply, x4_9, x3_9, y9]) (by simp [set_apply, x4_10, x3_10, y10])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ceil_rd hm4f, ceil_rd hm3f, yS, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, nm, na, nb, n20, n21, n22])
    h
  unfold drest5 at key
  sstep_at key
  exact key

end Spec.Amm
