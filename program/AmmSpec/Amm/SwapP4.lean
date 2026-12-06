import AmmSpec.Amm.SwapP5

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- The swap's source from its first checked addition (`LeanAmm.swap`'s text from there). -/
def rest3 (a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 po : UInt64) (dir : UInt8) (amountIn minOut resIn resOut : UInt64)
    (decIn decOut : UInt8) (fee : UInt16) (bump : UInt8) (virtIn virtOut : UInt64) : SolanaM Unit := do
  let d := AccountView.dataPtr c1
  let aToB := dir == 0
  let effIn ← checkedAdd64 resIn virtIn
  let effOut ← checkedAdd64 resOut virtOut
  -- the fee stays in the pool (swapStep)
  let (out, _, _) ← swapStep effIn effOut amountIn minOut fee
  -- and pays out only what it really holds
  SolanaM.require (out < resOut) Err.insufficientFunds
  let newIn ← checkedAdd64 resIn amountIn
  tokenTransferChecked c9 c7 c3 c5 a0 amountIn decIn
  tokenTransferCheckedSigned po c6 c4 c8 c2 out decOut tagAuth (AccountView.keyPtr c1) bump
  storeU64 d (if aToB then offResA else offResB) newIn
  storeU64 d (if aToB then offResB else offResA) (resOut - out)

end

/-- The swap from 1658 (the pool's words read) to its end, against `rest3`: the checked additions and `swapStep`,
then `phase5`. -/
theorem phase4 {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 po amountIn minOut resIn resOut virtIn virtOut : UInt64}
    {dir decIn decOut bump : UInt8} {fee : UInt16}
    (hH : CpiSeesContents s.cpiHandler) (hcpi : E.cpiHandler = s.cpiHandler) (hsp : s.stackSp = 0x200001000)
    (hag : AgreeFrom inputStart E s)
    (hc0 : InInput a0) (hc1 : InInput c1) (hc2 : InInput c2) (hc3 : InInput c3) (hc4 : InInput c4)
    (hc5 : InInput c5) (hc6 : InInput c6) (hc7 : InInput c7) (hc8 : InInput c8) (hc9 : InInput c9)
    (hpo : InInput po)
    (hl0 : (s.readU64 (a0 + 80)).toNat ≤ 10485760) (hl2 : (s.readU64 (c2 + 80)).toNat ≤ 10485760)
    (hl3 : (s.readU64 (c3 + 80)).toNat ≤ 10485760) (hl4 : (s.readU64 (c4 + 80)).toNat ≤ 10485760)
    (hl5 : (s.readU64 (c5 + 80)).toNat ≤ 10485760) (hl6 : (s.readU64 (c6 + 80)).toNat ≤ 10485760)
    (hl7 : (s.readU64 (c7 + 80)).toNat ≤ 10485760) (hl8 : (s.readU64 (c8 + 80)).toNat ≤ 10485760)
    (hg0 : Gap s a0 c1) (hg1 : Gap s c1 c2) (hg2 : Gap s c2 c3) (hg3 : Gap s c3 c4) (hg4 : Gap s c4 c5)
    (hg5 : Gap s c5 c6) (hg6 : Gap s c6 c7) (hg7 : Gap s c7 c8)
    (r1 : rg 1 = fee.toUInt64) (r2 : rg 2 = virtIn) (r3 : rg 3 = virtOut) (r9 : rg 9 = c1)
    (r10 : rg 10 = 0x200002000)
    (s0 : E.readU64 8589942544 = a0) (s1 : E.readU64 8589942552 = c9) (s2 : E.readU64 8589942560 = po)
    (s3 : E.readU64 8589942624 = c2) (s4 : E.readU64 8589942576 = c3) (s5 : E.readU64 8589942616 = c4)
    (s6 : E.readU64 8589942608 = c5) (s7 : E.readU64 8589942600 = c6) (s8 : E.readU64 8589942592 = c7)
    (s9 : E.readU64 8589942584 = c8) (s10 : E.readU64 8589942536 = amountIn) (s11 : E.readU64 8589942632 = minOut)
    (s12 : E.readU64 8589942488 = resIn) (s13 : E.readU64 8589942520 = resOut)
    (s14 : E.readU64 8589942512 = decIn.toUInt64) (s15 : E.readU64 8589942504 = decOut.toUInt64)
    (s16 : E.readU64 8589942496 = bump.toUInt64)
    (s17 : E.readU64 8589942568 = c1 + 88 + (if dir = 0 then 208 else 216))
    (s18 : E.readU64 8589942528 = c1 + 88 + (if dir = 0 then 216 else 208))
    (h : Halts is ⟨rg, 1658, [f], E⟩ o) :
    Fin f o (rest3 a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 po dir amountIn minOut resIn resOut decIn decOut fee bump virtIn
      virtOut s) := by
  unfold rest3
  sstep [checkedAdd64]
  iterate 4 bstep [r1, r2, r3, r9, r10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  by_cases hov1 : resIn ≤ resIn + virtIn
  case neg =>
    have : resIn + virtIn < resIn := UInt64.not_le.mp hov1
    iterate 1 bstep [this]
    sstep [hov1]
    exact fin_exit (pc := 1782) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  have hov1' : ¬ resIn + virtIn < resIn := UInt64.not_lt.mpr hov1
  sstep [hov1, checkedAdd64]
  iterate 4 bstep [r1, r2, r3, r9, r10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, hov1']
  generalize heI : resIn + virtIn = effIn at *
  by_cases hov2 : resOut ≤ resOut + virtOut
  case neg =>
    have : resOut + virtOut < resOut := UInt64.not_le.mp hov2
    iterate 1 bstep [this]
    sstep [hov2]
    exact fin_exit (pc := 1782) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  have hov2' : ¬ resOut + virtOut < resOut := UInt64.not_lt.mpr hov2
  sstep [hov2, LeanAmm.swapStep]
  generalize heO : resOut + virtOut = effOut at *
  bstep [r1, r2, r3, r9, r10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, hov2']
  by_cases he1 : effIn = 0
  case pos =>
    iterate 1 bstep [he1]
    have : ¬ 0 < effIn := by rw [he1]; exact UInt64.lt_irrefl 0
    sstep [this]
    exact fin_exit (pc := 1779) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  bstep [r1, r2, r3, r9, r10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, he1]
  by_cases he2 : effOut = 0
  case pos =>
    iterate 1 bstep [he2]
    have : ¬ 0 < effOut := by rw [he2]; exact UInt64.lt_irrefl 0
    sstep [this]
    exact fin_exit (pc := 1779) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  have he1' : 0 < effIn := by
    rw [UInt64.lt_iff_toNat_lt]; have : effIn.toNat ≠ 0 := fun e => he1 (UInt64.toNat_inj.mp (by simpa using e))
    simp; omega
  have he2' : 0 < effOut := by
    rw [UInt64.lt_iff_toNat_lt]; have : effOut.toNat ≠ 0 := fun e => he2 (UInt64.toNat_inj.mp (by simpa using e))
    simp; omega
  sstep [he1', he2', LeanAmm.maxFee]
  bstep [r1, r2, r3, r9, r10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, he2]
  by_cases hfee : fee ≤ 1000
  case neg =>
    iterate 3 bstep [r1, r2, r3, r9, r10, hfee]
    sstep [hfee]
    exact fin_exit (pc := 1790) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hfee]
  iterate 6 bstep [r1, r2, r3, r9, r10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, hfee]
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) mulDiv64_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, r1, r2, r3, r9, r10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  rcases mulDiv64_src amountIn (10000 - fee.toUInt64) 10000 s (by rw [hsp]; decide) (by rw [hsp]; decide) with
    ⟨q1, t1, hm1, -, hq1, hag1, hcpi1, hsp1, hsp1'⟩ | ⟨t1, hm1, hbad1, hag1, hcpi1⟩
  case inr =>
    rcases hQ1 with ⟨-, q, hq, m, -, -⟩ | ⟨rfl, -, he⟩
    · exfalso; have := q.toNat_lt; rcases hbad1 with h0 | h0
      · exact absurd h0 (by decide)
      · simp only [UInt64.reduceToNat] at h0 hq; omega
    rw [he] at h
    iterate 1 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10]
    sstep [hm1]
    exact fin_exit (pc := 1790) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x1_0]) (by simp only [after, fail_apply, andThen_err]; exact (by agree_tac hag : AgreeFrom inputStart _ s).trans hag1.symm)
  rcases hQ1 with ⟨rfl, q, hq, m1, hB1, he⟩ | ⟨-, hbad, -⟩
  case inr =>
    exfalso; have := q1.toNat_lt; simp only [UInt64.reduceToNat] at hq1 hbad; omega
  obtain rfl : q1 = q := UInt64.toNat_inj.mp (hq1.trans hq.symm)
  rw [he] at h
  have hagm1 : AgreeFrom inputStart m1 t1 := ((below_agree hB1 (by decide)).trans (by agree_tac hag)).trans hag1.symm
  sstep [hm1, checkedAdd64]
  iterate 5 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  by_cases hov3 : effIn ≤ effIn + q1
  case neg =>
    have : effIn + q1 < effIn := UInt64.not_le.mp hov3
    iterate 1 bstep [this]
    sstep [hov3]
    exact fin_exit (pc := 1782) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hagm1)
  have hov3' : ¬ effIn + q1 < effIn := UInt64.not_lt.mpr hov3
  sstep [hov3]
  generalize heT : effIn + q1 = total at *
  iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, hov3']
  obtain ⟨v2, e2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
    call_step (by simp) mulDiv64_does (by simp) trivial h
  simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
  have hs1a : 8 ≤ t1.stackSp.toNat := by rw [hsp] at hsp1; simp at hsp1; omega
  have hs1b : t1.stackSp.toNat ≤ inputStart.toNat := by rw [hsp] at hsp1'; simp [inputStart] at hsp1' ⊢; omega
  rcases mulDiv64_src q1 effOut total t1 hs1a hs1b with
    ⟨q2, t2, hm2, hdp2, hq2, hag2, hcpi2, hsp2, hsp2'⟩ | ⟨t2, hm2, hbad2, hag2, hcpi2⟩
  case inr =>
    rcases hQ2 with ⟨-, hdpos, q, hq, m, -, -⟩ | ⟨rfl, -, he⟩
    · exfalso; have := q.toNat_lt; rcases hbad2 with h0 | h0
      · subst h0; simp at hdpos
      · omega
    rw [he] at h
    iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10]
    sstep [hm2]
    exact fin_exit (pc := 1790) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x2_0]) (by simp only [after, fail_apply, andThen_err]; exact (by agree_tac hagm1 : AgreeFrom inputStart _ t1).trans hag2.symm)
  rcases hQ2 with ⟨rfl, -, q, hq, m2, hB2, he⟩ | ⟨-, hbad, -⟩
  case inr =>
    exfalso; have := q2.toNat_lt; rcases hbad with h0 | h0
    · subst h0; simp at hdp2
    · omega
  obtain rfl : q2 = q := UInt64.toNat_inj.mp (hq2.trans hq.symm)
  rw [he] at h
  have hagm2 : AgreeFrom inputStart m2 t2 := ((below_agree hB2 (by decide)).trans (by agree_tac hagm1)).trans hag2.symm
  sstep [hm2]
  iterate 4 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  by_cases hpos : 0 < q2
  case neg =>
    iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, hpos]
    sstep [hpos]
    exact fin_exit (pc := 1790) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hagm2)
  bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, hpos]
  bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, hpos]
  by_cases hmo : minOut ≤ q2
  case neg =>
    iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, hmo]
    sstep [hpos, hmo]
    exact fin_exit (pc := 1790) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hagm2)
  bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, hmo]
  by_cases hlt : q2 < effOut
  case neg =>
    iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, hlt]
    sstep [hpos, hmo, hlt]
    exact fin_exit (pc := 1790) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hagm2)
  sstep [hpos, hmo, hlt]
  iterate 4 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, hlt]
  by_cases hov4 : effIn ≤ effIn + amountIn
  case neg =>
    have : effIn + amountIn < effIn := UInt64.not_le.mp hov4
    iterate 1 bstep [this]
    sstep [hov4]
    exact fin_exit (pc := 1782) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hagm2)
  have hov4' : ¬ effIn + amountIn < effIn := UInt64.not_lt.mpr hov4
  sstep [hov4]
  iterate 2 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, hov4']
  by_cases hro : q2 < resOut
  case neg =>
    have : resOut ≤ q2 := UInt64.not_lt.mp hro
    iterate 1 bstep [this]
    sstep [hro]
    exact fin_exit (pc := 1779) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hagm2)
  have hro' : ¬ resOut ≤ q2 := UInt64.not_le.mpr hro
  sstep [hro, checkedAdd64]
  iterate 5 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, hro']
  by_cases hov5 : resIn ≤ resIn + amountIn
  case neg =>
    have : resIn + amountIn < resIn := UInt64.not_le.mp hov5
    iterate 1 bstep [this]
    sstep [hov5]
    exact fin_exit (pc := 1782) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hagm2)
  have hov5' : ¬ resIn + amountIn < resIn := UInt64.not_lt.mpr hov5
  sstep [hov5]
  simp only [hov5', ite_false] at h
  have hs21 : AgreeFrom inputStart t2 s := hag2.trans hag1
  have key := phase5 (s := t2) (out := q2) (amountIn := amountIn) (newIn := resIn + amountIn) (dir := dir) (minOut := minOut) (resIn := resIn)
    (resOut := resOut) (decIn := decIn) (decOut := decOut) (bump := bump)
    (by rw [hcpi2, hcpi1]; exact hH)
    (by rw [writeU64_cpiHandler, below_cpi hB2, writeU64_cpiHandler, below_cpi hB1]; (try simp only [writeU64_cpiHandler])
        rw [hcpi2, hcpi1]; exact hcpi)
    (by rw [hsp] at hsp1 hsp1'; simp at hsp1 hsp1'; omega) (by rw [hsp] at hsp1 hsp1'; simp at hsp1 hsp1'; omega)
    (by agree_tac hagm2) hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hpo
    (len_agree hs21 hc0 hl0) (len_agree hs21 hc2 hl2) (len_agree hs21 hc3 hl3) (len_agree hs21 hc4 hl4)
    (len_agree hs21 hc5 hl5) (len_agree hs21 hc6 hl6) (len_agree hs21 hc7 hl7) (len_agree hs21 hc8 hl8)
    (gap_agree hs21 hc0 hg0) (gap_agree hs21 hc1 hg1) (gap_agree hs21 hc2 hg2) (gap_agree hs21 hc3 hg3)
    (gap_agree hs21 hc4 hg4) (gap_agree hs21 hc5 hg5) (gap_agree hs21 hc6 hg6) (gap_agree hs21 hc7 hg7)
    (by simp [set_apply]) (by simp [set_apply]) (by simp [set_apply, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10]) (by simp [set_apply, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18])
    h
  unfold rest4 at key
  sstep_at key
  exact key

end Spec.Amm
