import AmmSpec.Amm.WithdrawP4

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- The withdrawal's source after its accounts are checked (`LeanAmm.withdraw`'s text from there). -/
def wrest3 (a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB ix : UInt64) : SolanaM Unit := do
  let shares ← loadU64 ix 1
  let minA ← loadU64 ix 9
  let minB ← loadU64 ix 17
  let d := AccountView.dataPtr c1
  SolanaM.require ((← loadU64 d offVirtA) == 0 && (← loadU64 d offVirtB) == 0) Err.invalidArgument
  let resA ← loadU64 d offResA
  let resB ← loadU64 d offResB
  let supply ← loadU64 d offShares
  let (outA, outB, newA, newB, newSupply) ← withdrawStep shares resA resB supply minA minB
  let bump ← loadU8 d offBump
  let decA ← loadU8 d offDecA
  let decB ← loadU8 d offDecB
  tokenBurn c11 c10 c9 a0 shares
  tokenTransferCheckedSigned pA c5 c3 c7 c2 outA decA tagAuth (AccountView.keyPtr c1) bump
  tokenTransferCheckedSigned pB c6 c4 c8 c2 outB decB tagAuth (AccountView.keyPtr c1) bump
  storeU64 d offResA newA
  storeU64 d offResB newB
  storeU64 d offShares newSupply

end

set_option maxHeartbeats 4000000 in
/-- The withdrawal from 1279 (its accounts checked) to its end, against `wrest3`: the instruction's words, the pool's,
`withdrawStep`, then `wphase4`. -/
theorem wphase3 {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB ix : UInt64}
    (hH : CpiSeesContents s.cpiHandler) (hL : CpiLensBounded s.cpiHandler) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : s.stackSp = 0x200001000) (hag : AgreeFrom inputStart E s)
    (hc0 : InInput a0) (hc1 : InInput c1) (hc2 : InInput c2) (hc3 : InInput c3) (hc4 : InInput c4)
    (hc5 : InInput c5) (hc6 : InInput c6) (hc7 : InInput c7) (hc8 : InInput c8) (hc9 : InInput c9)
    (hc10 : InInput c10) (hc11 : InInput c11) (hpA : InInput pA) (hpB : InInput pB) (hix : InInput ix)
    (hl0 : (s.readU64 (a0 + 80)).toNat ≤ 10485760) (hl2 : (s.readU64 (c2 + 80)).toNat ≤ 10485760)
    (hl3 : (s.readU64 (c3 + 80)).toNat ≤ 10485760) (hl4 : (s.readU64 (c4 + 80)).toNat ≤ 10485760)
    (hl5 : (s.readU64 (c5 + 80)).toNat ≤ 10485760) (hl6 : (s.readU64 (c6 + 80)).toNat ≤ 10485760)
    (hl7 : (s.readU64 (c7 + 80)).toNat ≤ 10485760) (hl8 : (s.readU64 (c8 + 80)).toNat ≤ 10485760)
    (hl9 : (s.readU64 (c9 + 80)).toNat ≤ 10485760) (hl10 : (s.readU64 (c10 + 80)).toNat ≤ 10485760)
    (hg0 : Gap s a0 c1) (hg1 : Gap s c1 c2) (hg2 : Gap s c2 c3) (hg3 : Gap s c3 c4) (hg4 : Gap s c4 c5)
    (hg5 : Gap s c5 c6) (hg6 : Gap s c6 c7) (hg7 : Gap s c7 c8) (hg8 : Gap s c8 c9) (hg9 : Gap s c9 c10)
    (r8 : rg 8 = c11) (r9 : rg 9 = c1) (r10 : rg 10 = 0x200002000)
    (s0 : E.readU64 8589942440 = a0) (s1 : E.readU64 8589942488 = ix) (s2 : E.readU64 8589942480 = c2)
    (s3 : E.readU64 8589942552 = c3) (s4 : E.readU64 8589942544 = c4) (s5 : E.readU64 8589942536 = c5)
    (s6 : E.readU64 8589942528 = c6) (s7 : E.readU64 8589942520 = c7) (s8 : E.readU64 8589942512 = c8)
    (s9 : E.readU64 8589942504 = c9) (s10 : E.readU64 8589942496 = c10) (s11 : E.readU64 8589942472 = pA)
    (s12 : E.readU64 8589942464 = pB)
    (h : Halts is ⟨rg, 1279, [f], E⟩ o) :
    Fin f o (wrest3 a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB ix s) := by
  unfold wrest3
  have E8 : ∀ c k : UInt64, InInput c → k.toNat ≤ 2 ^ 20 → E.readU8 (c + k) = s.readU8 (c + k) := fun c k hc hk =>
    readU8_agree hag (inIn_add hc k hk).1
  have E64 : ∀ c k : UInt64, InInput c → k.toNat ≤ 2 ^ 20 → E.readU64 (c + k) = s.readU64 (c + k) := fun c k hc hk =>
    readU64_agree hag (inIn_add hc k hk).1 (by have := inIn_add hc k hk; omega)
  have E8x : ∀ c k j : UInt64, InInput c → k.toNat ≤ 2 ^ 19 → j.toNat ≤ 2 ^ 19 →
      E.readU8 (c + k + j) = s.readU8 (c + k + j) := fun c k j hc hk hj =>
    readU8_agree hag (inIn_add2 hc k j hk hj).1
  have E64x : ∀ c k j : UInt64, InInput c → k.toNat ≤ 2 ^ 19 → j.toNat ≤ 2 ^ 19 →
      E.readU64 (c + k + j) = s.readU64 (c + k + j) := fun c k j hc hk hj =>
    readU64_agree hag (inIn_add2 hc k j hk hj).1 (by have := inIn_add2 hc k j hk hj; omega)
  have comm : ∀ x : UInt64, x + (c1 + 88) = c1 + 88 + x := fun x => UInt64.add_comm _ _
  sstep []
  iterate 10 bstep [r8, r9, r10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, E64]
  sstep [UInt64.add_assoc, UInt64.reduceAdd, LeanAmm.offShares]
  generalize hsh : s.readU64 (ix + 1) = shares at *
  generalize hmA : s.readU64 (ix + 9) = minA at *
  generalize hmB : s.readU64 (ix + 17) = minB at *
  generalize hvA : s.readU64 (c1 + 320) = virtA at *
  generalize hvB : s.readU64 (c1 + 328) = virtB at *
  by_cases hva : virtA = 0
  case neg =>
    iterate 2 bstep [hva]
    have : (virtA == 0) = false := by simpa using hva
    sstep [this]
    exact fin_exit (pc := 1439) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  bstep [hva]
  by_cases hvb : virtB = 0
  case neg =>
    iterate 2 bstep [hvb]
    sstep [hva, hvb, beq_self_eq_true, Bool.and_self]
    exact fin_exit (pc := 1439) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hva, hvb, beq_self_eq_true, Bool.and_self]
  iterate 6 bstep [hvb, r8, r9, r10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, E64]
  generalize hrA : s.readU64 (c1 + 296) = resA at *
  generalize hrB : s.readU64 (c1 + 304) = resB at *
  generalize hsu : s.readU64 (c1 + 312) = supply at *
  sstep [LeanAmm.withdrawStep, LeanAmm.locked]
  by_cases hs0 : shares = 0
  case pos =>
    iterate 2 bstep [hs0]
    sstep [hs0]
    exact fin_exit (pc := 1439) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  bstep [hs0]
  by_cases hsu1 : supply ≤ 1000
  case pos =>
    iterate 2 bstep [hsu1]
    have : ¬ 1000 < supply := UInt64.not_lt.mpr hsu1
    sstep [this]
    exact fin_exit (pc := 1439) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  iterate 3 bstep [hsu1]
  have hsu1' : 1000 < supply := UInt64.not_le.mp hsu1
  have hsm : supply + 18446744073709550616 = supply - 1000 := by
    rw [UInt64.sub_eq_add_neg]; rfl
  by_cases hsh2 : shares ≤ supply - 1000
  case neg =>
    have : supply - 1000 < shares := UInt64.not_le.mp hsh2
    iterate 2 bstep [hsm, this]
    have hs0' : 0 < shares := by
      rw [UInt64.lt_iff_toNat_lt]; have : shares.toNat ≠ 0 := fun e => hs0 (UInt64.toNat_inj.mp (by simpa using e))
      simp; omega
    sstep [hs0', hsu1', hsh2]
    exact fin_exit (pc := 1439) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  have hs0' : 0 < shares := by
    rw [UInt64.lt_iff_toNat_lt]; have : shares.toNat ≠ 0 := fun e => hs0 (UInt64.toNat_inj.mp (by simpa using e))
    simp; omega
  have hsh2' : ¬ supply - 1000 < shares := UInt64.not_lt.mpr hsh2
  sstep [hs0', hsu1', hsh2]
  iterate 6 bstep [hsm, hsh2', r8, r9, r10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) mulDiv64_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, r8, r9, r10] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  rcases mulDiv64_src shares resA supply s (by rw [hsp]; decide) (by rw [hsp]; decide) with
    ⟨q1, t1, hm1, hdp1, hq1, hag1, hcpi1, hsp1, hsp1'⟩ | ⟨t1, hm1, hbad1, hag1, hcpi1⟩
  case inr =>
    rcases hQ1 with ⟨-, hdpos, q, hq, m, -, -⟩ | ⟨rfl, -, he⟩
    · exfalso; have := q.toNat_lt; rcases hbad1 with h0 | h0
      · subst h0; simp at hdpos
      · omega
    rw [he] at h
    iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10]
    sstep [hm1]
    exact fin_exit (pc := 1444) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x1_0]) (by simp only [after, fail_apply, andThen_err]; exact (by agree_tac hag : AgreeFrom inputStart _ s).trans hag1.symm)
  rcases hQ1 with ⟨rfl, -, q, hq, m1, hB1, he⟩ | ⟨-, hbad, -⟩
  case inr =>
    exfalso; have := q1.toNat_lt; rcases hbad with h0 | h0
    · subst h0; simp at hdp1
    · omega
  obtain rfl : q1 = q := UInt64.toNat_inj.mp (hq1.trans hq.symm)
  rw [he] at h
  have hagm1 : AgreeFrom inputStart m1 t1 := ((below_agree hB1 (by decide)).trans (by agree_tac hag)).trans hag1.symm
  sstep [hm1]
  iterate 9 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]
  obtain ⟨v2, e2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
    call_step (by simp) mulDiv64_does (by simp) trivial h
  simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
  have hs1a : 8 ≤ t1.stackSp.toNat := by rw [hsp] at hsp1; simp at hsp1; omega
  have hs1b : t1.stackSp.toNat ≤ inputStart.toNat := by rw [hsp] at hsp1'; simp [inputStart] at hsp1' ⊢; omega
  rcases mulDiv64_src shares resB supply t1 hs1a hs1b with
    ⟨q2, t2, hm2, hdp2, hq2, hag2, hcpi2, hsp2, hsp2'⟩ | ⟨t2, hm2, hbad2, hag2, hcpi2⟩
  case inr =>
    rcases hQ2 with ⟨-, hdpos, q, hq, m, -, -⟩ | ⟨rfl, -, he⟩
    · exfalso; have := q.toNat_lt; rcases hbad2 with h0 | h0
      · subst h0; simp at hdpos
      · omega
    rw [he] at h
    iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10]
    sstep [hm2]
    exact fin_exit (pc := 1444) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x2_0]) (by simp only [after, fail_apply, andThen_err]; exact (by agree_tac hagm1 : AgreeFrom inputStart _ t1).trans hag2.symm)
  rcases hQ2 with ⟨rfl, -, q, hq, m2, hB2, he⟩ | ⟨-, hbad, -⟩
  case inr =>
    exfalso; have := q2.toNat_lt; rcases hbad with h0 | h0
    · subst h0; simp at hdp2
    · omega
  obtain rfl : q2 = q := UInt64.toNat_inj.mp (hq2.trans hq.symm)
  rw [he] at h
  have hagm2 : AgreeFrom inputStart m2 t2 := ((below_agree hB2 (by decide)).trans (by agree_tac hagm1)).trans hag2.symm
  sstep [hm2]
  iterate 6 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]
  by_cases hma : minA ≤ q1
  case neg =>
    iterate 4 bstep [hma]
    sstep [hma]
    exact fin_exit (pc := 1444) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hagm2)
  iterate 3 bstep [hma, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]
  by_cases hmb : minB ≤ q2
  case neg =>
    iterate 4 bstep [hmb]
    sstep [hma, hmb]
    exact fin_exit (pc := 1444) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hagm2)
  sstep [hma, hmb]
  iterate 12 bstep [hmb, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]
  gen_env_as h e5 he5
  have hag5 : AgreeFrom inputStart e5 t2 := by rw [← he5]; agree_tac hagm2
  have b96 : e5.readU8 (c1 + 96) = t2.readU8 (c1 + 96) := readU8_agree hag5 (inIn_add hc1 96 (by decide)).1
  have b97 : e5.readU8 (c1 + 97) = t2.readU8 (c1 + 97) := readU8_agree hag5 (inIn_add hc1 97 (by decide)).1
  have b98 : e5.readU8 (c1 + 98) = t2.readU8 (c1 + 98) := readU8_agree hag5 (inIn_add hc1 98 (by decide)).1
  iterate 5 bstep [b96, b97, b98, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10]
  have hs21 : AgreeFrom inputStart t2 s := hag2.trans hag1
  have key := wphase4 (s := t2) (shares := shares) (outA := q1) (outB := q2) (newA := resA - q1) (newB := resB - q2)
    (newSupply := supply - shares) (bump := t2.readU8 (c1 + 96)) (decA := t2.readU8 (c1 + 97))
    (decB := t2.readU8 (c1 + 98))
    (by rw [hcpi2, hcpi1]; exact hH) (by rw [hcpi2, hcpi1]; exact hL)
    (by rw [writeU64_cpiHandler, writeU64_cpiHandler, ← he5]; simp only [writeU64_cpiHandler]; rw [below_cpi hB2]
        simp only [writeU64_cpiHandler]; rw [below_cpi hB1]; simp only [writeU64_cpiHandler]; rw [hcpi2, hcpi1]; exact hcpi)
    (by rw [hsp] at hsp1 hsp1'; simp at hsp1 hsp1'; omega) (by rw [hsp] at hsp1 hsp1'; simp at hsp1 hsp1'; omega)
    (by agree_tac hag5) hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hpA hpB
    (len_agree hs21 hc0 hl0) (len_agree hs21 hc2 hl2) (len_agree hs21 hc3 hl3) (len_agree hs21 hc4 hl4)
    (len_agree hs21 hc5 hl5) (len_agree hs21 hc6 hl6) (len_agree hs21 hc7 hl7) (len_agree hs21 hc8 hl8)
    (len_agree hs21 hc9 hl9) (len_agree hs21 hc10 hl10)
    (gap_agree hs21 hc0 hg0) (gap_agree hs21 hc1 hg1) (gap_agree hs21 hc2 hg2) (gap_agree hs21 hc3 hg3)
    (gap_agree hs21 hc4 hg4) (gap_agree hs21 hc5 hg5) (gap_agree hs21 hc6 hg6) (gap_agree hs21 hc7 hg7)
    (gap_agree hs21 hc8 hg8) (gap_agree hs21 hc9 hg9)
    (by simp [set_apply]) (by simp [set_apply, x2_7, x1_7]) (by simp [set_apply, x2_8, x1_8, r8])
    (by simp [set_apply, x2_9, x1_9, r9]) (by simp [set_apply, x2_10, x1_10, r10])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ← he5, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ← he5, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ← he5, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ← he5, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ← he5, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ← he5, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ← he5, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ← he5, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ← he5, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ← he5, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ← he5, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ← he5, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ← he5, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ← he5, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ← he5, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ← he5, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ← he5, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ← he5, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, ← he5, below_rd hB2, below_rd hB1, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12])
    h
  unfold wrest4 at key
  sstep_at key
  simp only [LeanAmm.offShares] at key ⊢
  exact key

end Spec.Amm
