import AmmSpec.Amm.SwapP3

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- The swap's source after its nine account checks (`LeanAmm.swap`'s text from there), the accounts being the
cursors `c1` … `c9` after `a0`. -/
def rest1 (a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 : UInt64) : SolanaM Unit := do
  checkTokenOr2022Prog c9
  let progOut0 ← AccountView.nextCursor c9
  let progOut ← tokenProgramAt progOut0 9 c9 9 c9
  SolanaM.require (← AccountView.isSigner a0) Err.missingRequiredSignature
  checkPool c1 prog
  requireRecorded c1 c2 offAuth
  let dir ← loadU8 ix 1
  let amountIn ← loadU64 ix 2
  let minOut ← loadU64 ix 10
  SolanaM.require (amountIn > 0 && dir <= 1) Err.invalidArgument
  let d := AccountView.dataPtr c1
  let aToB := dir == 0
  requireRecorded c1 c3 (if aToB then offMintA else offMintB)
  requireRecorded c1 c4 (if aToB then offMintB else offMintA)
  requireRecorded c1 c5 (if aToB then offVaultA else offVaultB)
  requireRecorded c1 c6 (if aToB then offVaultB else offVaultA)
  let resIn ← loadU64 d (if aToB then offResA else offResB)
  let resOut ← loadU64 d (if aToB then offResB else offResA)
  let decIn ← loadU8 d (if aToB then offDecA else offDecB)
  let decOut ← loadU8 d (if aToB then offDecB else offDecA)
  let fee ← loadU16 d offFee
  let bump ← loadU8 d offBump
  -- a curve prices on what it holds and what it counts as held (0 but in a curve)
  let virtIn ← loadU64 d (if aToB then offVirtA else offVirtB)
  let virtOut ← loadU64 d (if aToB then offVirtB else offVirtA)
  let effIn ← checkedAdd64 resIn virtIn
  let effOut ← checkedAdd64 resOut virtOut
  -- the fee stays in the c1 (swapStep)
  let (out, _, _) ← swapStep effIn effOut amountIn minOut fee
  -- and pays out only what it really holds
  SolanaM.require (out < resOut) Err.insufficientFunds
  let newIn ← checkedAdd64 resIn amountIn
  tokenTransferChecked c9 c7 c3 c5 a0 amountIn decIn
  tokenTransferCheckedSigned progOut c6 c4 c8 c2 out decOut tagAuth (AccountView.keyPtr c1) bump
  storeU64 d (if aToB then offResA else offResB) newIn
  storeU64 d (if aToB then offResB else offResA) (resOut - out)

end

/-- The swap from 1524 (its nine accounts checked, the frame holding them) to its end, against `rest1`. -/
theorem phase2 {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : UInt64}
    (hH : CpiSeesContents s.cpiHandler) (hcpi : E.cpiHandler = s.cpiHandler) (hsp : s.stackSp = 0x200001000)
    (hag : AgreeFrom inputStart E s)
    (hc0 : InInput a0) (hc1 : InInput c1) (hc2 : InInput c2) (hc3 : InInput c3) (hc4 : InInput c4)
    (hc5 : InInput c5) (hc6 : InInput c6) (hc7 : InInput c7) (hc8 : InInput c8) (hc9 : InInput c9)
    (hc10 : InInput c10)
    (hl0 : (s.readU64 (a0 + 80)).toNat ≤ 10485760) (hl2 : (s.readU64 (c2 + 80)).toNat ≤ 10485760)
    (hl3 : (s.readU64 (c3 + 80)).toNat ≤ 10485760) (hl4 : (s.readU64 (c4 + 80)).toNat ≤ 10485760)
    (hl5 : (s.readU64 (c5 + 80)).toNat ≤ 10485760) (hl6 : (s.readU64 (c6 + 80)).toNat ≤ 10485760)
    (hl7 : (s.readU64 (c7 + 80)).toNat ≤ 10485760) (hl8 : (s.readU64 (c8 + 80)).toNat ≤ 10485760)
    (hg0 : Gap s a0 c1) (hg1 : Gap s c1 c2) (hg2 : Gap s c2 c3) (hg3 : Gap s c3 c4) (hg4 : Gap s c4 c5)
    (hg5 : Gap s c5 c6) (hg6 : Gap s c6 c7) (hg7 : Gap s c7 c8)
    (hl10 : (s.readU64 (c10 + 80)).toNat ≤ 10485760) (hl9 : (s.readU64 (c9 + 80)).toNat ≤ 10485760)
    (hn10 : nextAcc s c9 = c10) (hprog : InInput prog) (hix : InInput ix)
    (r0 : rg 0 = 0) (r9 : rg 9 = c1) (r10 : rg 10 = 0x200002000)
    (s0 : E.readU64 8589942544 = a0) (s1 : E.readU64 8589942632 = prog) (s2 : E.readU64 8589942568 = ix)
    (s3 : E.readU64 8589942624 = c2) (s4 : E.readU64 8589942576 = c3) (s5 : E.readU64 8589942616 = c4)
    (s6 : E.readU64 8589942608 = c5) (s7 : E.readU64 8589942600 = c6) (s8 : E.readU64 8589942592 = c7)
    (s9 : E.readU64 8589942584 = c8) (s10 : E.readU64 8589942776 = c9)
    (h : Halts is ⟨rg, 1524, [f], E⟩ o) : Fin f o (rest1 a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 s) := by
  unfold rest1
  have E8 : ∀ c k : UInt64, InInput c → k.toNat ≤ 2 ^ 20 → E.readU8 (c + k) = s.readU8 (c + k) := fun c k hc hk =>
    readU8_agree hag (inIn_add hc k hk).1
  have E8' : ∀ c : UInt64, InInput c → E.readU8 c = s.readU8 c := fun c hc => readU8_agree hag hc.1
  have ENext : ∀ c : UInt64, InInput c → nextAcc E c = nextAcc s c := fun c hc => nextAcc_agree hag hc
  have ETok : ∀ c : UInt64, InInput c → tokenProg E c = tokenProg s c := fun c hc => tokenProg_agree hag hc
  sstep [checkTokenOr2022Prog_src]
  iterate 5 bstep [r0, r9, r10, s10]
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) checkTokenOr2022Prog_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, recorded_w64, poolCheck_w64, tokenProg_w64, ENext, E8', E8, ETok, r0, r9, r10, s10] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  obtain ⟨rfl, rfl⟩ := hQ1
  by_cases htp : tokenProg s c9 = true
  case neg =>
    iterate 1 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, htp]
    sstep [htp]
    exact fin_exit (pc := 1790) (by simp) h (by simp [set_apply, code, x1_0, htp]) (by simp only [after]; agree_tac hag)
  sstep [htp, nextCursor_eq, hn10, LeanAmm.tokenProgramAt]
  iterate 2 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, htp]
  obtain ⟨v2, e2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
    call_step (by simp) nextCursor_does (by simp) trivial h
  simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, recorded_w64, poolCheck_w64, tokenProg_w64, ENext, E8', E8, ETok, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hn10] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
  obtain ⟨rfl, rfl⟩ := hQ2
  iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, E8']
  by_cases hff : s.readU8 v2 = 255
  case pos =>
    sstep [hff, checkTokenOr2022Prog_src]
    iterate 1 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, hff]
    obtain ⟨v3, e3, rg3, hQ3, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, h⟩ :=
      call_step (by simp) checkTokenOr2022Prog_does (by simp) trivial h
    simp only [set_apply] at hQ3 x3_0 x3_6 x3_7 x3_8 x3_9 x3_10
    simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, recorded_w64, poolCheck_w64, tokenProg_w64, ENext, E8', E8, ETok, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, x1_6, x1_7, x1_8, x1_9, x1_10] at hQ3 x3_6 x3_7 x3_8 x3_9 x3_10
    obtain ⟨rfl, rfl⟩ := hQ3
    by_cases htp2 : tokenProg s v2 = true
    case neg =>
      iterate 3 bstep [x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, htp2]
      sstep [htp2]
      exact fin_exit (pc := 1790) (by simp) h (by simp [set_apply, code, x3_0, htp2]) (by simp only [after]; agree_tac hag)
    sstep [htp2]
    iterate 3 bstep [x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, htp2]
    have key := phase3 (po := v2) hH (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag) hc0 hc1 hc2
      hc3 hc4 hc5 hc6 hc7 hc8 hc9 (by assumption) hl0 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7
      hprog hix
      (by simp [set_apply, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, x1_9, x1_10, r9]) (by simp [set_apply, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, x1_9, x1_10, r10])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s1])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s2])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s3])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s4])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s5])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s6])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s7])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s8])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s9])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64]) h
    unfold rest2 at key
    sstep_at key
    exact key
  sstep [hff]
  bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, hff]
  by_cases h9 : s.readU8 v2 = 9
  case neg =>
    iterate 1 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h9]
    sstep [h9]
    exact fin_exit (pc := 1793) (by simp) h (by simp [set_apply, code]) (by simp only [after]; agree_tac hag)
  sstep [h9]
  iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h9]
  have key := phase3 (po := c9) hH (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag) hc0 hc1 hc2
    hc3 hc4 hc5 hc6 hc7 hc8 hc9 (by assumption) hl0 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7
      hprog hix
    (by simp [set_apply, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, x1_9, x1_10, r9]) (by simp [set_apply, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, x1_9, x1_10, r10])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s1])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s2])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s3])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s4])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s5])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s6])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s7])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s8])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s9])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64]) h
  unfold rest2 at key
  sstep_at key
  exact key

end Spec.Amm
