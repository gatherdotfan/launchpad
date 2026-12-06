import AmmSpec.Amm.DepositP2

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

theorem u8eq11 (x : UInt8) : x.toUInt64 = 11 ↔ x = 11 := by
  have := u8_toUInt64_eq x 11 (by decide); simpa using this

theorem u8eq12 (x : UInt8) : x.toUInt64 = 12 ↔ x = 12 := by
  have := u8_toUInt64_eq x 12 (by decide); simpa using this

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- The deposit's source after it has found its first token program `pA`, the cursor after it being `c12`. -/
def drest2b (a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 pA : UInt64) : SolanaM Unit := do
  let l ← (do
    let progB0 ← AccountView.nextCursor c12
    let progB ← tokenProgramAt progB0 11 c11 12 pA
    SolanaM.require (← AccountView.isSigner a0) Err.missingRequiredSignature
    checkPool c1 prog
    checkTokenProg c11
    requireRecorded c1 c2 offAuth
    requireRecorded c1 c3 offMintA
    requireRecorded c1 c4 offMintB
    requireRecorded c1 c5 offVaultA
    requireRecorded c1 c6 offVaultB
    requireRecorded c1 c9 offLpMint
    return (⟨a0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, pA, progB⟩ : Liquidity))
  dbody l ix

/-- The deposit's source after its eleven accounts. -/
def drest2 (a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : UInt64) : SolanaM Unit := do
  let l ← (do
    let progA0 ← AccountView.nextCursor c11
    let progA ← tokenProgramAt progA0 11 c11 11 c11
    let progB0 ← AccountView.nextCursor progA0
    let progB ← tokenProgramAt progB0 11 c11 12 progA
    SolanaM.require (← AccountView.isSigner a0) Err.missingRequiredSignature
    checkPool c1 prog
    checkTokenProg c11
    requireRecorded c1 c2 offAuth
    requireRecorded c1 c3 offMintA
    requireRecorded c1 c4 offMintB
    requireRecorded c1 c5 offVaultA
    requireRecorded c1 c6 offVaultB
    requireRecorded c1 c9 offLpMint
    return (⟨a0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, progA, progB⟩ : Liquidity))
  dbody l ix

end

set_option maxHeartbeats 4000000 in
/-- The deposit from 2070 (its first token program found) to its end, against `drest2b`. -/
theorem dphase2b {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 pA : UInt64}
    (hH : CpiSeesContents s.cpiHandler) (hK : CpiKeepsLens s.cpiHandler) (htA : tokenProg s pA = true ∨ pA = c11) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : s.stackSp = 0x200001000) (hag : AgreeFrom inputStart E s)
    (hc0 : InInput a0) (hc1 : InInput c1) (hc2 : InInput c2) (hc3 : InInput c3) (hc4 : InInput c4)
    (hc5 : InInput c5) (hc6 : InInput c6) (hc7 : InInput c7) (hc8 : InInput c8) (hc9 : InInput c9)
    (hc10 : InInput c10) (hc11 : InInput c11) (hc12 : InInput c12) (hc13 : InInput c13)
    (hix : InInput ix) (hprog : InInput prog)
    (hl0 : (s.readU64 (a0 + 80)).toNat ≤ 10485760) (hl2 : (s.readU64 (c2 + 80)).toNat ≤ 10485760)
    (hl3 : (s.readU64 (c3 + 80)).toNat ≤ 10485760) (hl4 : (s.readU64 (c4 + 80)).toNat ≤ 10485760)
    (hl5 : (s.readU64 (c5 + 80)).toNat ≤ 10485760) (hl6 : (s.readU64 (c6 + 80)).toNat ≤ 10485760)
    (hl7 : (s.readU64 (c7 + 80)).toNat ≤ 10485760) (hl8 : (s.readU64 (c8 + 80)).toNat ≤ 10485760)
    (hl9 : (s.readU64 (c9 + 80)).toNat ≤ 10485760) (hl10 : (s.readU64 (c10 + 80)).toNat ≤ 10485760)
    (hg0 : Gap s a0 c1) (hg1 : Gap s c1 c2) (hg2 : Gap s c2 c3) (hg3 : Gap s c3 c4) (hg4 : Gap s c4 c5)
    (hg5 : Gap s c5 c6) (hg6 : Gap s c6 c7) (hg7 : Gap s c7 c8) (hg8 : Gap s c8 c9) (hg9 : Gap s c9 c10)
    (r9 : rg 9 = c1) (r10 : rg 10 = 0x200002000)
    (s0 : E.readU64 8589942488 = a0) (s1 : E.readU64 8589942600 = ix) (s2 : E.readU64 8589942592 = c2)
    (s3 : E.readU64 8589942512 = c3) (s4 : E.readU64 8589942536 = c4) (s5 : E.readU64 8589942584 = c5)
    (s6 : E.readU64 8589942576 = c6) (s7 : E.readU64 8589942568 = c7) (s8 : E.readU64 8589942560 = c8)
    (s9 : E.readU64 8589942552 = c9) (s10 : E.readU64 8589942544 = c10)
    (s13 : E.readU64 8589942608 = prog) (s14 : E.readU64 8589942504 = c11)
    (hpA : InInput pA) (hn13 : nextAcc s c12 = c13)
    (s11 : E.readU64 8589942520 = pA) (sC : E.readU64 8589942528 = c12)
    (h : Halts is ⟨rg, 2070, [f], E⟩ o) :
    Fin f o (drest2b a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 pA s) := by
  unfold drest2b
  have E8' : ∀ c : UInt64, InInput c → E.readU8 c = s.readU8 c := fun c hc => readU8_agree hag hc.1
  have ENext : ∀ c : UInt64, InInput c → nextAcc E c = nextAcc s c := fun c hc => nextAcc_agree hag hc
  have ETok : ∀ c : UInt64, InInput c → tokenProg E c = tokenProg s c := fun c hc => tokenProg_agree hag hc
  sstep [nextCursor_eq, hn13, LeanAmm.tokenProgramAt]
  iterate 1 bstep [r9, r10, sC]
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) nextCursor_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [ENext, r9, r10, hn13, sC] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  obtain ⟨hv1, he1⟩ := hQ1
  rw [hv1] at x1_0
  rw [he1] at h
  iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, E8']
  by_cases hff : s.readU8 c13 = 255
  case pos =>
    sstep [hff, checkTokenOr2022Prog_src]
    iterate 1 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hff, Kit.readU64_writeU64_same]
    obtain ⟨v2, e2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
      call_step (by simp) checkTokenOr2022Prog_does (by simp) trivial h
    simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
    simp (disch := first | decide | assumption) [ETok, tokenProg_w64, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
    obtain ⟨hv2, he2⟩ := hQ2
    rw [hv2] at x2_0; rw [he2] at h
    by_cases htp2 : tokenProg s c13 = true
    case neg =>
      iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, htp2]
      sstep [htp2]
      exact fin_exit (pc := 2458) (by simp) h (by simp [set_apply, code, x2_0, htp2]) (by simp only [after]; agree_tac hag)
    sstep [htp2]
    iterate 2 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, htp2]
    have key := dphase2c (pB := c13) hH hK htA (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag) hc0 hc1
      hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hpA hc13 hix hprog hl0 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10
      hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 (by simp [set_apply, x2_9, x1_9]) (by simp [set_apply, x2_10, x1_10])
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
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s10])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s11])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s13])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s14]) h
    unfold drest2c at key
    sstep_at key
    exact key

  sstep [hff]
  bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hff, u8eq11]
  by_cases h11 : s.readU8 c13 = 11
  case pos =>
    sstep [h11]
    iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h11, s14]
    have key := dphase2c (pB := c11) hH hK htA (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag) hc0 hc1
      hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hpA hc11 hix hprog hl0 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10
      hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 (by simp [set_apply, x1_9]) (by simp [set_apply, x1_10])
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
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s10])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s11])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s14])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s13])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s14]) h
    unfold drest2c at key
    sstep_at key
    exact key

  sstep [h11]
  bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h11, u8eq12]
  by_cases h12 : s.readU8 c13 = 12
  case neg =>
    iterate 1 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h12]
    sstep [h12]
    exact fin_exit (pc := 2461) (by simp) h (by simp [set_apply, code]) (by simp only [after]; agree_tac hag)
  sstep [h12]
  iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h12, s11]
  have key := dphase2c (pB := pA) hH hK htA (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag) hc0 hc1
      hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hpA hpA hix hprog hl0 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10
      hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 (by simp [set_apply, x1_9]) (by simp [set_apply, x1_10])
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
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s10])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s11])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s11])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s13])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s14]) h
  unfold drest2c at key
  sstep_at key
  exact key


set_option maxHeartbeats 4000000 in
/-- The deposit from 2053 (its eleven accounts found) to its end, against `drest2`. -/
theorem dphase2 {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : UInt64}
    (hH : CpiSeesContents s.cpiHandler) (hK : CpiKeepsLens s.cpiHandler) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : s.stackSp = 0x200001000) (hag : AgreeFrom inputStart E s)
    (hc0 : InInput a0) (hc1 : InInput c1) (hc2 : InInput c2) (hc3 : InInput c3) (hc4 : InInput c4)
    (hc5 : InInput c5) (hc6 : InInput c6) (hc7 : InInput c7) (hc8 : InInput c8) (hc9 : InInput c9)
    (hc10 : InInput c10) (hc11 : InInput c11) (hc12 : InInput c12) (hc13 : InInput c13)
    (hix : InInput ix) (hprog : InInput prog)
    (hl0 : (s.readU64 (a0 + 80)).toNat ≤ 10485760) (hl2 : (s.readU64 (c2 + 80)).toNat ≤ 10485760)
    (hl3 : (s.readU64 (c3 + 80)).toNat ≤ 10485760) (hl4 : (s.readU64 (c4 + 80)).toNat ≤ 10485760)
    (hl5 : (s.readU64 (c5 + 80)).toNat ≤ 10485760) (hl6 : (s.readU64 (c6 + 80)).toNat ≤ 10485760)
    (hl7 : (s.readU64 (c7 + 80)).toNat ≤ 10485760) (hl8 : (s.readU64 (c8 + 80)).toNat ≤ 10485760)
    (hl9 : (s.readU64 (c9 + 80)).toNat ≤ 10485760) (hl10 : (s.readU64 (c10 + 80)).toNat ≤ 10485760)
    (hg0 : Gap s a0 c1) (hg1 : Gap s c1 c2) (hg2 : Gap s c2 c3) (hg3 : Gap s c3 c4) (hg4 : Gap s c4 c5)
    (hg5 : Gap s c5 c6) (hg6 : Gap s c6 c7) (hg7 : Gap s c7 c8) (hg8 : Gap s c8 c9) (hg9 : Gap s c9 c10)
    (r9 : rg 9 = c1) (r10 : rg 10 = 0x200002000)
    (s0 : E.readU64 8589942488 = a0) (s1 : E.readU64 8589942600 = ix) (s2 : E.readU64 8589942592 = c2)
    (s3 : E.readU64 8589942512 = c3) (s4 : E.readU64 8589942536 = c4) (s5 : E.readU64 8589942584 = c5)
    (s6 : E.readU64 8589942576 = c6) (s7 : E.readU64 8589942568 = c7) (s8 : E.readU64 8589942560 = c8)
    (s9 : E.readU64 8589942552 = c9) (s10 : E.readU64 8589942544 = c10)
    (s13 : E.readU64 8589942608 = prog) (sx : E.readU64 8589942776 = c11)
    (hn12 : nextAcc s c11 = c12) (hn13 : nextAcc s c12 = c13)
    (h : Halts is ⟨rg, 2053, [f], E⟩ o) :
    Fin f o (drest2 a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 s) := by
  unfold drest2
  have E8' : ∀ c : UInt64, InInput c → E.readU8 c = s.readU8 c := fun c hc => readU8_agree hag hc.1
  have ENext : ∀ c : UInt64, InInput c → nextAcc E c = nextAcc s c := fun c hc => nextAcc_agree hag hc
  have ETok : ∀ c : UInt64, InInput c → tokenProg E c = tokenProg s c := fun c hc => tokenProg_agree hag hc
  sstep [nextCursor_eq, hn12, LeanAmm.tokenProgramAt]
  iterate 3 bstep [r9, r10, sx]
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) nextCursor_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [ENext, nextAcc_w64, r9, r10, hn12, sx] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  obtain ⟨hv1, he1⟩ := hQ1
  rw [hv1] at x1_0
  rw [he1] at h
  iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, E8']
  by_cases hff : s.readU8 c12 = 255
  case pos =>
    sstep [hff, checkTokenOr2022Prog_src]
    iterate 1 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hff, Kit.readU64_writeU64_same]
    obtain ⟨v2, e2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
      call_step (by simp) checkTokenOr2022Prog_does (by simp) trivial h
    simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
    simp (disch := first | decide | assumption) [ETok, tokenProg_w64, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
    obtain ⟨hv2, he2⟩ := hQ2
    rw [hv2] at x2_0; rw [he2] at h
    by_cases htp : tokenProg s c12 = true
    case neg =>
      iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, htp]
      sstep [htp]
      exact fin_exit (pc := 2458) (by simp) h (by simp [set_apply, code, x2_0, htp]) (by simp only [after]; agree_tac hag)
    sstep [htp]
    iterate 4 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, htp, Kit.readU64_writeU64_same, rdlit64]
    have key := dphase2b (pA := c12) (c13 := c13) hH hK (Or.inl htp) (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag)
      hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hix hprog hl0 hl2 hl3 hl4 hl5 hl6 hl7 hl8
      hl9 hl10 hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 (by simp [set_apply, x2_9, x1_9]) (by simp [set_apply, x2_10, x1_10])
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
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s10])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s13])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, x1_0])
      hc12 hn13
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, x1_0]) h
    unfold drest2b LeanAmm.tokenProgramAt at key
    sstep_at key
    exact key

  sstep [hff]
  bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hff, u8eq11]
  by_cases h11 : s.readU8 c12 = 11
  case neg =>
    iterate 1 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h11]
    sstep [h11]
    exact fin_exit (pc := 2461) (by simp) h (by simp [set_apply, code]) (by simp only [after]; agree_tac hag)
  sstep [h11]
  iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h11, Kit.readU64_writeU64_same, rdlit64]
  have key := dphase2b (pA := c11) (c13 := c13) hH hK (Or.inr rfl) (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag)
      hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hix hprog hl0 hl2 hl3 hl4 hl5 hl6 hl7 hl8
      hl9 hl10 hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 (by simp [set_apply, x1_9]) (by simp [set_apply, x1_10])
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
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s10])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s13])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, x1_0])
      hc11 hn13
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, Kit.readU64_writeU64_same])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, x1_0]) h
  unfold drest2b LeanAmm.tokenProgramAt at key
  sstep_at key
  exact key


end Spec.Amm
