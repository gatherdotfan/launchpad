import AmmSpec.Amm.OpenP3

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

theorem u8eq8 (x : UInt8) : x.toUInt64 = 8 ↔ x = 8 := by
  have := u8_toUInt64_eq x 8 (by decide); simpa using this

theorem u8eq9 (x : UInt8) : x.toUInt64 = 9 ↔ x = 9 := by
  have := u8_toUInt64_eq x 9 (by decide); simpa using this

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- Opening a pool, from its second token program (its first, `pA`, found; `c9` the cursor after the token program). -/
def orest2b (a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 pA : UInt64) : SolanaM Unit := do
  let _ ← (do
    let progB0 ← AccountView.nextCursor c9
    let progB ← tokenProgramAt progB0 8 c8 9 pA
    let c10 := progB0
    let pB := progB
    SolanaM.require (← AccountView.isSigner a0) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable a0) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr a0) prog) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen a0) == poolSize) Err.invalidAccountData
    SolanaM.require ((← loadU64 (AccountView.dataPtr a0) offMagic) == 0) Err.accountAlreadyInitialized
    checkSystemProg c7
    checkTokenProg c8
    let bump ← loadU8 ix 1
    let fee ← loadU16 ix 2
    SolanaM.require (fee <= maxFee) Err.invalidArgument
    SolanaM.require (!(← pubkeyEq (AccountView.keyPtr c2) (AccountView.keyPtr c3))) Err.invalidArgument
    SolanaM.require (!(← AccountView.isSigner c1)) Err.invalidArgument
    systemAllocateSigned c7 c1 0 tagAuth (AccountView.keyPtr a0) bump
    let decA ← checkMint c2 pA
    let decB ← checkMint c3 pB
    checkVault c4 c2 pA c1
    checkVault c5 c3 pB c1
    checkLpMint c6 c8 c1
    let d := AccountView.dataPtr a0
    storeU64 d offMagic magic
    storeU8 d offBump bump
    storeU8 d offDecA decA
    storeU8 d offDecB decB
    storeU16 d offFee fee
    pubkeyCopy (d + offMintA) (AccountView.keyPtr c2)
    pubkeyCopy (d + offMintB) (AccountView.keyPtr c3)
    pubkeyCopy (d + offVaultA) (AccountView.keyPtr c4)
    pubkeyCopy (d + offVaultB) (AccountView.keyPtr c5)
    pubkeyCopy (d + offLpMint) (AccountView.keyPtr c6)
    pubkeyCopy (d + offAuth) (AccountView.keyPtr c1)
    return (c10, c2, c4, pA, c1))
  pure ()

end

set_option maxHeartbeats 8000000 in
/-- Opening a pool from 2565 (its first token program found) to its end, against `orest2b`. -/
theorem ophase2b {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 pA len : UInt64}
    (hH : CpiSeesContents s.cpiHandler) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : s.stackSp = 0x200001000) (hag : AgreeFrom inputStart E s)
    (hc0 : InInput a0) (hc1 : InInput c1) (hc2 : InInput c2) (hc3 : InInput c3) (hc4 : InInput c4)
    (hc5 : InInput c5) (hc6 : InInput c6) (hc7 : InInput c7) (hc8 : InInput c8) (hc9 : InInput c9) (hc10 : InInput c10)
    (hprog : InInput prog) (hix : InInput ix)
    (hl1 : (s.readU64 (c1 + 80)).toNat ≤ 10485760) (hl2 : (s.readU64 (c2 + 80)).toNat ≤ 10485760)
    (hl3 : (s.readU64 (c3 + 80)).toNat ≤ 10485760)
    (hg1 : Gap s c1 c2) (hg2 : Gap s c2 c3)
    (r6 : rg 6 = a0) (r7 : rg 7 = c1) (r10 : rg 10 = 0x200002000)
    (s2 : E.readU64 8589942696 = c2) (s3 : E.readU64 8589942736 = c3) (s4 : E.readU64 8589942728 = c4)
    (s5 : E.readU64 8589942720 = c5) (s6 : E.readU64 8589942712 = c6) (s7 : E.readU64 8589942704 = c7)
    (sp : E.readU64 8589942752 = prog) (si : E.readU64 8589942744 = ix)
    (sl : E.readU64 8589942664 = len) (hlen : ¬ len < 4)
    (r8 : rg 8 = c8) (hpA : InInput pA) (hn10 : nextAcc s c9 = c10)
    (sA : E.readU64 8589942672 = pA) (sC : E.readU64 8589942680 = c9) (s8 : E.readU64 8589942688 = 8)
    (h : Halts is ⟨rg, 2565, [f], E⟩ o) :
    Fin f o (orest2b a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 pA s) := by
  unfold orest2b
  have E8' : ∀ c : UInt64, InInput c → E.readU8 c = s.readU8 c := fun c hc => readU8_agree hag hc.1
  have ENext : ∀ c : UInt64, InInput c → nextAcc E c = nextAcc s c := fun c hc => nextAcc_agree hag hc
  have ETok : ∀ c : UInt64, InInput c → tokenProg E c = tokenProg s c := fun c hc => tokenProg_agree hag hc
  sstep [nextCursor_eq, hn10, LeanAmm.tokenProgramAt]
  iterate 1 bstep [r6, r7, r8, r10, sC]
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) nextCursor_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [ENext, r6, r7, r8, r10, hn10, sC] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  obtain ⟨hv1, he1⟩ := hQ1
  rw [hv1] at x1_0
  rw [he1] at h
  iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, E8']
  by_cases hff : s.readU8 c10 = 255
  case pos =>
    sstep [hff, checkTokenOr2022Prog_src]
    iterate 1 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hff, Kit.readU64_writeU64_same]
    obtain ⟨v2, e2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
      call_step (by simp) checkTokenOr2022Prog_does (by simp) trivial h
    simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
    simp (disch := first | decide | assumption) [ETok, tokenProg_w64, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
    obtain ⟨hv2, he2⟩ := hQ2
    rw [hv2] at x2_0; rw [he2] at h
    by_cases htp2 : tokenProg s c10 = true
    case neg =>
      iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, htp2]
      sstep [htp2]
      exact fin_exit (pc := 2755) (by simp) h (by simp [set_apply, code, x2_0, htp2]) (by simp only [after]; agree_tac hag)
    sstep [htp2]
    iterate 4 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, htp2, Kit.readU64_writeU64_same, rdlit64]
    have key := ophase3 (c10 := c10) (pB := c10) hH (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag)
      hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hpA hc10 hprog hix hl1 hl2 hl3 hg1 hg2 (by simp [set_apply, x2_6, x1_6, r6]) (by simp [set_apply, x2_7, x1_7, r7]) (by simp [set_apply, x2_8, x1_8, r8]) (by simp [set_apply, x2_10, x1_10, r10])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s2])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s3])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s4])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s5])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s6])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s7])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sA])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sp])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, si])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sl]) hlen h
    unfold orest3 at key
    sstep_at key
    exact key

  sstep [hff]
  iterate 2 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hff, u8eq8, s8, Kit.readU64_writeU64_same, rdlit64]
  by_cases h8 : s.readU8 c10 = 8
  case pos =>
    sstep [h8]
    iterate 2 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h8]
    have key := ophase3 (c10 := c10) (pB := c8) hH (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag)
      hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hpA hc8 hprog hix hl1 hl2 hl3 hg1 hg2 (by simp [set_apply, x1_6, r6]) (by simp [set_apply, x1_7, r7]) (by simp [set_apply, x1_8, r8]) (by simp [set_apply, x1_10, r10])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s2])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s3])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s4])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s5])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s6])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s7])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sA])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sp])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, si])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sl]) hlen h
    unfold orest3 at key
    sstep_at key
    exact key

  sstep [h8]
  iterate 4 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h8, u8eq9, s8, Kit.readU64_writeU64_same, rdlit64]
  by_cases h9 : s.readU8 c10 = 9
  case neg =>
    iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h9]
    sstep [h9]
    exact fin_exit (pc := 2755) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [h9]
  iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h9, sA, Kit.readU64_writeU64_same, rdlit64]
  have key := ophase3 (c10 := c10) (pB := pA) hH (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag)
    hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hpA hpA hprog hix hl1 hl2 hl3 hg1 hg2 (by simp [set_apply, x1_6, r6]) (by simp [set_apply, x1_7, r7]) (by simp [set_apply, x1_8, r8]) (by simp [set_apply, x1_10, r10])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s2])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s3])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s4])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s5])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s6])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s7])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sA])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sA])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sp])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, si])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sl]) hlen h
  unfold orest3 at key
  sstep_at key
  exact key


section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- Opening a pool, from its first token program (`c8` the token program account). -/
def orest2 (a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 : UInt64) : SolanaM Unit := do
  let _ ← (do
    let progA0 ← AccountView.nextCursor c8
    let progA ← tokenProgramAt progA0 8 c8 8 c8
    let c9 := progA0
    let pA := progA
    let progB0 ← AccountView.nextCursor c9
    let progB ← tokenProgramAt progB0 8 c8 9 pA
    let c10 := progB0
    let pB := progB
    SolanaM.require (← AccountView.isSigner a0) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable a0) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr a0) prog) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen a0) == poolSize) Err.invalidAccountData
    SolanaM.require ((← loadU64 (AccountView.dataPtr a0) offMagic) == 0) Err.accountAlreadyInitialized
    checkSystemProg c7
    checkTokenProg c8
    let bump ← loadU8 ix 1
    let fee ← loadU16 ix 2
    SolanaM.require (fee <= maxFee) Err.invalidArgument
    SolanaM.require (!(← pubkeyEq (AccountView.keyPtr c2) (AccountView.keyPtr c3))) Err.invalidArgument
    SolanaM.require (!(← AccountView.isSigner c1)) Err.invalidArgument
    systemAllocateSigned c7 c1 0 tagAuth (AccountView.keyPtr a0) bump
    let decA ← checkMint c2 pA
    let decB ← checkMint c3 pB
    checkVault c4 c2 pA c1
    checkVault c5 c3 pB c1
    checkLpMint c6 c8 c1
    let d := AccountView.dataPtr a0
    storeU64 d offMagic magic
    storeU8 d offBump bump
    storeU8 d offDecA decA
    storeU8 d offDecB decB
    storeU16 d offFee fee
    pubkeyCopy (d + offMintA) (AccountView.keyPtr c2)
    pubkeyCopy (d + offMintB) (AccountView.keyPtr c3)
    pubkeyCopy (d + offVaultA) (AccountView.keyPtr c4)
    pubkeyCopy (d + offVaultB) (AccountView.keyPtr c5)
    pubkeyCopy (d + offLpMint) (AccountView.keyPtr c6)
    pubkeyCopy (d + offAuth) (AccountView.keyPtr c1)
    return (c10, c2, c4, pA, c1))
  pure ()

end

set_option maxHeartbeats 8000000 in
/-- Opening a pool from 2541 (its accounts through the token program found) to its end, against `orest2`. -/
theorem ophase2 {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 len : UInt64}
    (hH : CpiSeesContents s.cpiHandler) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : s.stackSp = 0x200001000) (hag : AgreeFrom inputStart E s)
    (hc0 : InInput a0) (hc1 : InInput c1) (hc2 : InInput c2) (hc3 : InInput c3) (hc4 : InInput c4)
    (hc5 : InInput c5) (hc6 : InInput c6) (hc7 : InInput c7) (hc8 : InInput c8) (hc9 : InInput c9) (hc10 : InInput c10)
    (hprog : InInput prog) (hix : InInput ix)
    (hl1 : (s.readU64 (c1 + 80)).toNat ≤ 10485760) (hl2 : (s.readU64 (c2 + 80)).toNat ≤ 10485760)
    (hl3 : (s.readU64 (c3 + 80)).toNat ≤ 10485760)
    (hg1 : Gap s c1 c2) (hg2 : Gap s c2 c3)
    (r6 : rg 6 = a0) (r7 : rg 7 = c1) (r10 : rg 10 = 0x200002000)
    (s2 : E.readU64 8589942696 = c2) (s3 : E.readU64 8589942736 = c3) (s4 : E.readU64 8589942728 = c4)
    (s5 : E.readU64 8589942720 = c5) (s6 : E.readU64 8589942712 = c6) (s7 : E.readU64 8589942704 = c7)
    (sp : E.readU64 8589942752 = prog) (si : E.readU64 8589942744 = ix)
    (sl : E.readU64 8589942664 = len) (hlen : ¬ len < 4)
    (hn9 : nextAcc s c8 = c9) (hn10 : nextAcc s c9 = c10) (s8 : E.readU64 8589942776 = c8)
    (h : Halts is ⟨rg, 2541, [f], E⟩ o) :
    Fin f o (orest2 a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 s) := by
  unfold orest2
  have E8' : ∀ c : UInt64, InInput c → E.readU8 c = s.readU8 c := fun c hc => readU8_agree hag hc.1
  have ENext : ∀ c : UInt64, InInput c → nextAcc E c = nextAcc s c := fun c hc => nextAcc_agree hag hc
  have ETok : ∀ c : UInt64, InInput c → tokenProg E c = tokenProg s c := fun c hc => tokenProg_agree hag hc
  have hl4 : len ≥ 4 := by simpa using hlen
  have hl4' : 4 ≤ len := hl4
  sstep [nextCursor_eq, hn9, LeanAmm.tokenProgramAt]
  iterate 5 bstep [r6, r7, r10, s8, sl, hlen, hl4, hl4']
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) nextCursor_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [ENext, nextAcc_w64, r6, r7, r10, hn9, s8, Kit.readU64_writeU64_same, rdlit64] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  obtain ⟨hv1, he1⟩ := hQ1
  rw [hv1] at x1_0
  rw [he1] at h
  iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, E8', rd8_w64', rd8_w64]
  by_cases hff : s.readU8 c9 = 255
  case pos =>
    sstep [hff, checkTokenOr2022Prog_src]
    iterate 1 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hff, Kit.readU64_writeU64_same]
    obtain ⟨v2, e2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
      call_step (by simp) checkTokenOr2022Prog_does (by simp) trivial h
    simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
    simp (disch := first | decide | assumption) [ETok, tokenProg_w64, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
    obtain ⟨hv2, he2⟩ := hQ2
    rw [hv2] at x2_0; rw [he2] at h
    by_cases htp2 : tokenProg s c9 = true
    case neg =>
      iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, htp2]
      sstep [htp2]
      exact fin_exit (pc := 2755) (by simp) h (by simp [set_apply, code, x2_0, htp2]) (by simp only [after]; agree_tac hag)
    sstep [htp2]
    iterate 4 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, htp2, Kit.readU64_writeU64_same, rdlit64]
    have key := ophase2b (c10 := c10) hH (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag)
      hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hprog hix hl1 hl2 hl3 hg1 hg2 (by simp [set_apply, x2_6, x1_6, r6]) (by simp [set_apply, x2_7, x1_7, r7]) (by simp [set_apply, x2_10, x1_10, r10])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s2])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s3])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s4])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s5])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s6])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s7])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sp])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, si])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sl]) hlen (by simp [set_apply, x2_8, x1_8]) hc9 hn10
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64]) h
    unfold orest2b at key
    simp only [LeanAmm.tokenProgramAt, nextCursor_eq, hn10] at key
    sstep_at key
    exact key
  sstep [hff]
  iterate 2 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hff, u8eq8, Kit.readU64_writeU64_same, rdlit64]
  by_cases h8 : s.readU8 c9 = 8
  case neg =>
    iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h8]
    sstep [h8]
    exact fin_exit (pc := 2755) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [h8]
  iterate 2 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h8]
  have key := ophase2b (c10 := c10) hH (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag)
    hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hprog hix hl1 hl2 hl3 hg1 hg2 (by simp [set_apply, x1_6, r6]) (by simp [set_apply, x1_7, r7]) (by simp [set_apply, x1_10, r10])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s2])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s3])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s4])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s5])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s6])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s7])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sp])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, si])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sl]) hlen (by simp [set_apply, x1_8]) hc8 hn10
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64]) h
  unfold orest2b at key
  simp only [LeanAmm.tokenProgramAt, nextCursor_eq, hn10] at key
  sstep_at key
  exact key

end Spec.Amm
