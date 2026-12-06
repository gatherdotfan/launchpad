import AmmSpec.Amm.CurveP3
import AmmSpec.Amm.OpenP2

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

theorem u8eq7 (x : UInt8) : x.toUInt64 = 7 ↔ x = 7 := by
  have := u8_toUInt64_eq x 7 (by decide); simpa using this

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- A curve, from its second token program (its first, `pA`, found; `c8` the cursor after the token program `c7`). -/
def crest2b (a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 pA : UInt64) : SolanaM Unit := do
  let (last, mintA, vaultA, progA, _) ← (do
    let progB0 ← AccountView.nextCursor c8
    let progB ← tokenProgramAt progB0 7 c7 8 pA
    let c9 := progB0
    let pB := progB
    SolanaM.require (← AccountView.isSigner a0) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable a0) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr a0) prog) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen a0) == poolSize) Err.invalidAccountData
    SolanaM.require ((← loadU64 (AccountView.dataPtr a0) offMagic) == 0) Err.accountAlreadyInitialized
    checkSystemProg c6
    checkTokenProg c7
    let bump ← loadU8 ix 1
    let fee ← loadU16 ix 2
    SolanaM.require (fee <= maxFee) Err.invalidArgument
    SolanaM.require (!(← pubkeyEq (AccountView.keyPtr c2) (AccountView.keyPtr c3))) Err.invalidArgument
    SolanaM.require (!(← AccountView.isSigner c1)) Err.invalidArgument
    systemAllocateSigned c6 c1 0 tagAuth (AccountView.keyPtr a0) bump
    let decA ← checkMint c2 pA
    let decB ← checkMint c3 pB
    checkVault c4 c2 pA c1
    checkVault c5 c3 pB c1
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
    pubkeyCopy (d + offAuth) (AccountView.keyPtr c1)
    return (c9, c2, c4, pA, c1))
  let creator ← nextDistinct last
  let creatorA ← nextDistinct creator
  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature
  let virtB ← loadU64 ix 4
  let amountA ← loadU64 ix 12
  SolanaM.require (virtB > 0 && amountA > 0) Err.invalidArgument
  let d := AccountView.dataPtr a0
  let decA ← loadU8 d offDecA
  tokenTransferChecked progA creatorA mintA vaultA creator amountA decA
  storeU64 d offResA amountA
  storeU64 d offVirtB virtB



/-- A curve, from its first token program (`c7` the token program account). -/
def crest2 (a0 prog ix c1 c2 c3 c4 c5 c6 c7 : UInt64) : SolanaM Unit := do
  let (last, mintA, vaultA, progA, _) ← (do
    let progA0 ← AccountView.nextCursor c7
    let progA ← tokenProgramAt progA0 7 c7 7 c7
    let c8 := progA0
    let pA := progA
    let progB0 ← AccountView.nextCursor c8
    let progB ← tokenProgramAt progB0 7 c7 8 pA
    let c9 := progB0
    let pB := progB
    SolanaM.require (← AccountView.isSigner a0) Err.missingRequiredSignature
    SolanaM.require (← AccountView.isWritable a0) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr a0) prog) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen a0) == poolSize) Err.invalidAccountData
    SolanaM.require ((← loadU64 (AccountView.dataPtr a0) offMagic) == 0) Err.accountAlreadyInitialized
    checkSystemProg c6
    checkTokenProg c7
    let bump ← loadU8 ix 1
    let fee ← loadU16 ix 2
    SolanaM.require (fee <= maxFee) Err.invalidArgument
    SolanaM.require (!(← pubkeyEq (AccountView.keyPtr c2) (AccountView.keyPtr c3))) Err.invalidArgument
    SolanaM.require (!(← AccountView.isSigner c1)) Err.invalidArgument
    systemAllocateSigned c6 c1 0 tagAuth (AccountView.keyPtr a0) bump
    let decA ← checkMint c2 pA
    let decB ← checkMint c3 pB
    checkVault c4 c2 pA c1
    checkVault c5 c3 pB c1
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
    pubkeyCopy (d + offAuth) (AccountView.keyPtr c1)
    return (c9, c2, c4, pA, c1))
  let creator ← nextDistinct last
  let creatorA ← nextDistinct creator
  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature
  let virtB ← loadU64 ix 4
  let amountA ← loadU64 ix 12
  SolanaM.require (virtB > 0 && amountA > 0) Err.invalidArgument
  let d := AccountView.dataPtr a0
  let decA ← loadU8 d offDecA
  tokenTransferChecked progA creatorA mintA vaultA creator amountA decA
  storeU64 d offResA amountA
  storeU64 d offVirtB virtB



end

set_option maxHeartbeats 8000000 in
/-- A curve from 684 (its first token program found) to its end, against `crest2b`. -/
theorem cphase2b {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA : UInt64}
    (hH : CpiSeesContents s.cpiHandler) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : s.stackSp = 0x200001000) (hag : AgreeFrom inputStart E s)
    (hc0 : InInput a0) (hc1 : InInput c1) (hc2 : InInput c2) (hc3 : InInput c3) (hc4 : InInput c4)
    (hc5 : InInput c5) (hc6 : InInput c6) (hc7 : InInput c7) (hc8 : InInput c8) (hc9 : InInput c9)
    (hc10 : InInput c10) (hc11 : InInput c11)
    (hprog : InInput prog) (hix : InInput ix)
    (hl1 : (s.readU64 (c1 + 80)).toNat ≤ 10485760) (hl2 : (s.readU64 (c2 + 80)).toNat ≤ 10485760)
    (hl3 : (s.readU64 (c3 + 80)).toNat ≤ 10485760) (hl4 : (s.readU64 (c4 + 80)).toNat ≤ 10485760)
    (hl7 : (s.readU64 (c7 + 80)).toNat ≤ 10485760) (hl8 : (s.readU64 (c8 + 80)).toNat ≤ 10485760)
    (hl9 : (s.readU64 (c9 + 80)).toNat ≤ 10485760) (hl10 : (s.readU64 (c10 + 80)).toNat ≤ 10485760)
    (hl11 : (s.readU64 (c11 + 80)).toNat ≤ 10485760)
    (hg0 : Gap s a0 c1) (hg1 : Gap s c1 c2) (hg2 : Gap s c2 c3) (hg3 : Gap s c3 c4) (hg4 : Gap s c4 c5)
    (hg5 : Gap s c5 c6) (hg6 : Gap s c6 c7)
    (hn8 : nextAcc s c7 = c8) (hn9 : nextAcc s c8 = c9) (hn10 : nextAcc s c9 = c10) (hn11 : nextAcc s c10 = c11)
    (r6 : rg 6 = a0) (r7 : rg 7 = c2) (r9 : rg 9 = c1) (r10 : rg 10 = 0x200002000)
    (s3 : E.readU64 8589942680 = c3) (s4 : E.readU64 8589942704 = c4) (s5 : E.readU64 8589942696 = c5)
    (s6 : E.readU64 8589942688 = c6)
    (sp : E.readU64 8589942720 = prog) (si : E.readU64 8589942712 = ix)
    (r8 : rg 8 = c8) (hpA : InInput pA) (s7 : E.readU64 8589942672 = c7) (sA : E.readU64 8589942664 = pA)
    (h : Halts is ⟨rg, 684, [f], E⟩ o) :
    Fin f o (crest2b a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 pA s) := by
  unfold crest2b
  have E8' : ∀ c : UInt64, InInput c → E.readU8 c = s.readU8 c := fun c hc => readU8_agree hag hc.1
  have ENext : ∀ c : UInt64, InInput c → nextAcc E c = nextAcc s c := fun c hc => nextAcc_agree hag hc
  have ETok : ∀ c : UInt64, InInput c → tokenProg E c = tokenProg s c := fun c hc => tokenProg_agree hag hc
  sstep [nextCursor_eq, hn9, LeanAmm.tokenProgramAt]
  iterate 1 bstep [r6, r7, r8, r9, r10]
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) nextCursor_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [ENext, r6, r7, r8, r9, r10, hn9] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  obtain ⟨hv1, he1⟩ := hQ1
  rw [hv1] at x1_0
  rw [he1] at h
  iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, E8']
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
      exact fin_exit (pc := 898) (by simp) h (by simp [set_apply, code, x2_0, htp2]) (by simp only [after]; agree_tac hag)
    sstep [htp2]
    iterate 4 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, htp2, Kit.readU64_writeU64_same, rdlit64]
    have key := cphase3 (c8 := c8) (c10 := c10) (c11 := c11) (pB := c9) hH (by simp only [writeU64_cpiHandler]; exact hcpi) hsp
      (by agree_tac hag) hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hpA hc9 hprog hix hl1 hl2 hl3 hl4 hl7 hl8 hl9 hl10 hl11
      hg0 hg1 hg2 hg3 hg4 hg5 hg6 hn8 hn9 hn10 hn11 (by simp [set_apply, x2_6, x1_6, r6]) (by simp [set_apply, x2_7, x1_7, r7]) (by simp [set_apply, x2_9, x1_9, r9]) (by simp [set_apply, x2_10, x1_10, r10])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s3])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s4])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s5])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s6])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s7])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sA])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sp])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, si]) h
    unfold crest3 at key
    simp only [LeanAmm.tokenProgramAt, nextCursor_eq, hn9] at key
    sstep_at key
    exact key
  sstep [hff]
  iterate 1 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hff, u8eq7]
  by_cases h7 : s.readU8 c9 = 7
  case pos =>
    sstep [h7]
    iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h7, s7, Kit.readU64_writeU64_same, rdlit64]
    have key := cphase3 (c8 := c8) (c10 := c10) (c11 := c11) (pB := c7) hH (by simp only [writeU64_cpiHandler]; exact hcpi) hsp
      (by agree_tac hag) hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hpA hc7 hprog hix hl1 hl2 hl3 hl4 hl7 hl8 hl9 hl10 hl11
      hg0 hg1 hg2 hg3 hg4 hg5 hg6 hn8 hn9 hn10 hn11 (by simp [set_apply, x1_6, r6]) (by simp [set_apply, x1_7, r7]) (by simp [set_apply, x1_9, r9]) (by simp [set_apply, x1_10, r10])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s3])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s4])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s5])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s6])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s7])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sA])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sp])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, si]) h
    unfold crest3 at key
    simp only [LeanAmm.tokenProgramAt, nextCursor_eq, hn9] at key
    sstep_at key
    exact key
  sstep [h7]
  iterate 1 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h7, u8eq8]
  by_cases h8 : s.readU8 c9 = 8
  case neg =>
    iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h8]
    sstep [h8]
    exact fin_exit (pc := 898) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [h8]
  iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h8, sA, Kit.readU64_writeU64_same, rdlit64]
  have key := cphase3 (c8 := c8) (c10 := c10) (c11 := c11) (pB := pA) hH (by simp only [writeU64_cpiHandler]; exact hcpi) hsp
    (by agree_tac hag) hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hpA hpA hprog hix hl1 hl2 hl3 hl4 hl7 hl8 hl9 hl10 hl11
    hg0 hg1 hg2 hg3 hg4 hg5 hg6 hn8 hn9 hn10 hn11 (by simp [set_apply, x1_6, r6]) (by simp [set_apply, x1_7, r7]) (by simp [set_apply, x1_9, r9]) (by simp [set_apply, x1_10, r10])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s3])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s4])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s5])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s6])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s7])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sA])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sp])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, si]) h
  unfold crest3 at key
  simp only [LeanAmm.tokenProgramAt, nextCursor_eq, hn9] at key
  sstep_at key
  exact key

set_option maxHeartbeats 8000000 in
/-- A curve from 665 (its accounts through the token program found) to its end, against `crest2`. -/
theorem cphase2 {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : UInt64}
    (hH : CpiSeesContents s.cpiHandler) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : s.stackSp = 0x200001000) (hag : AgreeFrom inputStart E s)
    (hc0 : InInput a0) (hc1 : InInput c1) (hc2 : InInput c2) (hc3 : InInput c3) (hc4 : InInput c4)
    (hc5 : InInput c5) (hc6 : InInput c6) (hc7 : InInput c7) (hc8 : InInput c8) (hc9 : InInput c9)
    (hc10 : InInput c10) (hc11 : InInput c11)
    (hprog : InInput prog) (hix : InInput ix)
    (hl1 : (s.readU64 (c1 + 80)).toNat ≤ 10485760) (hl2 : (s.readU64 (c2 + 80)).toNat ≤ 10485760)
    (hl3 : (s.readU64 (c3 + 80)).toNat ≤ 10485760) (hl4 : (s.readU64 (c4 + 80)).toNat ≤ 10485760)
    (hl7 : (s.readU64 (c7 + 80)).toNat ≤ 10485760) (hl8 : (s.readU64 (c8 + 80)).toNat ≤ 10485760)
    (hl9 : (s.readU64 (c9 + 80)).toNat ≤ 10485760) (hl10 : (s.readU64 (c10 + 80)).toNat ≤ 10485760)
    (hl11 : (s.readU64 (c11 + 80)).toNat ≤ 10485760)
    (hg0 : Gap s a0 c1) (hg1 : Gap s c1 c2) (hg2 : Gap s c2 c3) (hg3 : Gap s c3 c4) (hg4 : Gap s c4 c5)
    (hg5 : Gap s c5 c6) (hg6 : Gap s c6 c7)
    (hn8 : nextAcc s c7 = c8) (hn9 : nextAcc s c8 = c9) (hn10 : nextAcc s c9 = c10) (hn11 : nextAcc s c10 = c11)
    (r6 : rg 6 = a0) (r7 : rg 7 = c2) (r9 : rg 9 = c1) (r10 : rg 10 = 0x200002000)
    (s3 : E.readU64 8589942680 = c3) (s4 : E.readU64 8589942704 = c4) (s5 : E.readU64 8589942696 = c5)
    (s6 : E.readU64 8589942688 = c6)
    (sp : E.readU64 8589942720 = prog) (si : E.readU64 8589942712 = ix)
    (s7 : E.readU64 8589942776 = c7)
    (h : Halts is ⟨rg, 665, [f], E⟩ o) :
    Fin f o (crest2 a0 prog ix c1 c2 c3 c4 c5 c6 c7 s) := by
  unfold crest2
  have E8' : ∀ c : UInt64, InInput c → E.readU8 c = s.readU8 c := fun c hc => readU8_agree hag hc.1
  have ENext : ∀ c : UInt64, InInput c → nextAcc E c = nextAcc s c := fun c hc => nextAcc_agree hag hc
  have ETok : ∀ c : UInt64, InInput c → tokenProg E c = tokenProg s c := fun c hc => tokenProg_agree hag hc
  sstep [nextCursor_eq, hn8, LeanAmm.tokenProgramAt]
  iterate 3 bstep [r6, r7, r9, r10, s7]
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) nextCursor_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [ENext, nextAcc_w64, r6, r7, r9, r10, hn8, s7, Kit.readU64_writeU64_same, rdlit64] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  obtain ⟨hv1, he1⟩ := hQ1
  rw [hv1] at x1_0
  rw [he1] at h
  iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, E8', rd8_w64', rd8_w64]
  by_cases hff : s.readU8 c8 = 255
  case pos =>
    sstep [hff, checkTokenOr2022Prog_src]
    iterate 1 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hff, Kit.readU64_writeU64_same]
    obtain ⟨v2, e2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
      call_step (by simp) checkTokenOr2022Prog_does (by simp) trivial h
    simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
    simp (disch := first | decide | assumption) [ETok, tokenProg_w64, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
    obtain ⟨hv2, he2⟩ := hQ2
    rw [hv2] at x2_0; rw [he2] at h
    by_cases htp2 : tokenProg s c8 = true
    case neg =>
      iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, htp2]
      sstep [htp2]
      exact fin_exit (pc := 898) (by simp) h (by simp [set_apply, code, x2_0, htp2]) (by simp only [after]; agree_tac hag)
    sstep [htp2]
    iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, htp2, Kit.readU64_writeU64_same, rdlit64]
    have key := cphase2b (c10 := c10) (c11 := c11) hH (by simp only [writeU64_cpiHandler]; exact hcpi) hsp
      (by agree_tac hag) hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hprog hix hl1 hl2 hl3 hl4 hl7 hl8 hl9 hl10 hl11
      hg0 hg1 hg2 hg3 hg4 hg5 hg6 hn8 hn9 hn10 hn11 (by simp [set_apply, x2_6, x1_6, r6]) (by simp [set_apply, x2_7, x1_7, r7]) (by simp [set_apply, x2_9, x1_9, r9]) (by simp [set_apply, x2_10, x1_10, r10])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s3])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s4])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s5])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s6])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sp])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, si])
      (by simp [set_apply, x2_8, x1_8]) hc8
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
          (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64]) h
    unfold crest2b at key
    simp only [LeanAmm.tokenProgramAt, nextCursor_eq, hn9] at key
    sstep_at key
    exact key
  sstep [hff]
  iterate 1 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hff, u8eq7]
  by_cases h7 : s.readU8 c8 = 7
  case neg =>
    iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h7]
    sstep [h7]
    exact fin_exit (pc := 898) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [h7]
  iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h7, Kit.readU64_writeU64_same, rdlit64]
  have key := cphase2b (c10 := c10) (c11 := c11) hH (by simp only [writeU64_cpiHandler]; exact hcpi) hsp
    (by agree_tac hag) hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hprog hix hl1 hl2 hl3 hl4 hl7 hl8 hl9 hl10 hl11
    hg0 hg1 hg2 hg3 hg4 hg5 hg6 hn8 hn9 hn10 hn11 (by simp [set_apply, x1_6, r6]) (by simp [set_apply, x1_7, r7]) (by simp [set_apply, x1_9, r9]) (by simp [set_apply, x1_10, r10])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s3])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s4])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s5])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s6])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sp])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, si])
    (by simp [set_apply, x1_8]) hc7
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
        (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64]) h
  unfold crest2b at key
  simp only [LeanAmm.tokenProgramAt, nextCursor_eq, hn9] at key
  sstep_at key
  exact key

end Spec.Amm
