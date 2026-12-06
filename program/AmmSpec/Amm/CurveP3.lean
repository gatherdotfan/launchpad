import AmmSpec.Amm.CurveP4

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

def crest3 (a0 prog ix c1 c2 c3 c4 c5 c6 c7 c9 pA pB : UInt64) : SolanaM Unit := do
  let (last, mintA, vaultA, progA, _) ← (do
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
/-- A curve from 706 (its accounts and token programs found) to its end, against `crest3`. -/
theorem cphase3 {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB : UInt64}
    (hH : CpiSeesContents s.cpiHandler) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : s.stackSp = 0x200001000) (hag : AgreeFrom inputStart E s)
    (hc0 : InInput a0) (hc1 : InInput c1) (hc2 : InInput c2) (hc3 : InInput c3) (hc4 : InInput c4)
    (hc5 : InInput c5) (hc6 : InInput c6) (hc7 : InInput c7) (hc8 : InInput c8) (hc9 : InInput c9)
    (hc10 : InInput c10) (hc11 : InInput c11) (hpA : InInput pA) (hpB : InInput pB)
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
    (s6 : E.readU64 8589942688 = c6) (s7 : E.readU64 8589942672 = c7) (sA : E.readU64 8589942664 = pA)
    (sB : E.readU64 8589942656 = pB) (s9 : E.readU64 8589942648 = c9)
    (sp : E.readU64 8589942720 = prog) (si : E.readU64 8589942712 = ix)
    (h : Halts is ⟨rg, 706, [f], E⟩ o) :
    Fin f o (crest3 a0 prog ix c1 c2 c3 c4 c5 c6 c7 c9 pA pB s) := by
  unfold crest3
  have E8 : ∀ c k : UInt64, InInput c → k.toNat ≤ 2 ^ 20 → E.readU8 (c + k) = s.readU8 (c + k) := fun c k hc hk =>
    readU8_agree hag (inIn_add hc k hk).1
  have E16 : ∀ c k : UInt64, InInput c → k.toNat ≤ 2 ^ 20 → E.readU16 (c + k) = s.readU16 (c + k) := fun c k hc hk =>
    readU16_agree hag (inIn_add hc k hk).1 (by have := inIn_add hc k hk; omega)
  have E64 : ∀ c k : UInt64, InInput c → k.toNat ≤ 2 ^ 20 → E.readU64 (c + k) = s.readU64 (c + k) := fun c k hc hk =>
    readU64_agree hag (inIn_add hc k hk).1 (by have := inIn_add hc k hk; omega)
  have EKey : ∀ p q : UInt64, (inputStart.toNat ≤ p.toNat ∧ p.toNat + 2 ^ 20 ≤ 2 ^ 64) →
      (inputStart.toNat ≤ q.toNat ∧ q.toNat + 2 ^ 20 ≤ 2 ^ 64) → keyEq E p q = keyEq s p q :=
    fun p q hp hq => keyEq_agree hag hp hq
  have ESys : sysProgKey E c6 = sysProgKey s c6 := sysProgKey_agree hag hc6
  have ESpl : splToken E c7 = splToken s c7 := splToken_agree hag hc7
  have k0 := inIn_add hc0 40 (by decide)
  have kp : inputStart.toNat ≤ prog.toNat ∧ prog.toNat + 2 ^ 20 ≤ 2 ^ 64 := by
    have := inIn_add hprog 0 (by decide); simpa using this
  have k2 := inIn_add hc2 8 (by decide); have k3 := inIn_add hc3 8 (by decide)
  sstep [AccountView.isSigner, AccountView.isWritable, ABI.accIsSignerOffset, ABI.accIsWritableOffset]
  iterate 1 bstep [r6, r7, r9, r10, E8]
  by_cases hsg : s.readU8 (a0 + 1) = 0
  case pos =>
    iterate 2 bstep [hsg]
    sstep [hsg]
    exact fin_exit (pc := 896) (by simp) h (by simp [set_apply, code]) (by simp only [after]; exact hag)
  bstep [hsg]
  sstep [hsg]
  iterate 1 bstep [r6, r7, r9, r10, E8]
  by_cases hwr : s.readU8 (a0 + 2) = 0
  case pos =>
    iterate 4 bstep [hwr]
    sstep [hwr]
    exact fin_exit (pc := 898) (by simp) h (by simp [set_apply, code]) (by simp only [after]; exact hag)
  sstep [hwr, AccountView.ownerPtr, ABI.accOwnerOffset, pubkeyEq_src]
  iterate 4 bstep [hwr, r6, r7, r9, r10, sp]
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ := call_step (by simp) pubkeyEq_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [r6, r7, r9, r10, sp, EKey _ _ k0 kp] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  obtain ⟨hv1, he1⟩ := hQ1
  rw [hv1] at x1_0; rw [he1] at h
  by_cases ho : keyEq s (a0 + 40) prog = true
  case neg =>
    iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, ho]
    sstep [ho]
    exact fin_exit (pc := 893) (by simp) h (by simp [set_apply, code]) (by simp only [after]; exact hag)
  sstep [ho, AccountView.dataLen, AccountView.dataPtr, ABI.accDataLenOffset, ABI.accDataOffset, UInt64.add_zero,
    LeanAmm.offMagic, LeanAmm.poolSize]
  iterate 3 bstep [ho, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, E64]
  by_cases hln : s.readU64 (a0 + 80) = 256
  case neg =>
    iterate 4 bstep [hln]
    sstep [hln]
    exact fin_exit (pc := 898) (by simp) h (by simp [set_apply, code]) (by simp only [after]; exact hag)
  iterate 4 bstep [hln, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, E64]
  by_cases hmg : s.readU64 (a0 + 88) = 0
  case neg =>
    iterate 2 bstep [hmg]
    sstep [hln, hmg]
    exact fin_exit (pc := 890) (by simp) h (by simp [set_apply, code]) (by simp only [after]; exact hag)
  sstep [hln, hmg, checkSystemProg_src]
  iterate 2 bstep [hmg, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, s6]
  obtain ⟨v2, e2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ := call_step (by simp) checkSystemProg_does (by simp) trivial h
  simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
  simp (disch := first | decide | assumption) [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, s6, ESys] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
  obtain ⟨hv2, he2⟩ := hQ2
  rw [hv2] at x2_0; rw [he2] at h
  by_cases hsy : sysProgKey s c6 = true
  case neg =>
    iterate 1 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, hsy]
    sstep [hsy]
    exact fin_exit (pc := 898) (by simp) h (by simp [set_apply, code, x2_0, hsy]) (by simp only [after]; exact hag)
  sstep [hsy, checkTokenProg_src]
  iterate 2 bstep [hsy, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, s7]
  obtain ⟨v3, e3, rg3, hQ3, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, h⟩ := call_step (by simp) checkTokenProg_does (by simp) trivial h
  simp only [set_apply] at hQ3 x3_0 x3_6 x3_7 x3_8 x3_9 x3_10
  simp (disch := first | decide | assumption) [x2_6, x2_7, x2_8, x2_9, x2_10, s7, ESpl] at hQ3 x3_6 x3_7 x3_8 x3_9 x3_10
  obtain ⟨hv3, he3⟩ := hQ3
  rw [hv3] at x3_0; rw [he3] at h
  by_cases htk : splToken s c7 = true
  case neg =>
    iterate 3 bstep [x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, htk]
    sstep [htk]
    exact fin_exit (pc := 898) (by simp) h (by simp [set_apply, code, x3_0, htk]) (by simp only [after]; exact hag)
  sstep [htk, LeanAmm.maxFee]
  iterate 8 bstep [htk, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, si, E8, E16]
  generalize hbp : s.readU8 (ix + 1) = bump at *
  generalize hfe : s.readU16 (ix + 2) = fee at *
  by_cases hf : fee ≤ 1000
  case neg =>
    iterate 4 bstep [hf]
    sstep [hf]
    exact fin_exit (pc := 898) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hf, pubkeyEq_src, AccountView.keyPtr, ABI.accKeyOffset]
  iterate 9 bstep [hf, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, s3]
  have hagE4 := (show AgreeFrom inputStart _ s by agree_tac hag : AgreeFrom inputStart (((((E.writeU64 8589942720
    bump.toUInt64).writeU64 8589942672 fee.toUInt64).writeU64 8589942640 (c2 + 8)).writeU64 8589942632 (c3 + 8))) s)
  obtain ⟨v4, e4, rg4, hQ4, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, h⟩ := call_step (by simp) pubkeyEq_does (by simp) trivial h
  simp only [set_apply] at hQ4 x4_0 x4_6 x4_7 x4_8 x4_9 x4_10
  simp (disch := first | decide | assumption) [x3_6, x3_7, x3_8, x3_9, x3_10, Kit.readU64_writeU64_same, rdlit64, s3,
    keyEq_agree hagE4 k2 k3] at hQ4 x4_6 x4_7 x4_8 x4_9 x4_10
  obtain ⟨hv4, he4⟩ := hQ4
  rw [hv4] at x4_0; rw [he4] at h
  by_cases hmm : keyEq s (c2 + 8) (c3 + 8) = true
  case pos =>
    iterate 5 bstep [x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, hmm]
    sstep [hmm]
    exact fin_exit (pc := 898) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hmm, AccountView.isSigner, ABI.accIsSignerOffset]
  iterate 3 bstep [hmm, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, E8]
  by_cases hs1 : s.readU8 (c1 + 1) = 0
  case neg =>
    iterate 4 bstep [hs1]
    sstep [hs1]
    exact fin_exit (pc := 898) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hs1]
  iterate 1 bstep [hs1]
  have key := cphase4 (c7 := c7) (c8 := c8) (c10 := c10) (c11 := c11) (bump := bump) (fee := fee) hH
    (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag)
    hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hpA hpB hix hl1 hl2 hl3 hl4 hl7 hl8 hl9 hl10 hl11
    hg0 hg1 hg2 hg3 hg4 hg5 hg6 hn8 hn9 hn10 hn11
    (by simp [set_apply, x4_6, x3_6, x2_6, x1_6, r6]) (by simp [set_apply, x4_7, x3_7, x2_7, x1_7, r7])
    (by simp [set_apply, x4_8, x3_8, x2_8, x1_8])
    (by simp [set_apply, x4_9, x3_9, x2_9, x1_9, r9]) (by simp [set_apply, x4_10, x3_10, x2_10, x1_10, r10])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s3])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s4])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s5])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s6])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sA])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sB])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s9])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, si]) h
  unfold crest4 at key
  sstep_at key
  exact key

end Spec.Amm
