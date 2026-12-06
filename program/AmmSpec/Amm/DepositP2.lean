import AmmSpec.Amm.DepositP3

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- `LeanAmm.deposit`'s text after its accounts are found and checked (`liquidityAccounts`). -/
def dbody (l : Liquidity) (ixPtr : Ptr) : SolanaM Unit := do
  let maxA ← loadU64 ixPtr 1
  let maxB ← loadU64 ixPtr 9
  let minShares ← loadU64 ixPtr 17
  SolanaM.require (maxA > 0 && maxB > 0) Err.invalidArgument
  let d := AccountView.dataPtr l.pool
  -- a curve's liquidity is its for good: none is added
  SolanaM.require ((← loadU64 d offVirtA) == 0 && (← loadU64 d offVirtB) == 0) Err.invalidArgument
  let resA ← loadU64 d offResA
  let resB ← loadU64 d offResB
  let supply ← loadU64 d offShares
  let bump ← loadU8 d offBump
  let decA ← loadU8 d offDecA
  let decB ← loadU8 d offDecB
  if supply == 0 then
    -- the mints again: with the vaults still empty, one with a close authority could have been closed
    -- and made again, with other extensions, since the pool opened (never after: no reserve empties)
    SolanaM.require ((← checkMint l.mintA l.progA) == decA && (← checkMint l.mintB l.progB) == decB) Err.invalidAccountData
    -- the first deposit sets the price; 1,000 of its shares stay with the pool
    let shares := firstShares maxA maxB
    SolanaM.require (shares > locked) Err.invalidArgument
    SolanaM.require (shares - locked >= minShares) Err.invalidArgument
    tokenTransferChecked l.progA l.userA l.mintA l.vaultA l.user maxA decA
    tokenTransferChecked l.progB l.userB l.mintB l.vaultB l.user maxB decB
    tokenMintToSigned l.tokenProg l.lpMint l.userLp l.auth (shares - locked) tagAuth (AccountView.keyPtr l.pool) bump
    storeU64 d offResA maxA
    storeU64 d offResB maxB
    storeU64 d offShares shares
  else
    -- as many shares as the scarcer side pays for, each paid for rounded up (depositStep)
    let (shares, payA, payB, newA, newB, newSupply) ← depositStep maxA maxB resA resB supply minShares
    tokenTransferChecked l.progA l.userA l.mintA l.vaultA l.user payA decA
    tokenTransferChecked l.progB l.userB l.mintB l.vaultB l.user payB decB
    tokenMintToSigned l.tokenProg l.lpMint l.userLp l.auth shares tagAuth (AccountView.keyPtr l.pool) bump
    storeU64 d offResA newA
    storeU64 d offResB newB
    storeU64 d offShares newSupply

theorem deposit_eq (a0 prog ix len : UInt64) :
    LeanAmm.deposit a0 prog ix len = (do
      SolanaM.require (len >= 25) Err.invalidInstructionData
      let l ← liquidityAccounts a0 prog
      dbody l ix) := rfl

/-- The deposit's source after it has found both token programs. -/
def drest2c (a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB : UInt64) : SolanaM Unit := do
  let l ← (do
    SolanaM.require (← AccountView.isSigner a0) Err.missingRequiredSignature
    checkPool c1 prog
    checkTokenProg c11
    requireRecorded c1 c2 offAuth
    requireRecorded c1 c3 offMintA
    requireRecorded c1 c4 offMintB
    requireRecorded c1 c5 offVaultA
    requireRecorded c1 c6 offVaultB
    requireRecorded c1 c9 offLpMint
    return (⟨a0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, pA, pB⟩ : Liquidity))
  dbody l ix

end

set_option maxHeartbeats 4000000 in
/-- The deposit from 2087 (its accounts and token programs found) to its end, against `drest2c`. -/
theorem dphase2c {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB : UInt64}
    (hH : CpiSeesContents s.cpiHandler) (hK : CpiKeepsLens s.cpiHandler) (htA : tokenProg s pA = true ∨ pA = c11) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : s.stackSp = 0x200001000) (hag : AgreeFrom inputStart E s)
    (hc0 : InInput a0) (hc1 : InInput c1) (hc2 : InInput c2) (hc3 : InInput c3) (hc4 : InInput c4)
    (hc5 : InInput c5) (hc6 : InInput c6) (hc7 : InInput c7) (hc8 : InInput c8) (hc9 : InInput c9)
    (hc10 : InInput c10) (hc11 : InInput c11) (hpA : InInput pA) (hpB : InInput pB) (hix : InInput ix)
    (hprog : InInput prog)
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
    (s9 : E.readU64 8589942552 = c9) (s10 : E.readU64 8589942544 = c10) (s11 : E.readU64 8589942520 = pA)
    (s12 : E.readU64 8589942528 = pB) (s13 : E.readU64 8589942608 = prog) (s14 : E.readU64 8589942504 = c11)
    (h : Halts is ⟨rg, 2087, [f], E⟩ o) :
    Fin f o (drest2c a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB s) := by
  unfold drest2c
  have E8 : ∀ c k : UInt64, InInput c → k.toNat ≤ 2 ^ 20 → E.readU8 (c + k) = s.readU8 (c + k) := fun c k hc hk =>
    readU8_agree hag (inIn_add hc k hk).1
  have ESpl : ∀ c : UInt64, InInput c → splToken E c = splToken s c := fun c hc => splToken_agree hag hc
  have ERec : ∀ c a off : UInt64, InInput c → InInput a → off.toNat ≤ 256 → recorded E c a off = recorded s c a off :=
    fun c a off hc ha ho => recorded_agree hag hc ha ho
  have EPool : ∀ c q : UInt64, InInput c → InInput q → poolCheck E c q = poolCheck s c q :=
    fun c q hc hq => poolCheck_agree hag hc hq
  sstep [AccountView.isSigner, ABI.accIsSignerOffset]
  iterate 2 bstep [r9, r10, s0, E8]
  by_cases hsig : s.readU8 (a0 + 1) = 0
  case pos =>
    iterate 2 bstep [r9, r10, hsig]
    sstep [hsig]
    exact fin_exit (pc := 2456) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hsig, checkPool_src]
  iterate 3 bstep [r9, r10, s0, s13, hsig]
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) checkPool_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, EPool, r9, r10, s13] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  obtain ⟨rfl, he1⟩ := hQ1
  rw [he1] at h
  by_cases hpc : poolCheck s c1 prog = 0
  case neg =>
    iterate 1 bstep [x1_0, hpc]
    sstep [hpc]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x1_0]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hpc, checkTokenProg_src]
  iterate 2 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hpc, s14]
  obtain ⟨v2, e2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
    call_step (by simp) checkTokenProg_does (by simp) trivial h
  simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
  simp (disch := first | decide | assumption) [ESpl, x1_6, x1_7, x1_8, x1_9, x1_10, r9, r10, s14] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
  obtain ⟨rfl, he2⟩ := hQ2
  rw [he2] at h
  by_cases htk : splToken s c11 = true
  case neg =>
    iterate 1 bstep [x2_0, htk]
    sstep [htk]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x2_0, htk]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  have htA' : tokenProg s pA = true := htA.elim id fun e => e ▸ tokenProg_of_spl htk
  sstep [htk, requireRecorded_src]
  iterate 4 bstep [htk, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14]
  obtain ⟨v3, e3, rg3, hQ3, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, h⟩ :=
    call_step (by simp) requireRecorded_does (by simp) trivial h
  simp only [set_apply] at hQ3 x3_0 x3_6 x3_7 x3_8 x3_9 x3_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, ERec, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14] at hQ3 x3_6 x3_7 x3_8 x3_9 x3_10
  obtain ⟨rfl, he3⟩ := hQ3
  rw [he3] at h
  by_cases hr3 : recorded s c1 c2 176 = true
  case neg =>
    iterate 1 bstep [x3_0, hr3]
    sstep [hr3, LeanAmm.offLpMint]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x3_0, hr3]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hr3, requireRecorded_src, LeanAmm.offLpMint]
  iterate 4 bstep [hr3, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14]
  obtain ⟨v4, e4, rg4, hQ4, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, h⟩ :=
    call_step (by simp) requireRecorded_does (by simp) trivial h
  simp only [set_apply] at hQ4 x4_0 x4_6 x4_7 x4_8 x4_9 x4_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, ERec, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14] at hQ4 x4_6 x4_7 x4_8 x4_9 x4_10
  obtain ⟨rfl, he4⟩ := hQ4
  rw [he4] at h
  by_cases hr4 : recorded s c1 c3 16 = true
  case neg =>
    iterate 1 bstep [x4_0, hr4]
    sstep [hr4, LeanAmm.offLpMint]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x4_0, hr4]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hr4, requireRecorded_src, LeanAmm.offLpMint]
  iterate 4 bstep [hr4, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14]
  obtain ⟨v5, e5, rg5, hQ5, x5_0, x5_6, x5_7, x5_8, x5_9, x5_10, h⟩ :=
    call_step (by simp) requireRecorded_does (by simp) trivial h
  simp only [set_apply] at hQ5 x5_0 x5_6 x5_7 x5_8 x5_9 x5_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, ERec, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14] at hQ5 x5_6 x5_7 x5_8 x5_9 x5_10
  obtain ⟨rfl, he5⟩ := hQ5
  rw [he5] at h
  by_cases hr5 : recorded s c1 c4 48 = true
  case neg =>
    iterate 1 bstep [x5_0, hr5]
    sstep [hr5, LeanAmm.offLpMint]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x5_0, hr5]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hr5, requireRecorded_src, LeanAmm.offLpMint]
  iterate 4 bstep [hr5, x5_0, x5_6, x5_7, x5_8, x5_9, x5_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14]
  obtain ⟨v6, e6, rg6, hQ6, x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, h⟩ :=
    call_step (by simp) requireRecorded_does (by simp) trivial h
  simp only [set_apply] at hQ6 x6_0 x6_6 x6_7 x6_8 x6_9 x6_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, ERec, x5_0, x5_6, x5_7, x5_8, x5_9, x5_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14] at hQ6 x6_6 x6_7 x6_8 x6_9 x6_10
  obtain ⟨rfl, he6⟩ := hQ6
  rw [he6] at h
  by_cases hr6 : recorded s c1 c5 80 = true
  case neg =>
    iterate 1 bstep [x6_0, hr6]
    sstep [hr6, LeanAmm.offLpMint]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x6_0, hr6]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hr6, requireRecorded_src, LeanAmm.offLpMint]
  iterate 4 bstep [hr6, x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14]
  obtain ⟨v7, e7, rg7, hQ7, x7_0, x7_6, x7_7, x7_8, x7_9, x7_10, h⟩ :=
    call_step (by simp) requireRecorded_does (by simp) trivial h
  simp only [set_apply] at hQ7 x7_0 x7_6 x7_7 x7_8 x7_9 x7_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, ERec, x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14] at hQ7 x7_6 x7_7 x7_8 x7_9 x7_10
  obtain ⟨rfl, he7⟩ := hQ7
  rw [he7] at h
  by_cases hr7 : recorded s c1 c6 112 = true
  case neg =>
    iterate 1 bstep [x7_0, hr7]
    sstep [hr7, LeanAmm.offLpMint]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x7_0, hr7]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hr7, requireRecorded_src, LeanAmm.offLpMint]
  iterate 4 bstep [hr7, x7_0, x7_6, x7_7, x7_8, x7_9, x7_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14]
  obtain ⟨v8, e8, rg8, hQ8, x8_0, x8_6, x8_7, x8_8, x8_9, x8_10, h⟩ :=
    call_step (by simp) requireRecorded_does (by simp) trivial h
  simp only [set_apply] at hQ8 x8_0 x8_6 x8_7 x8_8 x8_9 x8_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, ERec, x7_0, x7_6, x7_7, x7_8, x7_9, x7_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14] at hQ8 x8_6 x8_7 x8_8 x8_9 x8_10
  obtain ⟨rfl, he8⟩ := hQ8
  rw [he8] at h
  by_cases hr8 : recorded s c1 c9 144 = true
  case neg =>
    iterate 3 bstep [x8_0, hr8]
    sstep [hr8, LeanAmm.offLpMint]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x8_0, hr8]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hr8, requireRecorded_src, LeanAmm.offLpMint]
  iterate 2 bstep [hr8, x8_0, x8_6, x8_7, x8_8, x8_9, x8_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14]
  have key := dphase3 hH hK htA' hcpi hsp hag hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hpA hpB hl0 hl2 hl3
    hl4 hl5 hl6 hl7 hl8 hl9 hl10 hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 hix
    (by simp [set_apply, x8_9]) (by simp [set_apply, x8_10]) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s14 s11 s12 h
  unfold drest3 at key
  unfold dbody
  sstep_at key
  sstep []
  exact key

