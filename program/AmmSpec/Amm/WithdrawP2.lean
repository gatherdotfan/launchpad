import AmmSpec.Amm.WithdrawP3

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- `LeanAmm.withdraw`'s text after its accounts are found and checked (`liquidityAccounts`). -/
def wbody (l : Liquidity) (ixPtr : Ptr) : SolanaM Unit := do
  let shares ← loadU64 ixPtr 1
  let minA ← loadU64 ixPtr 9
  let minB ← loadU64 ixPtr 17
  let d := AccountView.dataPtr l.pool
  -- nor taken out
  SolanaM.require ((← loadU64 d offVirtA) == 0 && (← loadU64 d offVirtB) == 0) Err.invalidArgument
  let resA ← loadU64 d offResA
  let resB ← loadU64 d offResB
  let supply ← loadU64 d offShares
  -- each share paid what it is worth, rounded down (withdrawStep)
  let (outA, outB, newA, newB, newSupply) ← withdrawStep shares resA resB supply minA minB
  let bump ← loadU8 d offBump
  let decA ← loadU8 d offDecA
  let decB ← loadU8 d offDecB
  -- the shares are burnt first, by their holder: no one else's can be
  tokenBurn l.tokenProg l.userLp l.lpMint l.user shares
  tokenTransferCheckedSigned l.progA l.vaultA l.mintA l.userA l.auth outA decA tagAuth (AccountView.keyPtr l.pool) bump
  tokenTransferCheckedSigned l.progB l.vaultB l.mintB l.userB l.auth outB decB tagAuth (AccountView.keyPtr l.pool) bump
  storeU64 d offResA newA
  storeU64 d offResB newB
  storeU64 d offShares newSupply

theorem withdraw_eq (a0 prog ix len : UInt64) :
    LeanAmm.withdraw a0 prog ix len = (do
      SolanaM.require (len >= 25) Err.invalidInstructionData
      let l ← liquidityAccounts a0 prog
      wbody l ix) := rfl

/-- The withdrawal's source after it has found both token programs. -/
def wrest2c (a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB : UInt64) : SolanaM Unit := do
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
  wbody l ix

end

set_option maxHeartbeats 4000000 in
/-- The withdrawal from 1238 (its accounts and token programs found) to its end, against `wrest2c`. -/
theorem wphase2c {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB : UInt64}
    (hH : CpiSeesContents s.cpiHandler) (hL : CpiLensBounded s.cpiHandler) (hcpi : E.cpiHandler = s.cpiHandler)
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
    (r8 : rg 8 = c11) (r9 : rg 9 = c1) (r10 : rg 10 = 0x200002000)
    (s0 : E.readU64 8589942440 = a0) (s1 : E.readU64 8589942488 = ix) (s2 : E.readU64 8589942480 = c2)
    (s3 : E.readU64 8589942552 = c3) (s4 : E.readU64 8589942544 = c4) (s5 : E.readU64 8589942536 = c5)
    (s6 : E.readU64 8589942528 = c6) (s7 : E.readU64 8589942520 = c7) (s8 : E.readU64 8589942512 = c8)
    (s9 : E.readU64 8589942504 = c9) (s10 : E.readU64 8589942496 = c10) (s11 : E.readU64 8589942472 = pA)
    (s12 : E.readU64 8589942464 = pB) (s13 : E.readU64 8589942560 = prog)
    (h : Halts is ⟨rg, 1238, [f], E⟩ o) :
    Fin f o (wrest2c a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB s) := by
  unfold wrest2c
  have E8 : ∀ c k : UInt64, InInput c → k.toNat ≤ 2 ^ 20 → E.readU8 (c + k) = s.readU8 (c + k) := fun c k hc hk =>
    readU8_agree hag (inIn_add hc k hk).1
  have ESpl : ∀ c : UInt64, InInput c → splToken E c = splToken s c := fun c hc => splToken_agree hag hc
  have ERec : ∀ c a off : UInt64, InInput c → InInput a → off.toNat ≤ 256 → recorded E c a off = recorded s c a off :=
    fun c a off hc ha ho => recorded_agree hag hc ha ho
  have EPool : ∀ c q : UInt64, InInput c → InInput q → poolCheck E c q = poolCheck s c q :=
    fun c q hc hq => poolCheck_agree hag hc hq
  sstep [AccountView.isSigner, ABI.accIsSignerOffset]
  iterate 2 bstep [r8, r9, r10, s0, E8]
  by_cases hsig : s.readU8 (a0 + 1) = 0
  case pos =>
    iterate 2 bstep [r8, r9, r10, hsig]
    sstep [hsig]
    exact fin_exit (pc := 1442) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hsig, checkPool_src]
  iterate 3 bstep [r8, r9, r10, s0, s13, hsig]
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) checkPool_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, EPool, r8, r9, r10, s13] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  obtain ⟨rfl, he1⟩ := hQ1
  rw [he1] at h
  by_cases hpc : poolCheck s c1 prog = 0
  case neg =>
    iterate 1 bstep [x1_0, hpc]
    sstep [hpc]
    exact fin_exit (pc := 1444) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x1_0]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hpc, checkTokenProg_src]
  iterate 2 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hpc]
  obtain ⟨v2, e2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
    call_step (by simp) checkTokenProg_does (by simp) trivial h
  simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
  simp (disch := first | decide | assumption) [ESpl, x1_6, x1_7, x1_8, x1_9, x1_10, r8, r9, r10] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
  obtain ⟨rfl, he2⟩ := hQ2
  rw [he2] at h
  by_cases htk : splToken s c11 = true
  case neg =>
    iterate 1 bstep [x2_0, htk]
    sstep [htk]
    exact fin_exit (pc := 1444) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x2_0, htk]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [htk, requireRecorded_src]
  iterate 4 bstep [htk, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13]
  obtain ⟨v3, e3, rg3, hQ3, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, h⟩ :=
    call_step (by simp) requireRecorded_does (by simp) trivial h
  simp only [set_apply] at hQ3 x3_0 x3_6 x3_7 x3_8 x3_9 x3_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, ERec, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13] at hQ3 x3_6 x3_7 x3_8 x3_9 x3_10
  obtain ⟨rfl, he3⟩ := hQ3
  rw [he3] at h
  by_cases hr3 : recorded s c1 c2 176 = true
  case neg =>
    iterate 1 bstep [x3_0, hr3]
    sstep [hr3, LeanAmm.offLpMint]
    exact fin_exit (pc := 1444) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x3_0, hr3]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hr3, requireRecorded_src, LeanAmm.offLpMint]
  iterate 4 bstep [hr3, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13]
  obtain ⟨v4, e4, rg4, hQ4, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, h⟩ :=
    call_step (by simp) requireRecorded_does (by simp) trivial h
  simp only [set_apply] at hQ4 x4_0 x4_6 x4_7 x4_8 x4_9 x4_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, ERec, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13] at hQ4 x4_6 x4_7 x4_8 x4_9 x4_10
  obtain ⟨rfl, he4⟩ := hQ4
  rw [he4] at h
  by_cases hr4 : recorded s c1 c3 16 = true
  case neg =>
    iterate 1 bstep [x4_0, hr4]
    sstep [hr4, LeanAmm.offLpMint]
    exact fin_exit (pc := 1444) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x4_0, hr4]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hr4, requireRecorded_src, LeanAmm.offLpMint]
  iterate 4 bstep [hr4, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13]
  obtain ⟨v5, e5, rg5, hQ5, x5_0, x5_6, x5_7, x5_8, x5_9, x5_10, h⟩ :=
    call_step (by simp) requireRecorded_does (by simp) trivial h
  simp only [set_apply] at hQ5 x5_0 x5_6 x5_7 x5_8 x5_9 x5_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, ERec, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13] at hQ5 x5_6 x5_7 x5_8 x5_9 x5_10
  obtain ⟨rfl, he5⟩ := hQ5
  rw [he5] at h
  by_cases hr5 : recorded s c1 c4 48 = true
  case neg =>
    iterate 1 bstep [x5_0, hr5]
    sstep [hr5, LeanAmm.offLpMint]
    exact fin_exit (pc := 1444) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x5_0, hr5]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hr5, requireRecorded_src, LeanAmm.offLpMint]
  iterate 4 bstep [hr5, x5_0, x5_6, x5_7, x5_8, x5_9, x5_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13]
  obtain ⟨v6, e6, rg6, hQ6, x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, h⟩ :=
    call_step (by simp) requireRecorded_does (by simp) trivial h
  simp only [set_apply] at hQ6 x6_0 x6_6 x6_7 x6_8 x6_9 x6_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, ERec, x5_0, x5_6, x5_7, x5_8, x5_9, x5_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13] at hQ6 x6_6 x6_7 x6_8 x6_9 x6_10
  obtain ⟨rfl, he6⟩ := hQ6
  rw [he6] at h
  by_cases hr6 : recorded s c1 c5 80 = true
  case neg =>
    iterate 1 bstep [x6_0, hr6]
    sstep [hr6, LeanAmm.offLpMint]
    exact fin_exit (pc := 1444) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x6_0, hr6]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hr6, requireRecorded_src, LeanAmm.offLpMint]
  iterate 4 bstep [hr6, x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13]
  obtain ⟨v7, e7, rg7, hQ7, x7_0, x7_6, x7_7, x7_8, x7_9, x7_10, h⟩ :=
    call_step (by simp) requireRecorded_does (by simp) trivial h
  simp only [set_apply] at hQ7 x7_0 x7_6 x7_7 x7_8 x7_9 x7_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, ERec, x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13] at hQ7 x7_6 x7_7 x7_8 x7_9 x7_10
  obtain ⟨rfl, he7⟩ := hQ7
  rw [he7] at h
  by_cases hr7 : recorded s c1 c6 112 = true
  case neg =>
    iterate 1 bstep [x7_0, hr7]
    sstep [hr7, LeanAmm.offLpMint]
    exact fin_exit (pc := 1444) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x7_0, hr7]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hr7, requireRecorded_src, LeanAmm.offLpMint]
  iterate 4 bstep [hr7, x7_0, x7_6, x7_7, x7_8, x7_9, x7_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13]
  obtain ⟨v8, e8, rg8, hQ8, x8_0, x8_6, x8_7, x8_8, x8_9, x8_10, h⟩ :=
    call_step (by simp) requireRecorded_does (by simp) trivial h
  simp only [set_apply] at hQ8 x8_0 x8_6 x8_7 x8_8 x8_9 x8_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, ERec, x7_0, x7_6, x7_7, x7_8, x7_9, x7_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13] at hQ8 x8_6 x8_7 x8_8 x8_9 x8_10
  obtain ⟨rfl, he8⟩ := hQ8
  rw [he8] at h
  by_cases hr8 : recorded s c1 c9 144 = true
  case neg =>
    iterate 3 bstep [x8_0, hr8]
    sstep [hr8, LeanAmm.offLpMint]
    exact fin_exit (pc := 1444) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x8_0, hr8]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hr8, requireRecorded_src, LeanAmm.offLpMint]
  iterate 2 bstep [hr8, x8_0, x8_6, x8_7, x8_8, x8_9, x8_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13]
  have key := wphase3 hH hL hcpi hsp hag hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hpA hpB hix hl0 hl2 hl3
    hl4 hl5 hl6 hl7 hl8 hl9 hl10 hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 (by simp [set_apply, x8_8])
    (by simp [set_apply, x8_9]) (by simp [set_apply, x8_10]) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 h
  unfold wrest3 at key
  unfold wbody
  sstep_at key
  sstep []
  exact key

theorem toU64_eq_eleven (x : UInt8) : x.toUInt64 = 11 ↔ x = 11 := by
  have := u8_toUInt64_eq x 11 (by decide); simpa using this

theorem toU64_eq_twelve (x : UInt8) : x.toUInt64 = 12 ↔ x = 12 := by
  have := u8_toUInt64_eq x 12 (by decide); simpa using this

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- The withdrawal's source after it has found its first token program `pA`, the cursor after it being `c12`. -/
def wrest2b (a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 pA : UInt64) : SolanaM Unit := do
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
  wbody l ix

/-- The withdrawal's source after its eleven accounts. -/
def wrest2 (a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : UInt64) : SolanaM Unit := do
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
  wbody l ix

end

set_option maxHeartbeats 4000000 in
/-- The withdrawal from 1221 (its first token program found) to its end, against `wrest2b`. -/
theorem wphase2b {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 pA : UInt64}
    (hH : CpiSeesContents s.cpiHandler) (hL : CpiLensBounded s.cpiHandler) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : s.stackSp = 0x200001000) (hag : AgreeFrom inputStart E s)
    (hc0 : InInput a0) (hc1 : InInput c1) (hc2 : InInput c2) (hc3 : InInput c3) (hc4 : InInput c4)
    (hc5 : InInput c5) (hc6 : InInput c6) (hc7 : InInput c7) (hc8 : InInput c8) (hc9 : InInput c9)
    (hc10 : InInput c10) (hc11 : InInput c11) (hc12 : InInput c12) (hc13 : InInput c13) (hpA : InInput pA)
    (hix : InInput ix) (hprog : InInput prog) (hn13 : nextAcc s c12 = c13)
    (hl0 : (s.readU64 (a0 + 80)).toNat ≤ 10485760) (hl2 : (s.readU64 (c2 + 80)).toNat ≤ 10485760)
    (hl3 : (s.readU64 (c3 + 80)).toNat ≤ 10485760) (hl4 : (s.readU64 (c4 + 80)).toNat ≤ 10485760)
    (hl5 : (s.readU64 (c5 + 80)).toNat ≤ 10485760) (hl6 : (s.readU64 (c6 + 80)).toNat ≤ 10485760)
    (hl7 : (s.readU64 (c7 + 80)).toNat ≤ 10485760) (hl8 : (s.readU64 (c8 + 80)).toNat ≤ 10485760)
    (hl9 : (s.readU64 (c9 + 80)).toNat ≤ 10485760) (hl10 : (s.readU64 (c10 + 80)).toNat ≤ 10485760)
    (hg0 : Gap s a0 c1) (hg1 : Gap s c1 c2) (hg2 : Gap s c2 c3) (hg3 : Gap s c3 c4) (hg4 : Gap s c4 c5)
    (hg5 : Gap s c5 c6) (hg6 : Gap s c6 c7) (hg7 : Gap s c7 c8) (hg8 : Gap s c8 c9) (hg9 : Gap s c9 c10)
    (r7 : rg 7 = c12) (r8 : rg 8 = c11) (r9 : rg 9 = c1) (r10 : rg 10 = 0x200002000)
    (s0 : E.readU64 8589942440 = a0) (s1 : E.readU64 8589942488 = ix) (s2 : E.readU64 8589942480 = c2)
    (s3 : E.readU64 8589942552 = c3) (s4 : E.readU64 8589942544 = c4) (s5 : E.readU64 8589942536 = c5)
    (s6 : E.readU64 8589942528 = c6) (s7 : E.readU64 8589942520 = c7) (s8 : E.readU64 8589942512 = c8)
    (s9 : E.readU64 8589942504 = c9) (s10 : E.readU64 8589942496 = c10) (s11 : E.readU64 8589942472 = pA)
    (s13 : E.readU64 8589942560 = prog)
    (h : Halts is ⟨rg, 1221, [f], E⟩ o) :
    Fin f o (wrest2b a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 pA s) := by
  unfold wrest2b
  have E8' : ∀ c : UInt64, InInput c → E.readU8 c = s.readU8 c := fun c hc => readU8_agree hag hc.1
  have ENext : ∀ c : UInt64, InInput c → nextAcc E c = nextAcc s c := fun c hc => nextAcc_agree hag hc
  have ETok : ∀ c : UInt64, InInput c → tokenProg E c = tokenProg s c := fun c hc => tokenProg_agree hag hc
  sstep [nextCursor_eq, hn13, LeanAmm.tokenProgramAt]
  iterate 1 bstep [r7, r8, r9, r10]
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) nextCursor_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [ENext, r7, r8, r9, r10, hn13] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  obtain ⟨hv1, he1⟩ := hQ1
  rw [hv1] at x1_0
  rw [he1] at h
  iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, E8']
  by_cases hff : s.readU8 c13 = 255
  case pos =>
    sstep [hff, checkTokenOr2022Prog_src]
    iterate 1 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hff]
    obtain ⟨v2, e2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
      call_step (by simp) checkTokenOr2022Prog_does (by simp) trivial h
    simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
    simp (disch := first | decide | assumption) [ETok, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
    obtain ⟨rfl, he2⟩ := hQ2
    rw [he2] at h
    by_cases htp2 : tokenProg s c13 = true
    case neg =>
      iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, htp2]
      sstep [htp2]
      exact fin_exit (pc := 1444) (by simp) h (by simp [set_apply, code, x2_0, htp2]) (by simp only [after]; agree_tac hag)
    sstep [htp2]
    iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, htp2]
    have key := wphase2c (pB := c13) hH hL (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag) hc0 hc1
      hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hpA hc13 hix hprog hl0 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10
      hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9
      (by simp [set_apply, x2_8, x1_8]) (by simp [set_apply, x2_9, x1_9]) (by simp [set_apply, x2_10, x1_10])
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
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s13]) h
    unfold wrest2c at key
    sstep_at key
    exact key
  sstep [hff]
  bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hff, toU64_eq_eleven]
  by_cases h11 : s.readU8 c13 = 11
  case pos =>
    sstep [h11]
    iterate 2 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h11]
    have key := wphase2c (pB := c11) hH hL (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag) hc0 hc1
      hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hpA hc11 hix hprog hl0 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10
      hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9
      (by simp [set_apply, x1_8]) (by simp [set_apply, x1_9]) (by simp [set_apply, x1_10])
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
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, x1_8, r8])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s13]) h
    unfold wrest2c at key
    sstep_at key
    exact key
  sstep [h11]
  bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h11, toU64_eq_twelve]
  by_cases h12 : s.readU8 c13 = 12
  case neg =>
    iterate 1 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h12]
    sstep [h12]
    exact fin_exit (pc := 1447) (by simp) h (by simp [set_apply, code]) (by simp only [after]; agree_tac hag)
  sstep [h12]
  iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h12, s11]
  have key := wphase2c (pB := pA) hH hL (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag) hc0 hc1
    hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hpA hpA hix hprog hl0 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10
    hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9
    (by simp [set_apply, x1_8]) (by simp [set_apply, x1_9]) (by simp [set_apply, x1_10])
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
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s13]) h
  unfold wrest2c at key
  sstep_at key
  exact key

set_option maxHeartbeats 4000000 in
/-- The withdrawal from 1207 (its eleven accounts found) to its end, against `wrest2`. -/
theorem wphase2 {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : UInt64}
    (hH : CpiSeesContents s.cpiHandler) (hL : CpiLensBounded s.cpiHandler) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : s.stackSp = 0x200001000) (hag : AgreeFrom inputStart E s)
    (hc0 : InInput a0) (hc1 : InInput c1) (hc2 : InInput c2) (hc3 : InInput c3) (hc4 : InInput c4)
    (hc5 : InInput c5) (hc6 : InInput c6) (hc7 : InInput c7) (hc8 : InInput c8) (hc9 : InInput c9)
    (hc10 : InInput c10) (hc11 : InInput c11) (hc12 : InInput c12) (hc13 : InInput c13)
    (hix : InInput ix) (hprog : InInput prog) (hn12 : nextAcc s c11 = c12) (hn13 : nextAcc s c12 = c13)
    (hl0 : (s.readU64 (a0 + 80)).toNat ≤ 10485760) (hl2 : (s.readU64 (c2 + 80)).toNat ≤ 10485760)
    (hl3 : (s.readU64 (c3 + 80)).toNat ≤ 10485760) (hl4 : (s.readU64 (c4 + 80)).toNat ≤ 10485760)
    (hl5 : (s.readU64 (c5 + 80)).toNat ≤ 10485760) (hl6 : (s.readU64 (c6 + 80)).toNat ≤ 10485760)
    (hl7 : (s.readU64 (c7 + 80)).toNat ≤ 10485760) (hl8 : (s.readU64 (c8 + 80)).toNat ≤ 10485760)
    (hl9 : (s.readU64 (c9 + 80)).toNat ≤ 10485760) (hl10 : (s.readU64 (c10 + 80)).toNat ≤ 10485760)
    (hg0 : Gap s a0 c1) (hg1 : Gap s c1 c2) (hg2 : Gap s c2 c3) (hg3 : Gap s c3 c4) (hg4 : Gap s c4 c5)
    (hg5 : Gap s c5 c6) (hg6 : Gap s c6 c7) (hg7 : Gap s c7 c8) (hg8 : Gap s c8 c9) (hg9 : Gap s c9 c10)
    (r9 : rg 9 = c1) (r10 : rg 10 = 0x200002000)
    (s0 : E.readU64 8589942440 = a0) (s1 : E.readU64 8589942488 = ix) (s2 : E.readU64 8589942480 = c2)
    (s3 : E.readU64 8589942552 = c3) (s4 : E.readU64 8589942544 = c4) (s5 : E.readU64 8589942536 = c5)
    (s6 : E.readU64 8589942528 = c6) (s7 : E.readU64 8589942520 = c7) (s8 : E.readU64 8589942512 = c8)
    (s9 : E.readU64 8589942504 = c9) (s10 : E.readU64 8589942496 = c10) (s11 : E.readU64 8589942776 = c11)
    (s13 : E.readU64 8589942560 = prog)
    (h : Halts is ⟨rg, 1207, [f], E⟩ o) :
    Fin f o (wrest2 a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 s) := by
  unfold wrest2
  have E8' : ∀ c : UInt64, InInput c → E.readU8 c = s.readU8 c := fun c hc => readU8_agree hag hc.1
  have ENext : ∀ c : UInt64, InInput c → nextAcc E c = nextAcc s c := fun c hc => nextAcc_agree hag hc
  have ETok : ∀ c : UInt64, InInput c → tokenProg E c = tokenProg s c := fun c hc => tokenProg_agree hag hc
  sstep [nextCursor_eq, hn12, LeanAmm.tokenProgramAt]
  iterate 2 bstep [r9, r10, s11]
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) nextCursor_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [ENext, r9, r10, hn12, s11] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  obtain ⟨hv1, he1⟩ := hQ1
  rw [hv1] at x1_0
  rw [he1] at h
  iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, E8']
  by_cases hff : s.readU8 c12 = 255
  case pos =>
    sstep [hff, checkTokenOr2022Prog_src]
    iterate 1 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hff]
    obtain ⟨v2, e2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
      call_step (by simp) checkTokenOr2022Prog_does (by simp) trivial h
    simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
    simp (disch := first | decide | assumption) [ETok, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
    obtain ⟨rfl, he2⟩ := hQ2
    rw [he2] at h
    by_cases htp : tokenProg s c12 = true
    case neg =>
      iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, htp]
      sstep [htp]
      exact fin_exit (pc := 1444) (by simp) h (by simp [set_apply, code, x2_0, htp]) (by simp only [after]; agree_tac hag)
    sstep [htp]
    iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, htp]
    have key := wphase2b (pA := c12) (c13 := c13) hH hL (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag)
      hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc12 hix hprog hn13 hl0 hl2 hl3 hl4 hl5 hl6 hl7 hl8
      hl9 hl10 hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9
      (by simp [set_apply, x2_7, x1_7]) (by simp [set_apply, x2_8, x1_8]) (by simp [set_apply, x2_9, x1_9])
      (by simp [set_apply, x2_10, x1_10])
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
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
      (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s13]) h
    unfold wrest2b LeanAmm.tokenProgramAt at key
    sstep_at key
    exact key
  sstep [hff]
  bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hff, toU64_eq_eleven]
  by_cases h11 : s.readU8 c12 = 11
  case neg =>
    iterate 1 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h11]
    sstep [h11]
    exact fin_exit (pc := 1447) (by simp) h (by simp [set_apply, code]) (by simp only [after]; agree_tac hag)
  sstep [h11]
  iterate 2 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h11]
  have key := wphase2b (pA := c11) (c13 := c13) hH hL (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag)
    hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc11 hix hprog hn13 hl0 hl2 hl3 hl4 hl5 hl6 hl7 hl8
    hl9 hl10 hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9
    (by simp [set_apply, x1_7]) (by simp [set_apply, x1_8]) (by simp [set_apply, x1_9])
    (by simp [set_apply, x1_10])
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
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, x1_8])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s13]) h
  unfold wrest2b LeanAmm.tokenProgramAt at key
  sstep_at key
  exact key

end Spec.Amm
