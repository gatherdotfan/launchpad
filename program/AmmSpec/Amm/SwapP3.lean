import AmmSpec.Amm.SwapP4

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- The swap's source after it has found its second token program `progOut` (`LeanAmm.swap`'s text from there). -/
def rest2 (a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 progOut : UInt64) : SolanaM Unit := do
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
  -- the fee stays in the pool (swapStep)
  let (out, _, _) ← swapStep effIn effOut amountIn minOut fee
  -- and pays out only what it really holds
  SolanaM.require (out < resOut) Err.insufficientFunds
  let newIn ← checkedAdd64 resIn amountIn
  tokenTransferChecked c9 c7 c3 c5 a0 amountIn decIn
  tokenTransferCheckedSigned progOut c6 c4 c8 c2 out decOut tagAuth (AccountView.keyPtr c1) bump
  storeU64 d (if aToB then offResA else offResB) newIn
  storeU64 d (if aToB then offResB else offResA) (resOut - out)

end

/-- The swap from 1545 (its accounts and token programs found, the frame holding them) to its end, against
`rest2`. -/
theorem phase3 {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 po : UInt64}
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
    (hprog : InInput prog) (hix : InInput ix)
    (r9 : rg 9 = c1) (r10 : rg 10 = 0x200002000)
    (s0 : E.readU64 8589942544 = a0) (s1 : E.readU64 8589942632 = prog) (s2 : E.readU64 8589942568 = ix)
    (s3 : E.readU64 8589942624 = c2) (s4 : E.readU64 8589942576 = c3) (s5 : E.readU64 8589942616 = c4)
    (s6 : E.readU64 8589942608 = c5) (s7 : E.readU64 8589942600 = c6) (s8 : E.readU64 8589942592 = c7)
    (s9 : E.readU64 8589942584 = c8) (s10 : E.readU64 8589942552 = c9) (s11 : E.readU64 8589942560 = po)
    (h : Halts is ⟨rg, 1545, [f], E⟩ o) : Fin f o (rest2 a0 prog ix c1 c2 c3 c4 c5 c6 c7 c8 c9 po s) := by
  unfold rest2
  have E8 : ∀ c k : UInt64, InInput c → k.toNat ≤ 2 ^ 20 → E.readU8 (c + k) = s.readU8 (c + k) := fun c k hc hk =>
    readU8_agree hag (inIn_add hc k hk).1
  have E8' : ∀ c : UInt64, InInput c → E.readU8 c = s.readU8 c := fun c hc => readU8_agree hag hc.1
  have E64 : ∀ c k : UInt64, InInput c → k.toNat ≤ 2 ^ 20 → E.readU64 (c + k) = s.readU64 (c + k) := fun c k hc hk =>
    readU64_agree hag (inIn_add hc k hk).1 (by have := inIn_add hc k hk; omega)
  have E16 : ∀ c k : UInt64, InInput c → k.toNat ≤ 2 ^ 20 → E.readU16 (c + k) = s.readU16 (c + k) := fun c k hc hk =>
    readU16_agree hag (inIn_add hc k hk).1 (by have := inIn_add hc k hk; omega)
  have E8x : ∀ c k j : UInt64, InInput c → k.toNat ≤ 2 ^ 19 → j.toNat ≤ 2 ^ 19 →
      E.readU8 (c + k + j) = s.readU8 (c + k + j) := fun c k j hc hk hj =>
    readU8_agree hag (inIn_add2 hc k j hk hj).1
  have E16x : ∀ c k j : UInt64, InInput c → k.toNat ≤ 2 ^ 19 → j.toNat ≤ 2 ^ 19 →
      E.readU16 (c + k + j) = s.readU16 (c + k + j) := fun c k j hc hk hj =>
    readU16_agree hag (inIn_add2 hc k j hk hj).1 (by have := inIn_add2 hc k j hk hj; omega)
  have E64x : ∀ c k j : UInt64, InInput c → k.toNat ≤ 2 ^ 19 → j.toNat ≤ 2 ^ 19 →
      E.readU64 (c + k + j) = s.readU64 (c + k + j) := fun c k j hc hk hj =>
    readU64_agree hag (inIn_add2 hc k j hk hj).1 (by have := inIn_add2 hc k j hk hj; omega)
  have ENext : ∀ c : UInt64, InInput c → nextAcc E c = nextAcc s c := fun c hc => nextAcc_agree hag hc
  have ETok : ∀ c : UInt64, InInput c → tokenProg E c = tokenProg s c := fun c hc => tokenProg_agree hag hc
  have ERec : ∀ c a off : UInt64, InInput c → InInput a → off.toNat ≤ 256 → recorded E c a off = recorded s c a off :=
    fun c a off hc ha ho => recorded_agree hag hc ha ho
  have EPool : ∀ c q : UInt64, InInput c → InInput q → poolCheck E c q = poolCheck s c q :=
    fun c q hc hq => poolCheck_agree hag hc hq
  have comm : ∀ x : UInt64, x + (c1 + 88) = c1 + 88 + x := fun x => UInt64.add_comm _ _
  sstep [AccountView.isSigner, ABI.accIsSignerOffset]
  iterate 3 bstep [r9, r10, s0, E8]
  by_cases hsig : s.readU8 (a0 + 1) = 0
  case pos =>
    iterate 1 bstep [r9, r10, hsig]
    sstep [hsig]
    exact fin_exit (pc := 1788) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hsig, checkPool_src]
  iterate 2 bstep [r9, r10, s0, s1, hsig]
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) checkPool_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption | (apply ite_toNat_le <;> decide)) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, recorded_w64, poolCheck_w64, tokenProg_w64, ENext, E8', E8, ETok, ERec, EPool, E64, E16, r9, r10, s0, s1, jumpTaken, ite_one_zero_ne] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  obtain ⟨rfl, he1⟩ := hQ1
  rw [he1] at h
  by_cases hpc : poolCheck s c1 prog = 0
  case neg =>
    iterate 1 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hpc]
    sstep [hpc]
    exact fin_exit (pc := 1790) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x1_0]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hpc, requireRecorded_src]
  iterate 4 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, hpc]
  obtain ⟨v2, e2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
    call_step (by simp) requireRecorded_does (by simp) trivial h
  simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
  simp (disch := first | decide | assumption | (apply ite_toNat_le <;> decide)) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, recorded_w64, poolCheck_w64, tokenProg_w64, ENext, E8', E8, ETok, ERec, EPool, E64, E16, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, jumpTaken, ite_one_zero_ne] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
  obtain ⟨rfl, he2⟩ := hQ2
  rw [he2] at h
  by_cases hr2 : recorded s c1 c2 176 = true
  case neg =>
    iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, hr2]
    sstep [hr2]
    exact fin_exit (pc := 1790) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x2_0, hr2]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hr2]
  iterate 10 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, E8, E64, hr2]
  generalize hdir : s.readU8 (ix + 1) = dir at *
  generalize hamt : s.readU64 (ix + 2) = amountIn at *
  generalize hmin : s.readU64 (ix + 10) = minOut at *
  iterate 2 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, hr2]
  by_cases ham : amountIn = 0
  case pos =>
    iterate 1 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, ham]
    sstep [ham]
    exact fin_exit (pc := 1785) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, ham]
  by_cases hd1 : 1 < dir
  case pos =>
    iterate 1 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, hd1]
    have : ¬ dir ≤ 1 := by simpa using hd1
    sstep [this]
    exact fin_exit (pc := 1785) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  have ha' : 0 < amountIn := by
    rw [UInt64.lt_iff_toNat_lt]; have : amountIn.toNat ≠ 0 := fun e => ham (UInt64.toNat_inj.mp (by simpa using e))
    simp; omega
  have hd' : dir ≤ 1 := by simpa using hd1
  sstep [ha', hd', requireRecorded_src]
  iterate 2 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, hd1]
  replace h := sel1 Built.lean_amm_1571 Built.lean_amm_1572 Built.lean_amm_1573 Built.lean_amm_1574 h
  replace h := sel2 Built.lean_amm_1575 Built.lean_amm_1576 Built.lean_amm_1577 Built.lean_amm_1578 h
  iterate 2 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, jumpTaken, ite_one_zero_ne]
  obtain ⟨v3, e3, rg3, hQ3, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, h⟩ :=
    call_step (by simp) requireRecorded_does (by simp) trivial h
  simp only [set_apply] at hQ3 x3_0 x3_6 x3_7 x3_8 x3_9 x3_10
  simp (disch := first | decide | assumption | (apply ite_toNat_le <;> decide)) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, recorded_w64, poolCheck_w64, tokenProg_w64, ENext, E8', E8, ETok, ERec, EPool, E64, E16, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, jumpTaken, ite_one_zero_ne] at hQ3 x3_6 x3_7 x3_8 x3_9 x3_10
  obtain ⟨rfl, he3⟩ := hQ3
  rw [he3] at h
  by_cases hr3 : recorded s c1 c3 (if dir = 0 then 16 else 48) = true
  case neg =>
    iterate 3 bstep [x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, hr3]
    sstep [hr3]
    exact fin_exit (pc := 1790) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x3_0, hr3]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hr3, requireRecorded_src]
  iterate 2 bstep [x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, hr3]
  replace h := sel2 Built.lean_amm_1584 Built.lean_amm_1585 Built.lean_amm_1586 Built.lean_amm_1587 h
  iterate 2 bstep [x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, jumpTaken, ite_one_zero_ne]
  obtain ⟨v4, e4, rg4, hQ4, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, h⟩ :=
    call_step (by simp) requireRecorded_does (by simp) trivial h
  simp only [set_apply] at hQ4 x4_0 x4_6 x4_7 x4_8 x4_9 x4_10
  simp (disch := first | decide | assumption | (apply ite_toNat_le <;> decide)) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, recorded_w64, poolCheck_w64, tokenProg_w64, ENext, E8', E8, ETok, ERec, EPool, E64, E16, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, jumpTaken, ite_one_zero_ne] at hQ4 x4_6 x4_7 x4_8 x4_9 x4_10
  obtain ⟨rfl, he4⟩ := hQ4
  rw [he4] at h
  by_cases hr4 : recorded s c1 c4 (if dir = 0 then 48 else 16) = true
  case neg =>
    iterate 3 bstep [x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, hr4]
    sstep [hr4]
    exact fin_exit (pc := 1790) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x4_0, hr4]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hr4, requireRecorded_src]
  iterate 2 bstep [x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, hr4]
  replace h := sel2 Built.lean_amm_1593 Built.lean_amm_1594 Built.lean_amm_1595 Built.lean_amm_1596 h
  iterate 2 bstep [x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, jumpTaken, ite_one_zero_ne]
  obtain ⟨v5, e5, rg5, hQ5, x5_0, x5_6, x5_7, x5_8, x5_9, x5_10, h⟩ :=
    call_step (by simp) requireRecorded_does (by simp) trivial h
  simp only [set_apply] at hQ5 x5_0 x5_6 x5_7 x5_8 x5_9 x5_10
  simp (disch := first | decide | assumption | (apply ite_toNat_le <;> decide)) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, recorded_w64, poolCheck_w64, tokenProg_w64, ENext, E8', E8, ETok, ERec, EPool, E64, E16, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, jumpTaken, ite_one_zero_ne] at hQ5 x5_6 x5_7 x5_8 x5_9 x5_10
  obtain ⟨rfl, he5⟩ := hQ5
  rw [he5] at h
  by_cases hr5 : recorded s c1 c5 (if dir = 0 then 80 else 112) = true
  case neg =>
    iterate 3 bstep [x5_0, x5_6, x5_7, x5_8, x5_9, x5_10, hr5]
    sstep [hr5]
    exact fin_exit (pc := 1790) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x5_0, hr5]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hr5, requireRecorded_src]
  iterate 2 bstep [x5_0, x5_6, x5_7, x5_8, x5_9, x5_10, hr5]
  replace h := sel2 Built.lean_amm_1602 Built.lean_amm_1603 Built.lean_amm_1604 Built.lean_amm_1605 h
  iterate 2 bstep [x5_0, x5_6, x5_7, x5_8, x5_9, x5_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, jumpTaken, ite_one_zero_ne]
  obtain ⟨v6, e6, rg6, hQ6, x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, h⟩ :=
    call_step (by simp) requireRecorded_does (by simp) trivial h
  simp only [set_apply] at hQ6 x6_0 x6_6 x6_7 x6_8 x6_9 x6_10
  simp (disch := first | decide | assumption | (apply ite_toNat_le <;> decide)) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, recorded_w64, poolCheck_w64, tokenProg_w64, ENext, E8', E8, ETok, ERec, EPool, E64, E16, x5_0, x5_6, x5_7, x5_8, x5_9, x5_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, jumpTaken, ite_one_zero_ne] at hQ6 x6_6 x6_7 x6_8 x6_9 x6_10
  obtain ⟨rfl, he6⟩ := hQ6
  rw [he6] at h
  by_cases hr6 : recorded s c1 c6 (if dir = 0 then 112 else 80) = true
  case neg =>
    iterate 3 bstep [x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, hr6]
    sstep [hr6]
    exact fin_exit (pc := 1790) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x6_0, hr6]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  sstep [hr6, requireRecorded_src]
  iterate 2 bstep [x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, hr6]
  replace h := sel2 Built.lean_amm_1611 Built.lean_amm_1612 Built.lean_amm_1613 Built.lean_amm_1614 h
  iterate 5 bstep [x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, comm, E64x, E8x, E16x]
  replace h := sel2 Built.lean_amm_1620 Built.lean_amm_1621 Built.lean_amm_1622 Built.lean_amm_1623 h
  iterate 5 bstep [x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, comm, E64x, E8x, E16x]
  replace h := sel2 Built.lean_amm_1629 Built.lean_amm_1630 Built.lean_amm_1631 Built.lean_amm_1632 h
  iterate 3 bstep [x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, comm, E64x, E8x, E16x]
  replace h := sel2 Built.lean_amm_1636 Built.lean_amm_1637 Built.lean_amm_1638 Built.lean_amm_1639 h
  iterate 3 bstep [x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, comm, E64x, E8x, E16x]
  iterate 3 bstep [x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, comm, E64x, E8x, E16x]
  replace h := sel2 Built.lean_amm_1646 Built.lean_amm_1647 Built.lean_amm_1648 Built.lean_amm_1649 h
  iterate 2 bstep [x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, comm, E64x, E8x, E16x]
  replace h := sel2 Built.lean_amm_1652 Built.lean_amm_1653 Built.lean_amm_1654 Built.lean_amm_1655 h
  iterate 2 bstep [x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, comm, E64x, E8x, E16x]
  generalize hresIn : s.readU64 (c1 + 88 + if dir = 0 then 208 else 216) = resIn at *
  generalize hresOut : s.readU64 (c1 + 88 + if dir = 0 then 216 else 208) = resOut at *
  generalize hdecIn : s.readU8 (c1 + 88 + if dir = 0 then 9 else 10) = decIn at *
  generalize hdecOut : s.readU8 (c1 + 88 + if dir = 0 then 10 else 9) = decOut at *
  generalize hfee : s.readU16 (c1 + 88 + 12) = fee at *
  generalize hbump : s.readU8 (c1 + 88 + 8) = bump at *
  generalize hvirtIn : s.readU64 (c1 + 88 + if dir = 0 then 232 else 240) = virtIn at *
  generalize hvirtOut : s.readU64 (c1 + 88 + if dir = 0 then 240 else 232) = virtOut at *
  have key := phase4 (dir := dir) (amountIn := amountIn) (minOut := minOut) (resIn := resIn) (resOut := resOut)
    (decIn := decIn) (decOut := decOut) (fee := fee) (bump := bump) (virtIn := virtIn) (virtOut := virtOut)
    hH (by simp only [writeU64_cpiHandler]; exact hcpi) hsp (by agree_tac hag) hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9
    hpo hl0 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7
    (by simp [set_apply]) (by simp [set_apply]) (by simp [set_apply]) (by simp [set_apply, x6_0, x6_6, x6_7, x6_8, x6_9, x6_10])
    (by simp [set_apply, x6_0, x6_6, x6_7, x6_8, x6_9, x6_10])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11])
    h
  unfold rest3 at key
  sstep_at key
  exact key

end Spec.Amm
