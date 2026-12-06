import AmmSpec.Amm.CurveP5
import AmmSpec.Amm.CurveLemmas

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- A curve's source from its `Allocate` (`LeanAmm.openCurve`'s text from there, `openCore`'s with no LP mint). -/
def crest4 (a0 ix c1 c2 c3 c4 c5 c6 c9 pA pB : UInt64) (bump : UInt8) (fee : UInt16) : SolanaM Unit := do
  let (last, mintA, vaultA, progA, _) ← (do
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
/-- A curve from 764 (its checks before the `Allocate` passed) to its end, against `crest4`. -/
theorem cphase4 {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 ix c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB : UInt64} {bump : UInt8} {fee : UInt16}
    (hH : CpiSeesContents s.cpiHandler) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : s.stackSp = 0x200001000) (hag : AgreeFrom inputStart E s)
    (hc0 : InInput a0) (hc1 : InInput c1) (hc2 : InInput c2) (hc3 : InInput c3) (hc4 : InInput c4)
    (hc5 : InInput c5) (hc6 : InInput c6) (hc7 : InInput c7) (hc8 : InInput c8) (hc9 : InInput c9)
    (hc10 : InInput c10) (hc11 : InInput c11) (hpA : InInput pA) (hpB : InInput pB) (hix : InInput ix)
    (hl1 : (s.readU64 (c1 + 80)).toNat ≤ 10485760) (hl2 : (s.readU64 (c2 + 80)).toNat ≤ 10485760)
    (hl3 : (s.readU64 (c3 + 80)).toNat ≤ 10485760) (hl4 : (s.readU64 (c4 + 80)).toNat ≤ 10485760)
    (hl7 : (s.readU64 (c7 + 80)).toNat ≤ 10485760) (hl8 : (s.readU64 (c8 + 80)).toNat ≤ 10485760)
    (hl9 : (s.readU64 (c9 + 80)).toNat ≤ 10485760) (hl10 : (s.readU64 (c10 + 80)).toNat ≤ 10485760)
    (hl11 : (s.readU64 (c11 + 80)).toNat ≤ 10485760)
    (hg0 : Gap s a0 c1) (hg1 : Gap s c1 c2) (hg2 : Gap s c2 c3) (hg3 : Gap s c3 c4) (hg4 : Gap s c4 c5)
    (hg5 : Gap s c5 c6) (hg6 : Gap s c6 c7)
    (hn8 : nextAcc s c7 = c8) (hn9 : nextAcc s c8 = c9) (hn10 : nextAcc s c9 = c10) (hn11 : nextAcc s c10 = c11)
    (r6 : rg 6 = a0) (r7 : rg 7 = c2) (r8 : rg 8 = a0 + 88) (r9 : rg 9 = c1) (r10 : rg 10 = 0x200002000)
    (s3 : E.readU64 8589942680 = c3) (s4 : E.readU64 8589942704 = c4) (s5 : E.readU64 8589942696 = c5)
    (s6 : E.readU64 8589942688 = c6) (sA : E.readU64 8589942664 = pA) (sB : E.readU64 8589942656 = pB)
    (sb : E.readU64 8589942720 = bump.toUInt64) (sf : E.readU64 8589942672 = fee.toUInt64)
    (s2k : E.readU64 8589942640 = c2 + 8) (s3k : E.readU64 8589942632 = c3 + 8)
    (s9 : E.readU64 8589942648 = c9) (si : E.readU64 8589942712 = ix)
    (h : Halts is ⟨rg, 764, [f], E⟩ o) :
    Fin f o (crest4 a0 ix c1 c2 c3 c4 c5 c6 c9 pA pB bump fee s) := by
  unfold crest4
  have hin := inputStart.toNat_lt
  have hinN : inputStart.toNat = 17179869184 := rfl
  have hspN : s.stackSp.toNat = 8589938688 := by rw [hsp]; rfl
  have hk0 : inputStart.toNat ≤ (a0 + 8).toNat ∧ (a0 + 8).toNat + 32 < 2 ^ 64 := by
    have := inIn_add hc0 8 (by decide); omega
  sstep [AccountView.keyPtr, ABI.accKeyOffset]
  iterate 13 bstep [r6, r7, r8, r9, r10, s3, s4, s5, s6, sA, sB, sb, sf, s2k, s3k, s9, si]
  obtain ⟨env1, ⟨rgR, e0, e6, e7, e8, e9, e10, h⟩, hagT, hetaT, hfrT⟩ :=
    alloc_refines _ _ _ _ s _ (a0 + 8) bump (by simp) hH (by simp only [writeU64_cpiHandler]; exact hcpi)
      (by agree_tac hag) (by simpa [set_apply] using hc6) (by simpa [set_apply] using hc1)
      (by simpa [set_apply] using hl1) hk0.1 hk0.2
      (by simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64])
      (by simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64])
      (by simp [set_apply]) (by simp [set_apply, inputStart]) (by simp [set_apply]) (by omega) (by omega) h
  simp only [set_apply] at e0 e6 e7 e8 e9 e10 hagT hfrT
  simp at e0 e6 e7 e8 e9 e10 hagT hfrT
  rcases alloc_cases c6 c1 0 LeanAmm.tagAuth (a0 + 8) bump s with ⟨⟨hok, hk⟩ | ⟨herr, hkne⟩, hcA, hspA⟩
  case inr =>
    rw [herr]
    iterate 3 bstep [e0, e6, e7, e8, e9, e10, hkne]
    exact fin_exit (pc := 898) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, e0]) (by simp only [after]; exact hagT)
  rw [hok]
  simp only [andThen_ok]
  have hl2T := alloc_keep_len (sys := c6) (space := 0) (tag := LeanAmm.tagAuth) (key := a0 + 8) (bump := bump)
    (by omega) (by omega) hc2 hc1 hl1 (fun a h1 _ => away_lt hg1 h1)
  have hl3T := alloc_keep_len (sys := c6) (space := 0) (tag := LeanAmm.tagAuth) (key := a0 + 8) (bump := bump)
    (by omega) (by omega) hc3 hc1 hl1 (fun a h1 _ => away_lt (Gap.trans hg1 hg2) h1)
  generalize hT1 : after (CPI.systemAllocateSigned c6 c1 0 LeanAmm.tagAuth (a0 + 8) bump s) = T1 at *
  have u : ∀ (A v : UInt64), A.toNat + 8 + 384 ≤ 8589946880 → A.toNat + 8 ≤ 8589942760 → E.readU64 A = v →
      env1.readU64 A = v := by
    intro A v h1 h2 he; rw [fr_rd hfrT A h1]
    simp (disch := first | decide | addr_omega) only [rdlit64]; exact he
  have u9 := u _ _ (by decide) (by decide) s9; have u3 := u _ _ (by decide) (by decide) s3
  have u4 := u _ _ (by decide) (by decide) s4; have u5 := u _ _ (by decide) (by decide) s5
  have u6 := u _ _ (by decide) (by decide) s6; have uA := u _ _ (by decide) (by decide) sA
  have uB := u _ _ (by decide) (by decide) sB; have ub := u _ _ (by decide) (by decide) sb
  have uf := u _ _ (by decide) (by decide) sf; have u2k := u _ _ (by decide) (by decide) s2k
  have u3k := u _ _ (by decide) (by decide) s3k; have ui := u _ _ (by decide) (by decide) si
  clear u
  sstep [checkMint_src, mintCode_agree hagT hc2 hpA (by rw [hl2T]; exact hl2)]
  iterate 6 bstep [hk, e0, e6, e7, e8, e9, e10, u9, u3, u4, u5, u6, uA, uB, ub, uf, u2k, u3k, ui]
  -- the two mints
  obtain ⟨v1, E1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) checkMint_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [e6, e7, e8, e9, e10, u9, u3, u4, u5, u6, uA, uB, ub, uf, u2k, u3k, ui, mintCode_agree hagT hc2 hpA (by rw [hl2T]; exact hl2),
    readU8_agree hagT (inIn_add hc2 132 (by decide)).1] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  obtain ⟨hv1, he1⟩ := hQ1
  rw [hv1] at x1_0
  by_cases hm1 : mintCode T1 c2 pA = 0
  case neg =>
    simp only [hm1, ite_false] at he1; rw [he1] at h
    iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hm1]
    sstep [hm1]
    exact fin_exit (pc := 898) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x1_0, hm1]) (by simp only [after, fail_apply, andThen_err]; exact hagT)
  simp only [hm1, ite_true] at he1; rw [he1] at h
  have hag1 : AgreeFrom inputStart (env1.writeU64 8589942776 (T1.readU8 (c2 + 132)).toUInt64) T1 := by agree_tac hagT
  sstep [hm1, checkMint_src, mintCode_agree hag1 hc3 hpB (by rw [hl3T]; exact hl3)]
  iterate 8 bstep [hm1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, Kit.readU64_writeU64_same, rdlit64, u9, u3, u4, u5, u6, uA, uB, ub, uf, u2k, u3k, ui]
  have hag1' : AgreeFrom inputStart ((env1.writeU64 8589942776 (T1.readU8 (c2 + 132)).toUInt64).writeU64 8589942688
      (T1.readU8 (c2 + 132)).toUInt64) T1 := by agree_tac hagT
  obtain ⟨v2, E2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
    call_step (by simp) checkMint_does (by simp) trivial h
  simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
  simp (disch := first | decide | assumption) [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, Kit.readU64_writeU64_same, rdlit64, u9, u3, u4, u5, u6, uA, uB, ub, uf, u2k, u3k, ui,
    mintCode_agree hag1' hc3 hpB (by rw [hl3T]; exact hl3),
    readU8_agree hag1' (inIn_add hc3 132 (by decide)).1] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
  obtain ⟨hv2, he2⟩ := hQ2
  rw [hv2] at x2_0
  by_cases hm2 : mintCode T1 c3 pB = 0
  case neg =>
    simp only [hm2, ite_false] at he2; rw [he2] at h
    iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, hm2]
    sstep [hm2]
    exact fin_exit (pc := 898) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x2_0, hm2]) (by simp only [after, fail_apply, andThen_err]; exact hag1')
  simp only [hm2, ite_true] at he2; rw [he2] at h
  iterate 4 bstep [hm2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, Kit.readU64_writeU64_same, rdlit64]
  gen_env_as h E3 hE3
  have hag3 : AgreeFrom inputStart E3 T1 := by rw [← hE3]; agree_tac hagT
  have rd3 : ∀ (A v : UInt64), (A.toNat + 8 ≤ 8589942624 ∨ (8589942632 ≤ A.toNat ∧ A.toNat + 8 ≤ 8589942688) ∨
      (8589942696 ≤ A.toNat ∧ A.toNat + 8 ≤ 8589942776)) → env1.readU64 A = v → E3.readU64 A = v := by
    intro A v h1 he; rw [← hE3]; simp (disch := first | decide | addr_omega) only [rdlit64]; exact he
  have w9 := rd3 _ _ (by decide) u9; have w3 := rd3 _ _ (by decide) u3; have w4 := rd3 _ _ (by decide) u4
  have w5 := rd3 _ _ (by decide) u5; have wA := rd3 _ _ (by decide) uA
  have wB := rd3 _ _ (by decide) uB; have wb := rd3 _ _ (by decide) ub; have wf := rd3 _ _ (by decide) uf
  have w2k := rd3 _ _ (by decide) u2k; have w3k := rd3 _ _ (by decide) u3k; have wi := rd3 _ _ (by decide) ui
  have wdA : E3.readU64 8589942688 = (T1.readU8 (c2 + 132)).toUInt64 := by
    rw [← hE3]; simp (disch := decide) only [rdlit64, Kit.readU64_writeU64_same]
  have wdB : E3.readU64 8589942624 = (T1.readU8 (c3 + 132)).toUInt64 := by
    rw [← hE3]; simp (disch := decide) only [rdlit64, Kit.readU64_writeU64_same]
  have hE3c : E3.cpiHandler = s.cpiHandler := by
    rw [← hE3]; simp only [writeU64_cpiHandler]; rw [← hetaT]; exact hcpi
  clear rd3 hE3
  sstep [hm2, checkVault_src, vaultCode_agree hag3 hc4 hc2 hpA hc1, beq_self_eq_true, Bool.and_self]
  iterate 4 bstep [hm2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, w9, w3, w4, w5, wA, wB, wb, wf, w2k, w3k, wi, wdA, wdB]
  -- the vaults and the LP mint
  obtain ⟨v3, e3, rg3, hQ3, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, h⟩ := call_step (by simp) checkVault_does (by simp) trivial h
  simp only [set_apply] at hQ3 x3_0 x3_6 x3_7 x3_8 x3_9 x3_10
  simp (disch := first | decide | assumption) [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, w9, w3, w4, w5, wA, wB, wb, wf, w2k, w3k, wi, wdA, wdB, vaultCode_agree hag3 hc4 hc2 hpA hc1] at hQ3 x3_6 x3_7 x3_8 x3_9 x3_10
  obtain ⟨hv3, he3⟩ := hQ3
  rw [hv3] at x3_0; rw [he3] at h
  by_cases hq3 : vaultCode T1 c4 c2 pA c1 = 0
  case neg =>
    iterate 1 bstep [x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, hq3]
    sstep [hq3]
    exact fin_exit (pc := 898) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x3_0, hq3]) (by simp only [after, fail_apply, andThen_err]; exact hag3)
  sstep [hq3, checkVault_src, vaultCode_agree hag3 hc5 hc3 hpB hc1]
  iterate 5 bstep [hq3, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, w9, w3, w4, w5, wA, wB, wb, wf, w2k, w3k, wi, wdA, wdB]
  obtain ⟨v4, e4, rg4, hQ4, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, h⟩ := call_step (by simp) checkVault_does (by simp) trivial h
  simp only [set_apply] at hQ4 x4_0 x4_6 x4_7 x4_8 x4_9 x4_10
  simp (disch := first | decide | assumption) [x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, w9, w3, w4, w5, wA, wB, wb, wf, w2k, w3k, wi, wdA, wdB, vaultCode_agree hag3 hc5 hc3 hpB hc1] at hQ4 x4_6 x4_7 x4_8 x4_9 x4_10
  obtain ⟨hv4, he4⟩ := hQ4
  rw [hv4] at x4_0; rw [he4] at h
  by_cases hq4 : vaultCode T1 c5 c3 pB c1 = 0
  case neg =>
    iterate 3 bstep [x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, hq4]
    sstep [hq4]
    exact fin_exit (pc := 898) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x4_0, hq4]) (by simp only [after, fail_apply, andThen_err]; exact hag3)
  sstep [hq4]
  have t8 : ∀ x : UInt8, x.toUInt64.toUInt8 = x := fun x => by simp
  have t16 : ∀ x : UInt16, x.toUInt64.toUInt16 = x := fun x => by simp
  sstep [storeU64, storeU8, storeU16, rawStoreU64, rawStoreU8, rawStoreU16, pubkeyCopy_src, UInt64.add_assoc,
    UInt64.reduceAdd, UInt64.add_zero, LeanAmm.offMagic]
  iterate 15 bstep [hq4, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, w9, w3, w4, w5, wA, wB, wb, wf, w2k, w3k, wi, wdA, wdB, t8, t16, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in]
  obtain ⟨k1, ek1, rk1, ⟨-, hk1⟩, y1_0, y1_6, y1_7, y1_8, y1_9, y1_10, h⟩ := call_step (by simp) pubkeyCopy_does (by simp) trivial h
  simp only [set_apply] at hk1 y1_6 y1_7 y1_8 y1_9 y1_10; simp (disch := first | decide | assumption) [x4_6, x4_7, x4_8, x4_9, x4_10, w9, w3, w4, w5, wA, wB, wb, wf, w2k, w3k, wi, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in, UInt64.add_assoc, UInt64.reduceAdd] at hk1 y1_6 y1_7 y1_8 y1_9 y1_10
  rw [hk1] at h
  iterate 3 bstep [y1_6, y1_7, y1_8, y1_9, y1_10, w9, w3, w4, w5, wA, wB, wb, wf, w2k, w3k, wi, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in]
  obtain ⟨k2, ek2, rk2, ⟨-, hk2⟩, y2_0, y2_6, y2_7, y2_8, y2_9, y2_10, h⟩ := call_step (by simp) pubkeyCopy_does (by simp) trivial h
  simp only [set_apply] at hk2 y2_6 y2_7 y2_8 y2_9 y2_10; simp (disch := first | decide | assumption) [y1_6, y1_7, y1_8, y1_9, y1_10, w9, w3, w4, w5, wA, wB, wb, wf, w2k, w3k, wi, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in, UInt64.add_assoc, UInt64.reduceAdd] at hk2 y2_6 y2_7 y2_8 y2_9 y2_10
  rw [hk2] at h
  iterate 4 bstep [y2_6, y2_7, y2_8, y2_9, y2_10, w9, w3, w4, w5, wA, wB, wb, wf, w2k, w3k, wi, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in]
  obtain ⟨k3, ek3, rk3, ⟨-, hk3⟩, y3_0, y3_6, y3_7, y3_8, y3_9, y3_10, h⟩ := call_step (by simp) pubkeyCopy_does (by simp) trivial h
  simp only [set_apply] at hk3 y3_6 y3_7 y3_8 y3_9 y3_10; simp (disch := first | decide | assumption) [y2_6, y2_7, y2_8, y2_9, y2_10, w9, w3, w4, w5, wA, wB, wb, wf, w2k, w3k, wi, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in, UInt64.add_assoc, UInt64.reduceAdd] at hk3 y3_6 y3_7 y3_8 y3_9 y3_10
  rw [hk3] at h
  iterate 4 bstep [y3_6, y3_7, y3_8, y3_9, y3_10, w9, w3, w4, w5, wA, wB, wb, wf, w2k, w3k, wi, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in]
  obtain ⟨k4, ek4, rk4, ⟨-, hk4⟩, y4_0, y4_6, y4_7, y4_8, y4_9, y4_10, h⟩ := call_step (by simp) pubkeyCopy_does (by simp) trivial h
  simp only [set_apply] at hk4 y4_6 y4_7 y4_8 y4_9 y4_10; simp (disch := first | decide | assumption) [y3_6, y3_7, y3_8, y3_9, y3_10, w9, w3, w4, w5, wA, wB, wb, wf, w2k, w3k, wi, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in, UInt64.add_assoc, UInt64.reduceAdd] at hk4 y4_6 y4_7 y4_8 y4_9 y4_10
  rw [hk4] at h
  iterate 4 bstep [y4_6, y4_7, y4_8, y4_9, y4_10, w9, w3, w4, w5, wA, wB, wb, wf, w2k, w3k, wi, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in]
  obtain ⟨k5, ek5, rk5, ⟨-, hk5⟩, y5_0, y5_6, y5_7, y5_8, y5_9, y5_10, h⟩ := call_step (by simp) pubkeyCopy_does (by simp) trivial h
  simp only [set_apply] at hk5 y5_6 y5_7 y5_8 y5_9 y5_10; simp (disch := first | decide | assumption) [y4_6, y4_7, y4_8, y4_9, y4_10, w9, w3, w4, w5, wA, wB, wb, wf, w2k, w3k, wi, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in, UInt64.add_assoc, UInt64.reduceAdd] at hk5 y5_6 y5_7 y5_8 y5_9 y5_10
  rw [hk5] at h
  -- what the creator's part reads of the record's state
  have hin := inputStart.toNat_lt
  have hA : ∀ k : UInt64, k.toNat ≤ 1000 → (a0 + k).toNat = a0.toNat + k.toNat := fun k hk => by
    have := hc0.2; rw [UInt64.toNat_add]; omega
  have e2 := toNat_add80 hc2
  have g0 := hg0; have g1 := hg1; unfold Gap at g0 g1
  have hlo : AgreeFrom (c2 + 80) (keyCopy (keyCopy (keyCopy (keyCopy (keyCopy (((((T1.writeU64 (a0 + 88) LeanAmm.magic).writeU8 (a0 + 96) bump).writeU8 (a0 + 97) (T1.readU8 (c2 + 132))).writeU8 (a0 + 98) (T1.readU8 (c3 + 132))).writeU16 (a0 + 100) fee) (a0 + 104) (c2 + 8)) (a0 + 136) (c3 + 8)) (a0 + 168) (c4 + 8)) (a0 + 200) (c5 + 8)) (a0 + 264) (c1 + 8)) s := by
    have b : ∀ k : UInt64, k.toNat ≤ 1000 → (a0 + k).toNat + 40 ≤ (c2 + 80).toNat := fun k hk => by
      rw [hA k hk, e2]; omega
    have h0 : AgreeFrom (c2 + 80) T1 s := hT1 ▸ alloc_lo (by omega) (by omega) hc1 hl1 hg1 hc2
    have h1 := AgreeFrom.write64_left h0 (p := a0 + 88) LeanAmm.magic (by have := b 88 (by decide); omega)
    have h2 := AgreeFrom.write8_left h1 (p := a0 + 96) bump (by have := b 96 (by decide); omega)
    have h3 := AgreeFrom.write8_left h2 (p := a0 + 97) (T1.readU8 (c2 + 132)) (by have := b 97 (by decide); omega)
    have h4 := AgreeFrom.write8_left h3 (p := a0 + 98) (T1.readU8 (c3 + 132)) (by have := b 98 (by decide); omega)
    have h5 := AgreeFrom.write16_left h4 (p := a0 + 100) fee (by have := b 100 (by decide); omega)
    have h6 := keyCopy_left h5 (d := a0 + 104) (c2 + 8) (by have := b 104 (by decide); omega)
    have h7 := keyCopy_left h6 (d := a0 + 136) (c3 + 8) (by have := b 136 (by decide); omega)
    have h8 := keyCopy_left h7 (d := a0 + 168) (c4 + 8) (by have := b 168 (by decide); omega)
    have h9 := keyCopy_left h8 (d := a0 + 200) (c5 + 8) (by have := b 200 (by decide); omega)
    exact keyCopy_left h9 (d := a0 + 264) (c1 + 8) (by have := b 264 (by decide); omega)
  have g2t : Gap s c2 c7 := Gap.trans hg2 (Gap.trans hg3 (Gap.trans hg4 (Gap.trans hg5 hg6)))
  have g24 : Gap s c2 c4 := Gap.trans hg2 hg3
  unfold Gap at g2t g24
  have n8 := nextAcc_ge (s := s) hc7 hl7; have n9 := nextAcc_ge (s := s) hc8 hl8
  have n10 := nextAcc_ge (s := s) hc9 hl9; have n11 := nextAcc_ge (s := s) hc10 hl10
  rw [hn8] at n8; rw [hn9] at n9; rw [hn10] at n10; rw [hn11] at n11
  have hTc : (keyCopy (keyCopy (keyCopy (keyCopy (keyCopy (((((T1.writeU64 (a0 + 88) LeanAmm.magic).writeU8 (a0 + 96) bump).writeU8 (a0 + 97) (T1.readU8 (c2 + 132))).writeU8 (a0 + 98) (T1.readU8 (c3 + 132))).writeU16 (a0 + 100) fee) (a0 + 104) (c2 + 8)) (a0 + 136) (c3 + 8)) (a0 + 168) (c4 + 8)) (a0 + 200) (c5 + 8)) (a0 + 264) (c1 + 8)).cpiHandler = s.cpiHandler := by
    simp only [keyCopy_cpiHandler, writeU16_cpiHandler', writeU8_cpiHandler, writeU64_cpiHandler]; exact hcA
  have hTs : (keyCopy (keyCopy (keyCopy (keyCopy (keyCopy (((((T1.writeU64 (a0 + 88) LeanAmm.magic).writeU8 (a0 + 96) bump).writeU8 (a0 + 97) (T1.readU8 (c2 + 132))).writeU8 (a0 + 98) (T1.readU8 (c3 + 132))).writeU16 (a0 + 100) fee) (a0 + 104) (c2 + 8)) (a0 + 136) (c3 + 8)) (a0 + 168) (c4 + 8)) (a0 + 200) (c5 + 8)) (a0 + 264) (c1 + 8)).stackSp = s.stackSp - 200 := by
    simp only [keyCopy_stackSp, writeU16_stackSp', writeU8_stackSp, writeU64_stackSp]; exact hspA
  have hspN : (s.stackSp - 200).toNat = 0x200001000 - 200 := by rw [hsp]; rfl
  have k : ∀ c : UInt64, InInput c → inputStart.toNat ≤ (c + 8).toNat ∧ (c + 8).toNat + 2 ^ 20 ≤ 2 ^ 64 :=
    fun c hc => inIn_add hc 8 (by decide)
  gen_env_as h EF hEF
  have hagF : AgreeFrom inputStart EF (keyCopy (keyCopy (keyCopy (keyCopy (keyCopy (((((T1.writeU64 (a0 + 88) LeanAmm.magic).writeU8 (a0 + 96) bump).writeU8 (a0 + 97) (T1.readU8 (c2 + 132))).writeU8 (a0 + 98) (T1.readU8 (c3 + 132))).writeU16 (a0 + 100) fee) (a0 + 104) (c2 + 8)) (a0 + 136) (c3 + 8)) (a0 + 168) (c4 + 8)) (a0 + 200) (c5 + 8)) (a0 + 264) (c1 + 8)) := by
    rw [← hEF]
    exact keyCopy_agree (keyCopy_agree (keyCopy_agree (keyCopy_agree (keyCopy_agree
      (((((hag3.write64 _ _).write8 _ _).write8 _ _).write8 _ _).write16 _ _) (k _ hc2)) (k _ hc3)) (k _ hc4)) (k _ hc5)) (k _ hc1)
  have hEFc : EF.cpiHandler = s.cpiHandler := by
    rw [← hEF]; simp only [keyCopy_cpiHandler, writeU16_cpiHandler', writeU8_cpiHandler, writeU64_cpiHandler]; exact hE3c
  have f9 : EF.readU64 8589942648 = c9 := by rw [← hEF]; simp (disch := first | decide | assumption) [w9, wA, w4, wi, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in, UInt64.add_assoc, UInt64.reduceAdd]
  have fA : EF.readU64 8589942664 = pA := by rw [← hEF]; simp (disch := first | decide | assumption) [w9, wA, w4, wi, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in, UInt64.add_assoc, UInt64.reduceAdd]
  have f4 : EF.readU64 8589942704 = c4 := by rw [← hEF]; simp (disch := first | decide | assumption) [w9, wA, w4, wi, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in, UInt64.add_assoc, UInt64.reduceAdd]
  have fi : EF.readU64 8589942712 = ix := by rw [← hEF]; simp (disch := first | decide | assumption) [w9, wA, w4, wi, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in, UInt64.add_assoc, UInt64.reduceAdd]
  have q10 := (nextAcc_lo hlo hc9 (by omega)).trans hn10
  have q11 := (nextAcc_lo hlo hc10 (by omega)).trans hn11
  have m2 : (((keyCopy (keyCopy (keyCopy (keyCopy (keyCopy (((((T1.writeU64 (a0 + 88) LeanAmm.magic).writeU8 (a0 + 96) bump).writeU8 (a0 + 97) (T1.readU8 (c2 + 132))).writeU8 (a0 + 98) (T1.readU8 (c3 + 132))).writeU16 (a0 + 100) fee) (a0 + 104) (c2 + 8)) (a0 + 136) (c3 + 8)) (a0 + 168) (c4 + 8)) (a0 + 200) (c5 + 8)) (a0 + 264) (c1 + 8))).readU64 (c2 + 80)).toNat ≤ 10485760 := by rw [len_lo hlo hc2 (by omega)]; exact hl2
  have m4 : (((keyCopy (keyCopy (keyCopy (keyCopy (keyCopy (((((T1.writeU64 (a0 + 88) LeanAmm.magic).writeU8 (a0 + 96) bump).writeU8 (a0 + 97) (T1.readU8 (c2 + 132))).writeU8 (a0 + 98) (T1.readU8 (c3 + 132))).writeU16 (a0 + 100) fee) (a0 + 104) (c2 + 8)) (a0 + 136) (c3 + 8)) (a0 + 168) (c4 + 8)) (a0 + 200) (c5 + 8)) (a0 + 264) (c1 + 8))).readU64 (c4 + 80)).toNat ≤ 10485760 := by rw [len_lo hlo hc4 (by omega)]; exact hl4
  have m10 : (((keyCopy (keyCopy (keyCopy (keyCopy (keyCopy (((((T1.writeU64 (a0 + 88) LeanAmm.magic).writeU8 (a0 + 96) bump).writeU8 (a0 + 97) (T1.readU8 (c2 + 132))).writeU8 (a0 + 98) (T1.readU8 (c3 + 132))).writeU16 (a0 + 100) fee) (a0 + 104) (c2 + 8)) (a0 + 136) (c3 + 8)) (a0 + 168) (c4 + 8)) (a0 + 200) (c5 + 8)) (a0 + 264) (c1 + 8))).readU64 (c10 + 80)).toNat ≤ 10485760 := by rw [len_lo hlo hc10 (by omega)]; exact hl10
  have m11 : (((keyCopy (keyCopy (keyCopy (keyCopy (keyCopy (((((T1.writeU64 (a0 + 88) LeanAmm.magic).writeU8 (a0 + 96) bump).writeU8 (a0 + 97) (T1.readU8 (c2 + 132))).writeU8 (a0 + 98) (T1.readU8 (c3 + 132))).writeU16 (a0 + 100) fee) (a0 + 104) (c2 + 8)) (a0 + 136) (c3 + 8)) (a0 + 168) (c4 + 8)) (a0 + 200) (c5 + 8)) (a0 + 264) (c1 + 8))).readU64 (c11 + 80)).toNat ≤ 10485760 := by rw [len_lo hlo hc11 (by omega)]; exact hl11
  generalize hT : (keyCopy (keyCopy (keyCopy (keyCopy (keyCopy (((((T1.writeU64 (a0 + 88) LeanAmm.magic).writeU8 (a0 + 96) bump).writeU8 (a0 + 97) (T1.readU8 (c2 + 132))).writeU8 (a0 + 98) (T1.readU8 (c3 + 132))).writeU16 (a0 + 100) fee) (a0 + 104) (c2 + 8)) (a0 + 136) (c3 + 8)) (a0 + 168) (c4 + 8)) (a0 + 200) (c5 + 8)) (a0 + 264) (c1 + 8)) = T at hTc hTs hagF q10 q11 m2 m4 m10 m11 ⊢
  have key := cphase5 (s := T) (E := EF) (c10 := c10) (c11 := c11) (by rw [hTc]; exact hH) (by rw [hTc]; exact hEFc)
    (by rw [hTs, hspN]; decide) (by rw [hTs, hspN]; decide) hagF
    hc0 hc2 hc4 hc9 hc10 hc11 hpA hix q10 q11 m2 m4 m10 m11
    (by simp [set_apply, y5_6, y4_6, y3_6, y2_6, y1_6, x4_6, x3_6, x2_6, x1_6, e6, r6])
    (by simp [set_apply, y5_7, y4_7, y3_7, y2_7, y1_7, x4_7, x3_7, x2_7, x1_7, e7, r7])
    (by simp [set_apply, y5_8, y4_8, y3_8, y2_8, y1_8, x4_8, x3_8, x2_8, x1_8, e8, r8])
    (by simp [set_apply, y5_10, y4_10, y3_10, y2_10, y1_10, x4_10, x3_10, x2_10, x1_10, e10, r10])
    f9 fA f4 fi h
  unfold crest5 at key
  sstep_at key
  simp only [storeU64, UInt64.add_assoc, UInt64.reduceAdd] at key
  exact key

end Spec.Amm
