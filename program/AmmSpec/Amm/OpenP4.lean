import AmmSpec.Amm.OpenLemmas

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- Opening a pool, from its zero-byte `Allocate` (`LeanAmm.openCore`'s text from there, with an LP mint). -/
def orest4 (a0 c1 c2 c3 c4 c5 c6 c7 c8 c10 pA pB : UInt64) (bump : UInt8) (fee : UInt16) : SolanaM Unit := do
  let _ ← (do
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

theorem rd_w8_in1 {e : SvmState} {c : UInt64} {v : UInt8} (hc : InInput c) (k : UInt64) (hk : k.toNat ≤ 2 ^ 20)
    (A : UInt64) (hA : A.toNat + 8 ≤ inputStart.toNat) : (e.writeU8 (c + k) v).readU64 A = e.readU64 A := by
  have := inIn_add hc k hk
  have hin := inputStart.toNat_lt
  exact Kit.readU64_writeU8_outside _ _ _ _
    (Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega)))
    (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))

theorem rd_w16_in1 {e : SvmState} {c : UInt64} {v : UInt16} (hc : InInput c) (k : UInt64) (hk : k.toNat ≤ 2 ^ 20)
    (A : UInt64) (hA : A.toNat + 8 ≤ inputStart.toNat) : (e.writeU16 (c + k) v).readU64 A = e.readU64 A := by
  have := inIn_add hc k hk
  have hin := inputStart.toNat_lt
  unfold SvmState.writeU16
  rw [Kit.readU64_writeU8_outside _ _ _ _
    (Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add, UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega)))
    (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))]
  exact Kit.readU64_writeU8_outside _ _ _ _
    (Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega)))
    (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))

theorem rd_keyCopy_in {e : SvmState} {c src : UInt64} (hc : InInput c) (k : UInt64) (hk : k.toNat ≤ 2 ^ 19)
    (A : UInt64) (hA : A.toNat + 8 ≤ inputStart.toNat) : (keyCopy e (c + k) src).readU64 A = e.readU64 A := by
  unfold keyCopy; dsimp only
  rw [rd_w64_in hc k 24 hk (by decide) A hA, rd_w64_in hc k 16 hk (by decide) A hA,
    rd_w64_in hc k 8 hk (by decide) A hA, rd_w64_in1 hc k (by omega) A hA]

set_option maxHeartbeats 8000000 in
/-- Opening a pool from 2648 (its checks before the `Allocate` passed) to its end, against `orest4`. -/
theorem ophase4 {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 c1 c2 c3 c4 c5 c6 c7 c8 c10 pA pB : UInt64} {bump : UInt8} {fee : UInt16}
    (hH : CpiSeesContents s.cpiHandler) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : s.stackSp = 0x200001000) (hag : AgreeFrom inputStart E s)
    (hc0 : InInput a0) (hc1 : InInput c1) (hc2 : InInput c2) (hc3 : InInput c3) (hc4 : InInput c4)
    (hc5 : InInput c5) (hc6 : InInput c6) (hc7 : InInput c7) (hc8 : InInput c8) (hpA : InInput pA) (hpB : InInput pB)
    (hl1 : (s.readU64 (c1 + 80)).toNat ≤ 10485760) (hl2 : (s.readU64 (c2 + 80)).toNat ≤ 10485760)
    (hl3 : (s.readU64 (c3 + 80)).toNat ≤ 10485760)
    (hg1 : Gap s c1 c2) (hg2 : Gap s c2 c3)
    (r6 : rg 6 = a0) (r7 : rg 7 = c1) (r8 : rg 8 = c8) (r9 : rg 9 = a0 + 88) (r10 : rg 10 = 0x200002000)
    (s2 : E.readU64 8589942696 = c2) (s3 : E.readU64 8589942736 = c3) (s4 : E.readU64 8589942728 = c4)
    (s5 : E.readU64 8589942720 = c5) (s6 : E.readU64 8589942712 = c6) (s7 : E.readU64 8589942704 = c7)
    (sA : E.readU64 8589942672 = pA) (sB : E.readU64 8589942688 = pB)
    (sb : E.readU64 8589942680 = bump.toUInt64) (sf : E.readU64 8589942752 = fee.toUInt64)
    (s2k : E.readU64 8589942744 = c2 + 8) (s3k : E.readU64 8589942656 = c3 + 8)
    {len : UInt64} (sl : E.readU64 8589942664 = len) (hlen : ¬ len < 4)
    (h : Halts is ⟨rg, 2648, [f], E⟩ o) :
    Fin f o (orest4 a0 c1 c2 c3 c4 c5 c6 c7 c8 c10 pA pB bump fee s) := by
  unfold orest4
  have hin := inputStart.toNat_lt
  have hinN : inputStart.toNat = 17179869184 := rfl
  have hspN : s.stackSp.toNat = 8589938688 := by rw [hsp]; rfl
  have hk0 : inputStart.toNat ≤ (a0 + 8).toNat ∧ (a0 + 8).toNat + 32 < 2 ^ 64 := by
    have := inIn_add hc0 8 (by decide); omega
  sstep [AccountView.keyPtr, ABI.accKeyOffset]
  iterate 13 bstep [r6, r7, r8, r9, r10, s2, s3, s4, s5, s6, s7, sA, sB, sb, sf, s2k, s3k, sl]
  obtain ⟨env1, ⟨rgR, e0, e6, e7, e8, e9, e10, h⟩, hagT, hetaT, hfrT⟩ :=
    alloc_refines _ _ _ _ s _ (a0 + 8) bump (by simp) hH (by simp only [writeU64_cpiHandler]; exact hcpi)
      (by agree_tac hag) (by simpa [set_apply] using hc7) (by simpa [set_apply] using hc1)
      (by simpa [set_apply] using hl1) hk0.1 hk0.2
      (by simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64])
      (by simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64])
      (by simp [set_apply]) (by simp [set_apply, inputStart]) (by simp [set_apply]) (by omega) (by omega) h
  simp only [set_apply] at e0 e6 e7 e8 e9 e10 hagT hfrT
  simp at e0 e6 e7 e8 e9 e10 hagT hfrT
  rcases alloc_cases c7 c1 0 LeanAmm.tagAuth (a0 + 8) bump s with ⟨⟨hok, hk⟩ | ⟨herr, hkne⟩, hcA, hspA⟩
  case inr =>
    rw [herr]
    iterate 3 bstep [e0, e6, e7, e8, e9, e10, hkne]
    exact fin_exit (pc := 2755) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, e0]) (by simp only [after]; exact hagT)
  rw [hok]
  simp only [andThen_ok]
  have hl2T := alloc_keep_len (sys := c7) (space := 0) (tag := LeanAmm.tagAuth) (key := a0 + 8) (bump := bump)
    (by omega) (by omega) hc2 hc1 hl1 (fun a h1 _ => away_lt hg1 h1)
  have hl3T := alloc_keep_len (sys := c7) (space := 0) (tag := LeanAmm.tagAuth) (key := a0 + 8) (bump := bump)
    (by omega) (by omega) hc3 hc1 hl1 (fun a h1 _ => away_lt (Gap.trans hg1 hg2) h1)
  generalize hT1 : after (CPI.systemAllocateSigned c7 c1 0 LeanAmm.tagAuth (a0 + 8) bump s) = T1 at *
  have u : ∀ (A v : UInt64), A.toNat + 8 + 384 ≤ 8589946880 → A.toNat + 8 ≤ 8589942760 → E.readU64 A = v →
      env1.readU64 A = v := by
    intro A v h1 h2 he; rw [fr_rd hfrT A h1]
    simp (disch := first | decide | addr_omega) only [rdlit64]; exact he
  have u2 := u _ _ (by decide) (by decide) s2; have u3 := u _ _ (by decide) (by decide) s3
  have u4 := u _ _ (by decide) (by decide) s4; have u5 := u _ _ (by decide) (by decide) s5
  have u6 := u _ _ (by decide) (by decide) s6; have uA := u _ _ (by decide) (by decide) sA
  have uB := u _ _ (by decide) (by decide) sB; have ub := u _ _ (by decide) (by decide) sb
  have uf := u _ _ (by decide) (by decide) sf; have u2k := u _ _ (by decide) (by decide) s2k
  have u3k := u _ _ (by decide) (by decide) s3k; have ul := u _ _ (by decide) (by decide) sl
  clear u
  sstep [checkMint_src, mintCode_agree hagT hc2 hpA (by rw [hl2T]; exact hl2)]
  iterate 6 bstep [hk, e0, e6, e7, e8, e9, e10, u2, u3, u4, u5, u6, uA, uB, ub, uf, u2k, u3k, ul]
  -- the two mints
  obtain ⟨v1, E1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) checkMint_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [e6, e7, e8, e9, e10, u2, u3, u4, u5, u6, uA, uB, ub, uf, u2k, u3k, ul, mintCode_agree hagT hc2 hpA (by rw [hl2T]; exact hl2),
    readU8_agree hagT (inIn_add hc2 132 (by decide)).1] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  obtain ⟨hv1, he1⟩ := hQ1
  rw [hv1] at x1_0
  by_cases hm1 : mintCode T1 c2 pA = 0
  case neg =>
    simp only [hm1, ite_false] at he1; rw [he1] at h
    iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hm1]
    sstep [hm1]
    exact fin_exit (pc := 2755) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x1_0, hm1]) (by simp only [after, fail_apply, andThen_err]; exact hagT)
  simp only [hm1, ite_true] at he1; rw [he1] at h
  have hag1 : AgreeFrom inputStart (env1.writeU64 8589942776 (T1.readU8 (c2 + 132)).toUInt64) T1 := by agree_tac hagT
  sstep [hm1, checkMint_src, mintCode_agree hag1 hc3 hpB (by rw [hl3T]; exact hl3)]
  iterate 8 bstep [hm1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, Kit.readU64_writeU64_same, rdlit64, u2, u3, u4, u5, u6, uA, uB, ub, uf, u2k, u3k, ul]
  have hag1' : AgreeFrom inputStart ((env1.writeU64 8589942776 (T1.readU8 (c2 + 132)).toUInt64).writeU64 8589942704
      (T1.readU8 (c2 + 132)).toUInt64) T1 := by agree_tac hagT
  obtain ⟨v2, E2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
    call_step (by simp) checkMint_does (by simp) trivial h
  simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
  simp (disch := first | decide | assumption) [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, Kit.readU64_writeU64_same, rdlit64, u2, u3, u4, u5, u6, uA, uB, ub, uf, u2k, u3k, ul,
    mintCode_agree hag1' hc3 hpB (by rw [hl3T]; exact hl3),
    readU8_agree hag1' (inIn_add hc3 132 (by decide)).1] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
  obtain ⟨hv2, he2⟩ := hQ2
  rw [hv2] at x2_0
  by_cases hm2 : mintCode T1 c3 pB = 0
  case neg =>
    simp only [hm2, ite_false] at he2; rw [he2] at h
    iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, hm2]
    sstep [hm2]
    exact fin_exit (pc := 2755) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x2_0, hm2]) (by simp only [after, fail_apply, andThen_err]; exact hag1')
  simp only [hm2, ite_true] at he2; rw [he2] at h
  iterate 4 bstep [hm2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, Kit.readU64_writeU64_same, rdlit64]
  gen_env_as h E3 hE3
  have hag3 : AgreeFrom inputStart E3 T1 := by rw [← hE3]; agree_tac hagT
  have rd3 : ∀ (A v : UInt64), (A.toNat + 8 ≤ 8589942648 ∨ (8589942656 ≤ A.toNat ∧ A.toNat + 8 ≤ 8589942704) ∨
      (8589942712 ≤ A.toNat ∧ A.toNat + 8 ≤ 8589942776)) → env1.readU64 A = v → E3.readU64 A = v := by
    intro A v h1 he; rw [← hE3]; simp (disch := first | decide | addr_omega) only [rdlit64]; exact he
  have w2 := rd3 _ _ (by decide) u2; have w3 := rd3 _ _ (by decide) u3; have w4 := rd3 _ _ (by decide) u4
  have w5 := rd3 _ _ (by decide) u5; have w6 := rd3 _ _ (by decide) u6; have wA := rd3 _ _ (by decide) uA
  have wB := rd3 _ _ (by decide) uB; have wb := rd3 _ _ (by decide) ub; have wf := rd3 _ _ (by decide) uf
  have w2k := rd3 _ _ (by decide) u2k; have w3k := rd3 _ _ (by decide) u3k; have wl := rd3 _ _ (by decide) ul
  have wdA : E3.readU64 8589942704 = (T1.readU8 (c2 + 132)).toUInt64 := by
    rw [← hE3]; simp (disch := decide) only [rdlit64, Kit.readU64_writeU64_same]
  have wdB : E3.readU64 8589942648 = (T1.readU8 (c3 + 132)).toUInt64 := by
    rw [← hE3]; simp (disch := decide) only [rdlit64, Kit.readU64_writeU64_same]
  clear rd3 hE3
  sstep [hm2, checkVault_src, vaultCode_agree hag3 hc4 hc2 hpA hc1, beq_self_eq_true, Bool.and_self]
  iterate 4 bstep [hm2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, w2, w3, w4, w5, w6, wA, wB, wb, wf, w2k, w3k, wl, wdA, wdB]
  -- the vaults and the LP mint
  obtain ⟨v3, e3, rg3, hQ3, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, h⟩ := call_step (by simp) checkVault_does (by simp) trivial h
  simp only [set_apply] at hQ3 x3_0 x3_6 x3_7 x3_8 x3_9 x3_10
  simp (disch := first | decide | assumption) [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, w2, w3, w4, w5, w6, wA, wB, wb, wf, w2k, w3k, wl, wdA, wdB, vaultCode_agree hag3 hc4 hc2 hpA hc1] at hQ3 x3_6 x3_7 x3_8 x3_9 x3_10
  obtain ⟨hv3, he3⟩ := hQ3
  rw [hv3] at x3_0; rw [he3] at h
  by_cases hq3 : vaultCode T1 c4 c2 pA c1 = 0
  case neg =>
    iterate 1 bstep [x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, hq3]
    sstep [hq3]
    exact fin_exit (pc := 2755) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x3_0, hq3]) (by simp only [after, fail_apply, andThen_err]; exact hag3)
  sstep [hq3, checkVault_src, vaultCode_agree hag3 hc5 hc3 hpB hc1]
  iterate 5 bstep [hq3, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, w2, w3, w4, w5, w6, wA, wB, wb, wf, w2k, w3k, wl, wdA, wdB]
  obtain ⟨v4, e4, rg4, hQ4, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, h⟩ := call_step (by simp) checkVault_does (by simp) trivial h
  simp only [set_apply] at hQ4 x4_0 x4_6 x4_7 x4_8 x4_9 x4_10
  simp (disch := first | decide | assumption) [x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, w2, w3, w4, w5, w6, wA, wB, wb, wf, w2k, w3k, wl, wdA, wdB, vaultCode_agree hag3 hc5 hc3 hpB hc1] at hQ4 x4_6 x4_7 x4_8 x4_9 x4_10
  obtain ⟨hv4, he4⟩ := hQ4
  rw [hv4] at x4_0; rw [he4] at h
  by_cases hq4 : vaultCode T1 c5 c3 pB c1 = 0
  case neg =>
    iterate 3 bstep [x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, hq4]
    sstep [hq4]
    exact fin_exit (pc := 2755) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x4_0, hq4]) (by simp only [after, fail_apply, andThen_err]; exact hag3)
  sstep [hq4, checkLpMint_src, lpCode_agree hag3 hc6 hc8 hc1]
  iterate 7 bstep [hq4, hlen, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, w2, w3, w4, w5, w6, wA, wB, wb, wf, w2k, w3k, wl, wdA, wdB]
  obtain ⟨v5, e5, rg5, hQ5, x5_0, x5_6, x5_7, x5_8, x5_9, x5_10, h⟩ := call_step (by simp) checkLpMint_does (by simp) trivial h
  simp only [set_apply] at hQ5 x5_0 x5_6 x5_7 x5_8 x5_9 x5_10
  simp (disch := first | decide | assumption) [x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, w2, w3, w4, w5, w6, wA, wB, wb, wf, w2k, w3k, wl, wdA, wdB, lpCode_agree hag3 hc6 hc8 hc1] at hQ5 x5_6 x5_7 x5_8 x5_9 x5_10
  obtain ⟨hv5, he5⟩ := hQ5
  rw [hv5] at x5_0; rw [he5] at h
  by_cases hq5 : lpCode T1 c6 c8 c1 = 0
  case neg =>
    iterate 3 bstep [x5_0, x5_6, x5_7, x5_8, x5_9, x5_10, hq5]
    sstep [hq5]
    exact fin_exit (pc := 2755) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x5_0, hq5]) (by simp only [after, fail_apply, andThen_err]; exact hag3)
  sstep [hq5]
  have t8 : ∀ x : UInt8, x.toUInt64.toUInt8 = x := fun x => by simp
  have t16 : ∀ x : UInt16, x.toUInt64.toUInt16 = x := fun x => by simp
  sstep [storeU64, storeU8, storeU16, rawStoreU64, rawStoreU8, rawStoreU16, pubkeyCopy_src, UInt64.add_assoc,
    UInt64.reduceAdd, UInt64.add_zero, LeanAmm.offMagic, LeanAmm.offLpMint]
  iterate 15 bstep [hq5, x5_0, x5_6, x5_7, x5_8, x5_9, x5_10, w2, w3, w4, w5, w6, wA, wB, wb, wf, w2k, w3k, wl, wdA, wdB, t8, t16, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in]
  obtain ⟨k1, ek1, rk1, ⟨-, hk1⟩, y1_0, y1_6, y1_7, y1_8, y1_9, y1_10, h⟩ := call_step (by simp) pubkeyCopy_does (by simp) trivial h
  simp only [set_apply] at hk1 y1_6 y1_7 y1_8 y1_9 y1_10; simp (disch := first | decide | assumption) [x5_0, x5_6, x5_7, x5_8, x5_9, x5_10, w2, w3, w4, w5, w6, wA, wB, wb, wf, w2k, w3k, wl, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in, UInt64.add_assoc, UInt64.reduceAdd] at hk1 y1_6 y1_7 y1_8 y1_9 y1_10
  rw [hk1] at h
  iterate 3 bstep [y1_6, y1_7, y1_8, y1_9, y1_10, w2, w3, w4, w5, w6, wA, wB, wb, wf, w2k, w3k, wl, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in]
  obtain ⟨k2, ek2, rk2, ⟨-, hk2⟩, y2_0, y2_6, y2_7, y2_8, y2_9, y2_10, h⟩ := call_step (by simp) pubkeyCopy_does (by simp) trivial h
  simp only [set_apply] at hk2 y2_6 y2_7 y2_8 y2_9 y2_10; simp (disch := first | decide | assumption) [y1_6, y1_7, y1_8, y1_9, y1_10, w2, w3, w4, w5, w6, wA, wB, wb, wf, w2k, w3k, wl, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in, UInt64.add_assoc, UInt64.reduceAdd] at hk2 y2_6 y2_7 y2_8 y2_9 y2_10
  rw [hk2] at h
  iterate 4 bstep [y2_6, y2_7, y2_8, y2_9, y2_10, hlen, w2, w3, w4, w5, w6, wA, wB, wb, wf, w2k, w3k, wl, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in]
  obtain ⟨k3, ek3, rk3, ⟨-, hk3⟩, y3_0, y3_6, y3_7, y3_8, y3_9, y3_10, h⟩ := call_step (by simp) pubkeyCopy_does (by simp) trivial h
  simp only [set_apply] at hk3 y3_6 y3_7 y3_8 y3_9 y3_10; simp (disch := first | decide | assumption) [y2_6, y2_7, y2_8, y2_9, y2_10, w2, w3, w4, w5, w6, wA, wB, wb, wf, w2k, w3k, wl, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in, UInt64.add_assoc, UInt64.reduceAdd] at hk3 y3_6 y3_7 y3_8 y3_9 y3_10
  rw [hk3] at h
  iterate 4 bstep [y3_6, y3_7, y3_8, y3_9, y3_10, hlen, w2, w3, w4, w5, w6, wA, wB, wb, wf, w2k, w3k, wl, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in]
  obtain ⟨k4, ek4, rk4, ⟨-, hk4⟩, y4_0, y4_6, y4_7, y4_8, y4_9, y4_10, h⟩ := call_step (by simp) pubkeyCopy_does (by simp) trivial h
  simp only [set_apply] at hk4 y4_6 y4_7 y4_8 y4_9 y4_10; simp (disch := first | decide | assumption) [y3_6, y3_7, y3_8, y3_9, y3_10, w2, w3, w4, w5, w6, wA, wB, wb, wf, w2k, w3k, wl, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in, UInt64.add_assoc, UInt64.reduceAdd] at hk4 y4_6 y4_7 y4_8 y4_9 y4_10
  rw [hk4] at h
  iterate 6 bstep [y4_6, y4_7, y4_8, y4_9, y4_10, hlen, w2, w3, w4, w5, w6, wA, wB, wb, wf, w2k, w3k, wl, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in]
  obtain ⟨k5, ek5, rk5, ⟨-, hk5⟩, y5_0, y5_6, y5_7, y5_8, y5_9, y5_10, h⟩ := call_step (by simp) pubkeyCopy_does (by simp) trivial h
  simp only [set_apply] at hk5 y5_6 y5_7 y5_8 y5_9 y5_10; simp (disch := first | decide | assumption) [y4_6, y4_7, y4_8, y4_9, y4_10, w2, w3, w4, w5, w6, wA, wB, wb, wf, w2k, w3k, wl, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in, UInt64.add_assoc, UInt64.reduceAdd] at hk5 y5_6 y5_7 y5_8 y5_9 y5_10
  rw [hk5] at h
  iterate 4 bstep [y5_6, y5_7, y5_8, y5_9, y5_10, hlen, w2, w3, w4, w5, w6, wA, wB, wb, wf, w2k, w3k, wl, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in]
  obtain ⟨k6, ek6, rk6, ⟨-, hk6⟩, y6_0, y6_6, y6_7, y6_8, y6_9, y6_10, h⟩ := call_step (by simp) pubkeyCopy_does (by simp) trivial h
  simp only [set_apply] at hk6 y6_6 y6_7 y6_8 y6_9 y6_10; simp (disch := first | decide | assumption) [y5_6, y5_7, y5_8, y5_9, y5_10, w2, w3, w4, w5, w6, wA, wB, wb, wf, w2k, w3k, wl, wdA, wdB, rd_w64_in1, rd_w8_in1, rd_w16_in1, rd_keyCopy_in, UInt64.add_assoc, UInt64.reduceAdd] at hk6 y6_6 y6_7 y6_8 y6_9 y6_10
  rw [hk6] at h
  iterate 1 bstep [y6_6, y6_7, y6_8, y6_9, y6_10]
  have k : ∀ c : UInt64, InInput c → inputStart.toNat ≤ (c + 8).toNat ∧ (c + 8).toNat + 2 ^ 20 ≤ 2 ^ 64 :=
    fun c hc => inIn_add hc 8 (by decide)
  exact fin_exit (pc := 2744) (by simp) h (by simp [set_apply, code]) (by
    simp only [after]
    refine keyCopy_agree (keyCopy_agree (keyCopy_agree (keyCopy_agree (keyCopy_agree (keyCopy_agree ?_ (k _ hc2))
      (k _ hc3)) (k _ hc4)) (k _ hc5)) (k _ hc6)) (k _ hc1)
    exact ((((hag3.write64 _ _).write8 _ _).write8 _ _).write8 _ _).write16 _ _)

end Spec.Amm
