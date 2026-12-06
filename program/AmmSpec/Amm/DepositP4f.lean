import AmmSpec.Amm.DepositP4n

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

section agree
variable {e s : SvmState}

theorem extOK_agree (h : AgreeFrom inputStart e s) {mint stop : UInt64} (hm : InInput mint)
    (hst : stop.toNat ≤ 10485760) :
    ∀ (n : Nat) (off : UInt64), off.toNat ≤ 11534336 → extOK e (mint + 88) off stop n = extOK s (mint + 88) off stop n := by
  intro n
  induction n with
  | zero => intro off _; rfl
  | succ k ih =>
    intro off hoff
    have h1 := hm.1; have h2 := hm.2
    simp only [extOK]
    by_cases hb : off + 4 > stop
    · simp [hb]
    simp only [hb, ite_false]
    have ho4 : (off + 4).toNat = off.toNat + 4 := by rw [UInt64.toNat_add]; simp; omega
    have hle : off.toNat + 4 ≤ stop.toNat := by
      have := UInt64.not_lt.mp hb; rw [UInt64.le_iff_toNat_le, ho4] at this; exact this
    have a1 : e.readU16 (mint + 88 + off) = s.readU16 (mint + 88 + off) :=
      readU16_agree h (by rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega)
        (by rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega)
    have a2 : e.readU16 (mint + 88 + (off + 2)) = s.readU16 (mint + 88 + (off + 2)) :=
      readU16_agree h (by rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add]; simp; omega)
        (by rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add]; simp; omega)
    rw [a1, a2]
    split
    · rfl
    split
    · rfl
    apply ih
    have := (s.readU16 (mint + 88 + (off + 2))).toNat_lt
    rw [UInt64.toNat_add, ho4]; simp; omega

theorem mintCode_agree (h : AgreeFrom inputStart e s) {mint tp : UInt64} (hm : InInput mint) (ht : InInput tp)
    (hl : (s.readU64 (mint + 80)).toNat ≤ 10485760) : mintCode e mint tp = mintCode s mint tp := by
  unfold mintCode
  have h40 := inIn_add hm 40 (by decide); have h80 := inIn_add hm 80 (by decide)
  have h133 := inIn_add hm 133 (by decide); have h253 := inIn_add hm 253 (by decide)
  rw [keyEq_agree h h40 (inIn_add ht 8 (by decide)), readU64_agree h h80.1 (by omega), readU8_agree h h133.1,
    readU8_agree h h253.1, extOK_agree h hm hl 64 166 (by decide)]

end agree

theorem u8_toU64_inj (a b : UInt8) : a.toUInt64 = b.toUInt64 ↔ a = b := by
  constructor
  · intro e; apply UInt8.toNat_inj.mp; have := congrArg UInt64.toNat e; simpa using this
  · intro e; rw [e]

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- A first deposit: the mints checked again, the shares from `firstShares`, then `drest5`'s text. -/
def drest4f (a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB : UInt64) (maxA maxB minShares : UInt64)
    (bump decA decB : UInt8) : SolanaM Unit := do
  let d := AccountView.dataPtr c1
  SolanaM.require ((← checkMint c3 pA) == decA && (← checkMint c4 pB) == decB) Err.invalidAccountData
  let shares := firstShares maxA maxB
  SolanaM.require (shares > locked) Err.invalidArgument
  SolanaM.require (shares - locked >= minShares) Err.invalidArgument
  tokenTransferChecked pA c7 c3 c5 a0 maxA decA
  tokenTransferChecked pB c8 c4 c6 a0 maxB decB
  tokenMintToSigned c11 c9 c10 c2 (shares - locked) tagAuth (AccountView.keyPtr c1) bump
  storeU64 d offResA maxA
  storeU64 d offResB maxB
  storeU64 d offShares shares

end

set_option maxHeartbeats 8000000 in
/-- A first deposit from 2326 (the pool's words read, its supply 0) to its end, against `drest4f`. -/
theorem dphase4f {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB maxA maxB minShares : UInt64}
    {bump decA decB : UInt8}
    (hH : CpiSeesContents s.cpiHandler) (hK : CpiKeepsLens s.cpiHandler) (htA : tokenProg s pA = true) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : s.stackSp = 0x200001000) (hag : AgreeFrom inputStart E s)
    (hc0 : InInput a0) (hc1 : InInput c1) (hc2 : InInput c2) (hc3 : InInput c3) (hc4 : InInput c4)
    (hc5 : InInput c5) (hc6 : InInput c6) (hc7 : InInput c7) (hc8 : InInput c8) (hc9 : InInput c9)
    (hc10 : InInput c10) (hc11 : InInput c11) (hpA : InInput pA) (hpB : InInput pB)
    (hl0 : (s.readU64 (a0 + 80)).toNat ≤ 10485760) (hl2 : (s.readU64 (c2 + 80)).toNat ≤ 10485760)
    (hl3 : (s.readU64 (c3 + 80)).toNat ≤ 10485760) (hl4 : (s.readU64 (c4 + 80)).toNat ≤ 10485760)
    (hl5 : (s.readU64 (c5 + 80)).toNat ≤ 10485760) (hl6 : (s.readU64 (c6 + 80)).toNat ≤ 10485760)
    (hl7 : (s.readU64 (c7 + 80)).toNat ≤ 10485760) (hl8 : (s.readU64 (c8 + 80)).toNat ≤ 10485760)
    (hl9 : (s.readU64 (c9 + 80)).toNat ≤ 10485760) (hl10 : (s.readU64 (c10 + 80)).toNat ≤ 10485760)
    (hg0 : Gap s a0 c1) (hg1 : Gap s c1 c2) (hg2 : Gap s c2 c3) (hg3 : Gap s c3 c4) (hg4 : Gap s c4 c5)
    (hg5 : Gap s c5 c6) (hg6 : Gap s c6 c7) (hg7 : Gap s c7 c8) (hg8 : Gap s c8 c9) (hg9 : Gap s c9 c10)
    (hpAr : InInput pA) (hpBr : InInput pB) (hmA : maxA ≠ 0)
    (hl3' : (s.readU64 (c3 + 80)).toNat ≤ 10485760) (hl4' : (s.readU64 (c4 + 80)).toNat ≤ 10485760)
    (r7 : rg 7 = maxB) (r8 : rg 8 = maxA) (r9 : rg 9 = c1) (r10 : rg 10 = 0x200002000)
    (s0 : E.readU64 8589942488 = a0) (s2 : E.readU64 8589942592 = c2) (s3 : E.readU64 8589942512 = c3)
    (s4 : E.readU64 8589942536 = c4) (s5 : E.readU64 8589942584 = c5) (s6 : E.readU64 8589942576 = c6)
    (s7 : E.readU64 8589942568 = c7) (s8 : E.readU64 8589942560 = c8) (s9 : E.readU64 8589942552 = c9)
    (s10 : E.readU64 8589942544 = c10) (s11 : E.readU64 8589942504 = c11) (s12 : E.readU64 8589942520 = pA)
    (s13 : E.readU64 8589942528 = pB) (sm : E.readU64 8589942608 = minShares)
    (s20 : E.readU64 8589942480 = bump.toUInt64)
    (s21 : E.readU64 8589942472 = decA.toUInt64) (s22 : E.readU64 8589942464 = decB.toUInt64)
    (h : Halts is ⟨rg, 2326, [f], E⟩ o) :
    Fin f o (drest4f a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB maxA maxB minShares bump decA decB s) := by
  unfold drest4f
  have hin := inputStart.toNat_lt
  have hinN : inputStart.toNat = 17179869184 := rfl
  have hspN : s.stackSp.toNat = 8589938688 := by rw [hsp]; rfl
  sstep [checkMint_src]
  iterate 4 bstep [r7, r8, r9, r10, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22]
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) checkMint_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, r7, r8, r9, r10, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22,
    mintCode_agree hag hc3 hpAr hl3'] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  obtain ⟨hv1, he1⟩ := hQ1
  rw [hv1] at x1_0
  by_cases hk1 : mintCode s c3 pA = 0
  case neg =>
    simp only [hk1, ite_false] at he1; rw [he1] at h
    iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hk1]
    sstep [hk1]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x1_0, hk1]) (by simp only [after, fail_apply, andThen_err]; exact hag)
  simp only [hk1, ite_true] at he1; rw [he1] at h
  sstep [hk1, checkMint_src]
  have E8 : ∀ c k : UInt64, InInput c → k.toNat ≤ 2 ^ 20 → E.readU8 (c + k) = s.readU8 (c + k) := fun c k hc hk =>
    readU8_agree hag (inIn_add hc k hk).1
  iterate 7 bstep [hk1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22, E8]
  obtain ⟨v2, e2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
    call_step (by simp) checkMint_does (by simp) trivial h
  simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
  have hag1 : AgreeFrom inputStart (E.writeU64 8589942776 (s.readU8 (c3 + 132)).toUInt64) s := by agree_tac hag
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, r7, r8, r9, r10, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22,
    mintCode_agree hag1 hc4 hpBr hl4'] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
  obtain ⟨hv2, he2⟩ := hQ2
  rw [hv2] at x2_0
  by_cases hk2 : mintCode s c4 pB = 0
  case neg =>
    simp only [hk2, ite_false] at he2; rw [he2] at h
    iterate 1 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, hk2]
    sstep [hk2]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, x2_0, hk2]) (by simp only [after, fail_apply, andThen_err]; exact hag1)
  simp only [hk2, ite_true] at he2; rw [he2] at h
  have hag2 : AgreeFrom inputStart ((E.writeU64 8589942776 (s.readU8 (c3 + 132)).toUInt64).writeU64 8589942776
      (s.readU8 (c4 + 132)).toUInt64) s := by agree_tac hag
  iterate 4 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, hk2, Kit.readU64_writeU64_same, readU8_agree hag1, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22, E8]
  by_cases hda : s.readU8 (c3 + 132) = decA
  case neg =>
    iterate 1 bstep [hda, u8_toU64_inj]
    have : (s.readU8 (c3 + 132) == decA) = false := by simpa using hda
    sstep [hk2, this]
    exact fin_exit (pc := 2461) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; exact hag2)
  rw [hda] at hag2
  iterate 2 bstep [hda, u8_toU64_inj, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22]
  by_cases hdb : s.readU8 (c4 + 132) = decB
  case neg =>
    iterate 1 bstep [hdb, u8_toU64_inj]
    have : (s.readU8 (c4 + 132) == decB) = false := by simpa using hdb
    sstep [hk2, hda, this]
    exact fin_exit (pc := 2461) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; exact hag2)
  rw [hdb] at hag2
  sstep [hk2, hda, hdb, beq_self_eq_true, Bool.and_self, LeanAmm.locked]
  iterate 5 bstep [hdb, u8_toU64_inj, hmA, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10]
  generalize hE2 : (E.writeU64 8589942776 decA.toUInt64).writeU64 8589942776 decB.toUInt64 = E2 at h hag2
  obtain ⟨rg6, h, y6, y7, y8, y9, y10⟩ : ∃ rg6 : Nat → UInt64, Halts is ⟨rg6, 2364, [f], E2⟩ o ∧
      rg6 6 = LeanAmm.firstShares maxA maxB ∧ rg6 7 = maxB ∧ rg6 8 = maxA ∧ rg6 9 = c1 ∧ rg6 10 = 0x200002000 := by
    by_cases hfs : maxB ≤ 18446744073709551615 / maxA
    · iterate 2 bstep [hfs, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10]
      obtain ⟨w1, ew1, rw1, hW1, y1_0, y1_6, y1_7, y1_8, y1_9, y1_10, h⟩ :=
        call_step (by simp) isqrt64_does (by simp) trivial h
      obtain ⟨hw1, hew1⟩ := hW1
      rw [hew1] at h
      simp only [set_apply] at hw1 y1_0 y1_6 y1_7 y1_8 y1_9 y1_10
      simp [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10] at hw1 y1_6 y1_7 y1_8 y1_9 y1_10
      iterate 2 bstep [y1_0, y1_6, y1_7, y1_8, y1_9, y1_10]
      exact ⟨_, h, by simp [set_apply, y1_0, hw1, LeanAmm.firstShares, hfs], by simp [set_apply, y1_7],
        by simp [set_apply, y1_8], by simp [set_apply, y1_9], by simp [set_apply, y1_10]⟩
    · iterate 1 bstep [hfs, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10]
      obtain ⟨w1, ew1, rw1, hW1, y1_0, y1_6, y1_7, y1_8, y1_9, y1_10, h⟩ :=
        call_step (by simp) isqrt64_does (by simp) trivial h
      obtain ⟨hw1, hew1⟩ := hW1
      rw [hew1] at h
      simp only [set_apply] at hw1 y1_0 y1_6 y1_7 y1_8 y1_9 y1_10
      simp [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10] at hw1 y1_6 y1_7 y1_8 y1_9 y1_10
      iterate 2 bstep [y1_0, y1_6, y1_7, y1_8, y1_9, y1_10]
      obtain ⟨w2, ew2, rw2, hW2, y2_0, y2_6, y2_7, y2_8, y2_9, y2_10, h⟩ :=
        call_step (by simp) isqrt64_does (by simp) trivial h
      obtain ⟨hw2, hew2⟩ := hW2
      rw [hew2] at h
      simp only [set_apply] at hw2 y2_0 y2_6 y2_7 y2_8 y2_9 y2_10
      simp [y1_0, y1_6, y1_7, y1_8, y1_9, y1_10] at hw2 y2_6 y2_7 y2_8 y2_9 y2_10
      iterate 3 bstep [y2_0, y2_6, y2_7, y2_8, y2_9, y2_10]
      exact ⟨_, h, by simp [set_apply, y2_0, y2_6, hw1, hw2, LeanAmm.firstShares, hfs, y1_0], by simp [set_apply, y2_7],
        by simp [set_apply, y2_8], by simp [set_apply, y2_9], by simp [set_apply, y2_10]⟩
  generalize hshv : LeanAmm.firstShares maxA maxB = shares at *
  have hsm : shares + 18446744073709550616 = shares - 1000 := by rw [UInt64.sub_eq_add_neg]; rfl
  bstep [y6, y7, y8, y9, y10]
  by_cases hsg : 1000 < shares
  case neg =>
    iterate 3 bstep [hsg]
    sstep [hsg]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; exact hag2)
  sstep [hsg]
  iterate 6 bstep [hsg, y6, y7, y8, y9, y10, hsm, Kit.readU64_writeU64_same, rdlit64, (by rw [← hE2]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, sm] : E2.readU64 8589942608 = minShares)]
  by_cases hmn : minShares ≤ shares - 1000
  case neg =>
    iterate 3 bstep [hmn]
    sstep [hmn]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag2)
  sstep [hmn]
  simp only [hmn, ite_true] at h
  have key := dphase5f (s := s) (payA := maxA) (payB := maxB) (shares := shares - 1000) (newSupply := shares)
    (bump := bump) (decA := decA) (decB := decB) hH hK htA
    (by simp only [writeU64_cpiHandler]; rw [← hE2]; simp only [writeU64_cpiHandler]; exact hcpi)
    (by omega) (by omega) (by agree_tac hag2) hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hpA hpB
    hl0 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9
    (by simp [set_apply, y9]) (by simp [set_apply, y10])
    (by rw [← hE2]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22]) (by rw [← hE2]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22]) (by rw [← hE2]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22]) (by rw [← hE2]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22]) (by rw [← hE2]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22]) (by rw [← hE2]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22]) (by rw [← hE2]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22]) (by rw [← hE2]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22]) (by rw [← hE2]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22]) (by rw [← hE2]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22]) (by rw [← hE2]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22]) (by rw [← hE2]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22]) (by rw [← hE2]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same])
    (by simp [set_apply, y6]) (by simp [set_apply, y7]) (by simp [set_apply, y8])
    (by rw [← hE2]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22]) (by rw [← hE2]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22]) (by rw [← hE2]; simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, sm, s20, s21, s22])
    h
  unfold drest5 at key
  sstep_at key
  exact key

end Spec.Amm
