import AmmSpec.Amm.DepLemmas
import AmmSpec.Amm.WithdrawP4

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- A deposit's source from its first transfer (`LeanAmm.deposit`'s text from there, either branch). -/
def drest5 (a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB : UInt64) (payA payB shares newA newB newSupply : UInt64)
    (bump decA decB : UInt8) : SolanaM Unit := do
  let d := AccountView.dataPtr c1
  tokenTransferChecked pA c7 c3 c5 a0 payA decA
  tokenTransferChecked pB c8 c4 c6 a0 payB decB
  tokenMintToSigned c11 c9 c10 c2 shares tagAuth (AccountView.keyPtr c1) bump
  storeU64 d offResA newA
  storeU64 d offResB newB
  storeU64 d offShares newSupply

end

/-- What a source transfer passed `[src, mint, dst, auth]` from `b` keeps: the length of an account `w` apart from all
four. -/
theorem keep4 {tp b amt sig w : UInt64} {dec : UInt8} {S : SvmState} {x0 x1 x2 x3 : UInt64}
    (hsp : 1024 ≤ S.stackSp.toNat) (hsp' : S.stackSp.toNat ≤ inputStart.toNat) (hw : InInput w)
    (a0 : S.readU64 (b + 0) = x0) (a1 : S.readU64 (b + 8) = x1) (a2 : S.readU64 (b + 16) = x2)
    (a3 : S.readU64 (b + 24) = x3)
    (i0 : InInput x0) (i1 : InInput x1) (i2 : InInput x2) (i3 : InInput x3)
    (l0 : (S.readU64 (x0 + 80)).toNat ≤ 10485760) (l1 : (S.readU64 (x1 + 80)).toNat ≤ 10485760)
    (l2 : (S.readU64 (x2 + 80)).toNat ≤ 10485760) (l3 : (S.readU64 (x3 + 80)).toNat ≤ 10485760)
    (w0 : ∀ a : UInt64, w.toNat + 80 ≤ a.toNat → a.toNat < w.toNat + 88 → Away S a x0)
    (w1 : ∀ a : UInt64, w.toNat + 80 ≤ a.toNat → a.toNat < w.toNat + 88 → Away S a x1)
    (w2 : ∀ a : UInt64, w.toNat + 80 ≤ a.toNat → a.toNat < w.toNat + 88 → Away S a x2)
    (w3 : ∀ a : UInt64, w.toNat + 80 ≤ a.toNat → a.toNat < w.toNat + 88 → Away S a x3) :
    (after (Kit.cpiExecTC tp b amt dec sig S)).readU64 (w + 80) = S.readU64 (w + 80) :=
  keep_len hsp hsp' hw fun k hk => by
    rcases lt4_cases hk with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceMul]
    · exact ⟨by rw [a0]; exact i0, by rw [a0]; exact l0, fun a h1 h2 => by rw [a0]; exact w0 a h1 h2⟩
    · exact ⟨by rw [a1]; exact i1, by rw [a1]; exact l1, fun a h1 h2 => by rw [a1]; exact w1 a h1 h2⟩
    · exact ⟨by rw [a2]; exact i2, by rw [a2]; exact l2, fun a h1 h2 => by rw [a2]; exact w2 a h1 h2⟩
    · exact ⟨by rw [a3]; exact i3, by rw [a3]; exact l3, fun a h1 h2 => by rw [a3]; exact w3 a h1 h2⟩

set_option maxHeartbeats 4000000 in
/-- A deposit's normal branch from 2246 (its amounts worked out and checked) to its end, against `drest5`: the two
transfers, the signed mint and the pool's stores. -/
theorem dphase5n {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB payA payB shares newA newB newSupply : UInt64}
    {bump decA decB : UInt8}
    (hH : CpiSeesContents s.cpiHandler) (hK : CpiKeepsLens s.cpiHandler) (htA : tokenProg s pA = true) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : 0x200001000 - 64 ≤ s.stackSp.toNat) (hsp' : s.stackSp.toNat ≤ 0x200001000)
    (hag : AgreeFrom inputStart E s)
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
    (r9 : rg 9 = c1) (r10 : rg 10 = 0x200002000)
    (s0 : E.readU64 8589942488 = a0) (s2 : E.readU64 8589942592 = c2) (s3 : E.readU64 8589942512 = c3)
    (s4 : E.readU64 8589942536 = c4) (s5 : E.readU64 8589942584 = c5) (s6 : E.readU64 8589942576 = c6)
    (s7 : E.readU64 8589942568 = c7) (s8 : E.readU64 8589942560 = c8) (s9 : E.readU64 8589942552 = c9)
    (s10 : E.readU64 8589942544 = c10) (s11 : E.readU64 8589942504 = c11) (s12 : E.readU64 8589942520 = pA)
    (s13 : E.readU64 8589942528 = pB) (s14 : E.readU64 8589942448 = payA) (s15 : E.readU64 8589942440 = payB)
    (s16 : E.readU64 8589942456 = shares) (s17 : E.readU64 8589942432 = newA) (s18 : E.readU64 8589942600 = newB)
    (s19 : E.readU64 8589942496 = newSupply) (s20 : E.readU64 8589942480 = bump.toUInt64)
    (s21 : E.readU64 8589942472 = decA.toUInt64) (s22 : E.readU64 8589942464 = decB.toUInt64)
    (h : Halts is ⟨rg, 2246, [f], E⟩ o) :
    Fin f o (drest5 a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB payA payB shares newA newB newSupply bump decA decB s) := by
  unfold drest5
  have hin := inputStart.toNat_lt
  have hinN : inputStart.toNat = 17179869184 := rfl
  have hs0 : s.stackSp.toNat ≤ inputStart.toNat := by omega
  have g23 := hg2; have g24 := Gap.trans g23 hg3; have g25 := Gap.trans g24 hg4; have g26 := Gap.trans g25 hg5
  have g27 := Gap.trans g26 hg6; have g28 := Gap.trans g27 hg7; have g29 := Gap.trans g28 hg8
  have g2t := Gap.trans g29 hg9
  have g34 := hg3; have g35 := Gap.trans g34 hg4; have g36 := Gap.trans g35 hg5; have g37 := Gap.trans g36 hg6
  have g38 := Gap.trans g37 hg7; have g39 := Gap.trans g38 hg8; have g3t := Gap.trans g39 hg9
  have g45 := hg4; have g46 := Gap.trans g45 hg5; have g47 := Gap.trans g46 hg6; have g48 := Gap.trans g47 hg7
  have g49 := Gap.trans g48 hg8; have g4t := Gap.trans g49 hg9
  have g56 := hg5; have g57 := Gap.trans g56 hg6; have g58 := Gap.trans g57 hg7; have g59 := Gap.trans g58 hg8
  have g5t := Gap.trans g59 hg9
  have g67 := hg6; have g68 := Gap.trans g67 hg7; have g69 := Gap.trans g68 hg8; have g6t := Gap.trans g69 hg9
  have g78 := hg7; have g79 := Gap.trans g78 hg8; have g7t := Gap.trans g79 hg9
  have g89 := hg8; have g8t := Gap.trans g89 hg9
  have g02 := Gap.trans hg0 hg1; have g03 := Gap.trans g02 g23; have g04 := Gap.trans g02 g24
  have g05 := Gap.trans g02 g25; have g06 := Gap.trans g02 g26; have g07 := Gap.trans g02 g27
  have g08 := Gap.trans g02 g28; have g09 := Gap.trans g02 g29; have g0t := Gap.trans g02 g2t
  -- the first transfer
  sstep []
  rw [ttc_src]
  generalize hb1 : s.stackSp - 32 = b1 at *
  have hb1N : b1.toNat + 32 = s.stackSp.toNat := by
    rw [← hb1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hbr1 : b1.toNat + 4096 < 2 ^ 64 := by omega
  iterate 15 bstep [r9, r10, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22]
  generalize hS1 : (((({ s with stackSp := b1 } : SvmState).writeU64 (b1 + 0) c7).writeU64 (b1 + 8) c3).writeU64 (b1 + 16) c5).writeU64 (b1 + 24) a0 = S1 at *
  have hS1s : AgreeFrom inputStart S1 s := by
    rw [← hS1]
    refine ((((AgreeFrom.refl _ s).setStackSp b1).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_ |>.write64_left _ ?_ <;>
      (rw [UInt64.toNat_add]; simp; omega)
  have hS1c : S1.cpiHandler = s.cpiHandler := by rw [← hS1]; rfl
  have hS1p : S1.stackSp = b1 := by rw [← hS1]; rfl
  have q0 : S1.readU64 (b1 + 0) = c7 := by
    rw [← hS1]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.readU64_writeU64_same]
  have q1 : S1.readU64 (b1 + 8) = c3 := by
    rw [← hS1]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.readU64_writeU64_same]
  have q2 : S1.readU64 (b1 + 16) = c5 := by
    rw [← hS1]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.readU64_writeU64_same]
  have q3 : S1.readU64 (b1 + 24) = a0 := by
    rw [← hS1]; simp (disch := first | decide | assumption) only [Kit.readU64_writeU64_same]
  have q0' : S1.readU64 b1 = c7 := by have e : b1 + 0 = b1 := UInt64.add_zero _; rw [← e]; exact q0
  obtain ⟨env1, ⟨rgR, e0, e6, e7, e8, e9, e10, h⟩, hagT, hetaT, hfrT⟩ :=
    transfer_refines _ _ _ _ S1 _ b1 0 (by simp) (by rw [hS1c]; exact hH)
      (by simp only [writeU64_cpiHandler]; rw [hS1c]; exact hcpi)
      ((by agree_tac hag : AgreeFrom inputStart _ s).trans hS1s.symm)
      (by
        intro k hk
        rcases lt4_cases hk with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceMul]
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, q0'], by rw [q0]; exact hc7.1,
            by rw [q0]; exact hc7.2, by rw [q0]; exact len_agree hS1s hc7 hl7⟩
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, q1], by rw [q1]; exact hc3.1,
            by rw [q1]; exact hc3.2, by rw [q1]; exact len_agree hS1s hc3 hl3⟩
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, q2], by rw [q2]; exact hc5.1,
            by rw [q2]; exact hc5.2, by rw [q2]; exact len_agree hS1s hc5 hl5⟩
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, q3], by rw [q3]; exact hc0.1,
            by rw [q3]; exact hc0.2, by rw [q3]; exact len_agree hS1s hc0 hl0⟩)
      (by simp [set_apply]) (by simp [set_apply]; exact hpA.1) (by simp [set_apply]; exact hpA.2) (by simp [set_apply])
      (by simp [set_apply, inputStart]) (by simp [set_apply, inputStart]) (by simp [set_apply]) (by rw [hS1p]; omega) (by rw [hS1p]; omega) h
  simp only [set_apply] at e0 e6 e7 e8 e9 e10 hagT hfrT
  simp at e0 e6 e7 e8 e9 e10 hagT hfrT
  rcases cpiExecTC_cases pA b1 payA decA 0 S1 with ⟨⟨hok, hk0⟩ | ⟨herr, hkne⟩, hcA, hspA⟩
  case inr =>
    rw [herr]
    iterate 3 bstep [e0, e6, e7, e8, e9, e10, hkne]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, e0]) (by simp only [after]; exact hagT)
  rw [hok]
  simp only [andThen_ok]
  have ls1 : ∀ w : UInt64, InInput w → S1.readU64 (w + 80) = s.readU64 (w + 80) := fun w hw =>
    readU64_agree hS1s (inIn_add hw 80 (by decide)).1 (by have := inIn_add hw 80 (by decide); omega)
  have hS1a : 1024 ≤ S1.stackSp.toNat := by rw [hS1p]; omega
  have hS1b : S1.stackSp.toNat ≤ inputStart.toNat := by rw [hS1p]; omega
  have K1 := fun (w : UInt64) (hw : InInput w) w0 w1 w2 w3 =>
    keep4 (tp := pA) (amt := payA) (dec := decA) (sig := 0) hS1a hS1b hw q0 q1 q2 q3 hc7 hc3 hc5 hc0
      (by rw [ls1 _ hc7]; exact hl7) (by rw [ls1 _ hc3]; exact hl3) (by rw [ls1 _ hc5]; exact hl5)
      (by rw [ls1 _ hc0]; exact hl0) w0 w1 w2 w3
  have k8 := K1 c8 hc8 (fun a h1 h2 => away_lt (gap_len (ls1 _ hc7) g78) h1) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc3) g38) h1)
    (fun a h1 h2 => away_lt (gap_len (ls1 _ hc5) g58) h1) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc0) g08) h1)
  have k4 := K1 c4 hc4 (fun a h1 h2 => away_gt (gap_len (ls1 _ hc4) g47) h2) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc3) g34) h1)
    (fun a h1 h2 => away_gt (gap_len (ls1 _ hc4) g45) h2) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc0) g04) h1)
  have k6 := K1 c6 hc6 (fun a h1 h2 => away_gt (gap_len (ls1 _ hc6) g67) h2) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc3) g36) h1)
    (fun a h1 h2 => away_lt (gap_len (ls1 _ hc5) g56) h1) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc0) g06) h1)
  have k9 := K1 c9 hc9 (fun a h1 h2 => away_lt (gap_len (ls1 _ hc7) g79) h1) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc3) g39) h1)
    (fun a h1 h2 => away_lt (gap_len (ls1 _ hc5) g59) h1) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc0) g09) h1)
  have kt := K1 c10 hc10 (fun a h1 h2 => away_lt (gap_len (ls1 _ hc7) g7t) h1) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc3) g3t) h1)
    (fun a h1 h2 => away_lt (gap_len (ls1 _ hc5) g5t) h1) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc0) g0t) h1)
  have k2 := K1 c2 hc2 (fun a h1 h2 => away_gt (gap_len (ls1 _ hc2) g27) h2) (fun a h1 h2 => away_gt (gap_len (ls1 _ hc2) g23) h2)
    (fun a h1 h2 => away_gt (gap_len (ls1 _ hc2) g25) h2) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc0) g02) h1)
  have ka := tc_len_kept (tp := pA) (amt := payA) (dec := decA) (sig := 0) (y := a0) 3 (by decide)
    (by rw [hS1c]; exact hK) (by rw [tokenProg_agree hS1s hpA]; exact htA) hpA hS1a hS1b (by simpa using q3) fun k hk => by
      rcases lt4_cases hk with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceMul]
      · exact ⟨by rw [q0]; exact hc7, by rw [q0, ls1 _ hc7]; exact hl7, fun _ a h1 h2 => by rw [q0]; exact away_gt (gap_len (ls1 _ hc0) g07) h2⟩
      · exact ⟨by rw [q1]; exact hc3, by rw [q1, ls1 _ hc3]; exact hl3, fun _ a h1 h2 => by rw [q1]; exact away_gt (gap_len (ls1 _ hc0) g03) h2⟩
      · exact ⟨by rw [q2]; exact hc5, by rw [q2, ls1 _ hc5]; exact hl5, fun _ a h1 h2 => by rw [q2]; exact away_gt (gap_len (ls1 _ hc0) g05) h2⟩
      · exact ⟨by rw [q3]; exact hc0, by rw [q3, ls1 _ hc0]; exact hl0, fun e => absurd rfl e⟩
  generalize hT1 : after (Kit.cpiExecTC pA b1 payA decA 0 S1) = T1 at *
  rw [hS1p] at hspA
  have lT : ∀ w : UInt64, InInput w → T1.readU64 (w + 80) = S1.readU64 (w + 80) → T1.readU64 (w + 80) = s.readU64 (w + 80) :=
    fun w hw e => e.trans (ls1 w hw)
  replace k8 := lT _ hc8 k8; replace k4 := lT _ hc4 k4; replace k6 := lT _ hc6 k6; replace k9 := lT _ hc9 k9
  replace kt := lT _ hc10 kt; replace k2 := lT _ hc2 k2; replace ka := lT _ hc0 ka
  -- the frame's words the rest reads, through the first transfer
  have u : ∀ (A v : UInt64), A.toNat + 8 + 384 ≤ 8589946880 → A.toNat + 8 ≤ 8589942744 → E.readU64 A = v →
      env1.readU64 A = v := by
    intro A v h1 h2 he; rw [fr_rd hfrT A h1]
    simp (disch := first | decide | addr_omega) only [rdlit64]; exact he
  have u0 := u _ _ (by decide) (by decide) s0; have u2 := u _ _ (by decide) (by decide) s2; have u4 := u _ _ (by decide) (by decide) s4
  have u6 := u _ _ (by decide) (by decide) s6; have u8 := u _ _ (by decide) (by decide) s8; have u9 := u _ _ (by decide) (by decide) s9
  have u10 := u _ _ (by decide) (by decide) s10; have u11 := u _ _ (by decide) (by decide) s11; have u13 := u _ _ (by decide) (by decide) s13
  have u15 := u _ _ (by decide) (by decide) s15; have u16 := u _ _ (by decide) (by decide) s16; have u17 := u _ _ (by decide) (by decide) s17
  have u18 := u _ _ (by decide) (by decide) s18; have u19 := u _ _ (by decide) (by decide) s19; have u20 := u _ _ (by decide) (by decide) s20
  have u22 := u _ _ (by decide) (by decide) s22
  clear u
  -- the second transfer
  sstep []
  rw [ttc_src]
  have hT1N : T1.stackSp.toNat = b1.toNat - 344 := by
    rw [hspA, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp
  generalize hb2 : T1.stackSp - 32 = b2 at *
  have hb2N : b2.toNat + 32 = T1.stackSp.toNat := by
    rw [← hb2, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hbr2 : b2.toNat + 4096 < 2 ^ 64 := by omega
  iterate 17 bstep [e0, e6, e7, e8, e9, e10, hk0, u0, u2, u4, u6, u8, u9, u10, u11, u13, u15, u16, u17, u18, u19, u20, u22]
  generalize hS2 : (((({ T1 with stackSp := b2 } : SvmState).writeU64 (b2 + 0) c8).writeU64 (b2 + 8) c4).writeU64 (b2 + 16) c6).writeU64 (b2 + 24) a0 = S2 at *
  have hS2s : AgreeFrom inputStart S2 T1 := by
    rw [← hS2]
    refine ((((AgreeFrom.refl _ T1).setStackSp b2).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_ |>.write64_left _ ?_ <;>
      (rw [UInt64.toNat_add]; simp; omega)
  have hS2c : S2.cpiHandler = T1.cpiHandler := by rw [← hS2]; rfl
  have hS2p : S2.stackSp = b2 := by rw [← hS2]; rfl
  have p0 : S2.readU64 (b2 + 0) = c8 := by
    rw [← hS2]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.readU64_writeU64_same]
  have p1 : S2.readU64 (b2 + 8) = c4 := by
    rw [← hS2]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.readU64_writeU64_same]
  have p2 : S2.readU64 (b2 + 16) = c6 := by
    rw [← hS2]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.readU64_writeU64_same]
  have p3 : S2.readU64 (b2 + 24) = a0 := by
    rw [← hS2]; simp (disch := first | decide | assumption) only [Kit.readU64_writeU64_same]
  have p0' : S2.readU64 b2 = c8 := by have e : b2 + 0 = b2 := UInt64.add_zero _; rw [← e]; exact p0
  have ls2 : ∀ w : UInt64, InInput w → S2.readU64 (w + 80) = T1.readU64 (w + 80) := fun w hw =>
    readU64_agree hS2s (inIn_add hw 80 (by decide)).1 (by have := inIn_add hw 80 (by decide); omega)
  obtain ⟨env2, ⟨rgS, f0, f6, f7, f8, f9, f10, h⟩, hagT2, hetaT2, hfrT2⟩ :=
    transfer_refines _ _ _ _ S2 _ b2 0 (by simp) (by rw [hS2c, hcA, hS1c]; exact hH)
      (by simp only [writeU64_cpiHandler]; rw [hS2c, hcA, hS1c, ← hetaT]; exact hcpi)
      ((by agree_tac hagT : AgreeFrom inputStart _ T1).trans hS2s.symm)
      (by
        intro k hk
        rcases lt4_cases hk with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceMul]
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, p0'], by rw [p0]; exact hc8.1,
            by rw [p0]; exact hc8.2, by rw [p0, ls2 _ hc8, k8]; exact hl8⟩
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, p1], by rw [p1]; exact hc4.1,
            by rw [p1]; exact hc4.2, by rw [p1, ls2 _ hc4, k4]; exact hl4⟩
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, p2], by rw [p2]; exact hc6.1,
            by rw [p2]; exact hc6.2, by rw [p2, ls2 _ hc6, k6]; exact hl6⟩
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, p3], by rw [p3]; exact hc0.1,
            by rw [p3]; exact hc0.2, by rw [p3, ls2 _ hc0, ka]; exact hl0⟩)
      (by simp [set_apply]) (by simp [set_apply]; exact hpB.1) (by simp [set_apply]; exact hpB.2) (by simp [set_apply])
      (by simp [set_apply, inputStart]) (by simp [set_apply, inputStart]) (by simp [set_apply]) (by rw [hS2p]; omega) (by rw [hS2p]; omega) h
  simp only [set_apply] at f0 f6 f7 f8 f9 f10 hagT2 hfrT2
  simp at f0 f6 f7 f8 f9 f10 hagT2 hfrT2
  rcases cpiExecTC_cases pB b2 payB decB 0 S2 with ⟨⟨hok2, hk2⟩ | ⟨herr2, hkne2⟩, hcB, hspB⟩
  case inr =>
    rw [herr2]
    iterate 3 bstep [f0, f6, f7, f8, f9, f10, hkne2]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, f0]) (by simp only [after]; exact hagT2)
  rw [hok2]
  simp only [andThen_ok]
  have hS2a : 1024 ≤ S2.stackSp.toNat := by rw [hS2p]; omega
  have hS2b : S2.stackSp.toNat ≤ inputStart.toNat := by rw [hS2p]; omega
  have ls2' : ∀ w : UInt64, InInput w → T1.readU64 (w + 80) = s.readU64 (w + 80) →
      S2.readU64 (w + 80) = s.readU64 (w + 80) := fun w hw e => (ls2 w hw).trans e
  have K2 := fun (w : UInt64) (hw : InInput w) w0 w1 w2 w3 =>
    keep4 (tp := pB) (amt := payB) (dec := decB) (sig := 0) hS2a hS2b hw p0 p1 p2 p3 hc8 hc4 hc6 hc0
      (by rw [ls2' _ hc8 k8]; exact hl8) (by rw [ls2' _ hc4 k4]; exact hl4) (by rw [ls2' _ hc6 k6]; exact hl6)
      (by rw [ls2' _ hc0 ka]; exact hl0) w0 w1 w2 w3
  have j9 := K2 c9 hc9 (fun a h1 h2 => away_lt (gap_len (ls2' _ hc8 k8) g89) h1)
    (fun a h1 h2 => away_lt (gap_len (ls2' _ hc4 k4) g49) h1)
    (fun a h1 h2 => away_lt (gap_len (ls2' _ hc6 k6) g69) h1) (fun a h1 h2 => away_lt (gap_len (ls2' _ hc0 ka) g09) h1)
  have jt := K2 c10 hc10 (fun a h1 h2 => away_lt (gap_len (ls2' _ hc8 k8) g8t) h1)
    (fun a h1 h2 => away_lt (gap_len (ls2' _ hc4 k4) g4t) h1)
    (fun a h1 h2 => away_lt (gap_len (ls2' _ hc6 k6) g6t) h1) (fun a h1 h2 => away_lt (gap_len (ls2' _ hc0 ka) g0t) h1)
  have j2 := K2 c2 hc2 (fun a h1 h2 => away_gt (gap_len (ls2' _ hc2 k2) g28) h2)
    (fun a h1 h2 => away_gt (gap_len (ls2' _ hc2 k2) g24) h2)
    (fun a h1 h2 => away_gt (gap_len (ls2' _ hc2 k2) g26) h2) (fun a h1 h2 => away_lt (gap_len (ls2' _ hc0 ka) g02) h1)
  replace j9 := j9.trans (ls2' _ hc9 k9); replace jt := jt.trans (ls2' _ hc10 kt); replace j2 := j2.trans (ls2' _ hc2 k2)
  generalize hT2 : after (Kit.cpiExecTC pB b2 payB decB 0 S2) = T2 at *
  rw [hS2p] at hspB
  have v : ∀ (A v : UInt64), A.toNat + 8 + 384 ≤ 8589946880 → A.toNat + 8 ≤ 8589942712 → env1.readU64 A = v →
      env2.readU64 A = v := by
    intro A v h1 h2 he; rw [fr_rd hfrT2 A h1]
    simp (disch := first | decide | addr_omega) only [rdlit64]; exact he
  have v2 := v _ _ (by decide) (by decide) u2; have v9 := v _ _ (by decide) (by decide) u9
  have v10 := v _ _ (by decide) (by decide) u10; have v11 := v _ _ (by decide) (by decide) u11
  have v16 := v _ _ (by decide) (by decide) u16; have v17 := v _ _ (by decide) (by decide) u17
  have v18 := v _ _ (by decide) (by decide) u18; have v19 := v _ _ (by decide) (by decide) u19
  have v20 := v _ _ (by decide) (by decide) u20
  clear v
  -- the signed mint
  iterate 34 bstep [f0, f6, f7, f8, f9, f10, hk2, v2, v9, v10, v11, v16, v17, v18, v19, v20]
  sstep [AccountView.keyPtr, ABI.accKeyOffset]
  have hT2N : T2.stackSp.toNat = b2.toNat - 344 := by
    rw [hspB, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp
  obtain ⟨S3, hS3eq, hS3c, hS3p, hS3a, a0', a1', a2', l1, l2, l3, l4, l5, l6, l7, l8, m0, m1, m2, m3, m4⟩ :=
    tmts_facts c11 c9 c10 c2 shares LeanAmm.tagAuth (c1 + 8) bump T2 (by omega) (by omega)
  rw [hS3eq]
  have hb3N : (T2.stackSp - 104).toNat + 104 = T2.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  generalize hb3 : T2.stackSp - 104 = b3 at *
  bstep [f0, f6, f7, f8, f9, f10]
  gen_env_as h E3 hE3
  have hc188 : inputStart.toNat ≤ (c1 + 8).toNat ∧ (c1 + 8).toNat + 32 < 2 ^ 64 := by
    have := inIn_add hc1 8 (by decide); omega
  have g1 : memReadU64 E3.mem (8589942608 + 88) = 8589942608 + 40 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g2 : memReadU64 E3.mem (8589942608 + 96) = 3 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g3 : memReadU64 E3.mem (8589942608 + 40) = 8589942608 + 32 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g4 : memReadU64 E3.mem (8589942608 + 48) = 4 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g5 : memReadU64 E3.mem (8589942608 + 56) = c1 + 8 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g6 : memReadU64 E3.mem (8589942608 + 64) = 32 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g7 : memReadU64 E3.mem (8589942608 + 72) = 8589942608 + 36 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g8 : memReadU64 E3.mem (8589942608 + 80) = 1 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have n0 : E3.mem (8589942608 + 32) = 97 := by
    rw [← hE3]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have n1 : E3.mem (8589942608 + 33) = 117 := by
    rw [← hE3]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have n2 : E3.mem (8589942608 + 34) = 116 := by
    rw [← hE3]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have n3 : E3.mem (8589942608 + 35) = 104 := by
    rw [← hE3]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have n4 : E3.mem (8589942608 + 36) = bump := by
    rw [← hE3]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_self]
  have m0' : S3.mem (b3 + 32) = 97 := by rw [m0]; decide
  have m1' : S3.mem (b3 + 33) = 117 := by rw [m1]; decide
  have m2' : S3.mem (b3 + 34) = 116 := by rw [m2]; decide
  have m3' : S3.mem (b3 + 35) = 104 := by rw [m3]; decide
  have e1 : env1.cpiHandler = E.cpiHandler := by
    have := congrArg SvmState.cpiHandler hetaT; simp only [writeU64_cpiHandler] at this; exact this.symm
  have e2 : env2.cpiHandler = E.cpiHandler := by
    have := congrArg SvmState.cpiHandler hetaT2; simp only [writeU64_cpiHandler] at this; rw [← this, e1]
  have hE3c : E3.cpiHandler = S3.cpiHandler := by
    rw [← hE3]; simp only [writeU64_cpiHandler, writeU32_cpiHandler, writeU8_cpiHandler]
    rw [e2, hcpi, hS3c, hcB, hS2c, hcA, hS1c]
  have hb38 : (b3 + 8).toNat = b3.toNat + 8 := by rw [UInt64.toNat_add]; simp; omega
  have hagE3 : AgreeFrom inputStart E3 S3 := by
    rw [← hE3]; refine AgreeFrom.trans ?_ hS3a.symm; agree_tac hagT2
  have ls3 : ∀ w : UInt64, InInput w → T2.readU64 (w + 80) = s.readU64 (w + 80) →
      (s.readU64 (w + 80)).toNat ≤ 10485760 → (S3.readU64 (w + 80)).toNat ≤ 10485760 := fun w hw he hl =>
    len_agree hS3a hw (by rw [he]; exact hl)
  obtain ⟨env3, ⟨rgU, w0, w6, w7, w8, w9, w10, h⟩, hagT3, hetaT3, hfrT3⟩ :=
    mint_refines _ _ _ _ S3 _ (b3 + 8) (b3 + 88) (by simp) (by rw [hS3c, hcB, hS2c, hcA, hS1c]; exact hH) hE3c hagE3
      (by
        intro k hk
        have : k = 0 ∨ k = 1 ∨ k = 2 := by
          have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
          rcases (by omega : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2) with h | h | h <;> simp [← UInt64.toNat_inj, h]
        rcases this with rfl | rfl | rfl <;> simp only [UInt64.reduceMul, UInt64.add_zero, UInt64.add_assoc, UInt64.reduceAdd]
        · refine ⟨?_, by rw [a0']; exact hc9, by rw [a0']; exact ls3 _ hc9 j9 hl9⟩
          rw [a0', ← hE3]; simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
        · refine ⟨?_, by rw [a1']; exact hc10, by rw [a1']; exact ls3 _ hc10 jt hl10⟩
          rw [a1', ← hE3]; simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
        · refine ⟨?_, by rw [a2']; exact hc2, by rw [a2']; exact ls3 _ hc2 j2 hl2⟩
          rw [a2', ← hE3]; simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32])
      (by simp [set_apply]) (by simp [set_apply]; exact hc11)
      (by
        simp only [set_apply]; simp only [show (4 : Nat) ≠ 10 from by decide, show (4 : Nat) ≠ 1 from by decide,
          show (4 : Nat) ≠ 5 from by decide, show (4 : Nat) ≠ 3 from by decide, show (4 : Nat) ≠ 2 from by decide,
          ite_true, ite_false]
        show seedView E3.mem (8589942608 + 88) 1 = _
        rw [seedView_layout g1 g2 g3 g4 g5 g6 g7 g8 n0 n1 n2 n3 n4,
          seedView_layout l1 l2 l3 l4 l5 l6 l7 l8 m0' m1' m2' m3' m4, bytes_agree hagE3 hc188.1 (by omega)])
      (by
        simp only [set_apply]; simp
        exact seedsOutside_layout (b := 8589942608) g1 g2 g3 g4 g5 g6 g7 g8 n0 n1 n2 n3 n4 (by decide) hc188.2
          (Or.inl (by decide)) (Or.inr (by simp [inputStart] at hc188 ⊢; omega)))
      (by
        rw [hS3p]
        exact seedsOutside_layout l1 l2 l3 l4 l5 l6 l7 l8 m0' m1' m2' m3' m4 (by omega) hc188.2
          (Or.inr (by rw [hb38]; omega)) (Or.inr (by rw [hb38]; simp [inputStart] at hc188 ⊢; omega)))
      (by simp [set_apply, inputStart]) (by simp [set_apply]) (by rw [hS3p, hb38]; omega)
      (by rw [hS3p, hb38]; omega) h
  simp only [set_apply] at w0 w6 w7 w8 w9 w10 hagT3 hfrT3
  simp at w0 w6 w7 w8 w9 w10 hagT3 hfrT3
  rcases mt_cases c11 (b3 + 8) shares (b3 + 88) S3 with ⟨⟨hok3, hk3⟩ | ⟨herr3, hkne3⟩, -, -⟩
  case inr =>
    rw [herr3]
    iterate 3 bstep [w0, w6, w7, w8, w9, w10, hkne3]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, w0]) (by simp only [after]; exact hagT3)
  rw [hok3]
  simp only [andThen_ok]
  generalize hT3 : after (Kit.cpiExecMT c11 (b3 + 8) shares (b3 + 88) S3) = T3 at *
  have z : ∀ (A v : UInt64), A.toNat + 8 + 384 ≤ 8589946880 → A.toNat + 8 ≤ 8589942616 → env2.readU64 A = v →
      env3.readU64 A = v := by
    intro A v h1 h2 he
    rw [fr_rd hfrT3 A h1, ← hE3]
    simp (disch := first | decide | addr_omega) only [rdlit64, rdlit8, rdlit32]
    exact he
  have z17 := z _ _ (by decide) (by decide) v17; have z18 := z _ _ (by decide) (by decide) v18
  have z19 := z _ _ (by decide) (by decide) v19
  clear z
  sstep [storeU64, rawStoreU64, UInt64.add_assoc, UInt64.reduceAdd, LeanAmm.offShares]
  iterate 9 bstep [w0, w6, w7, w8, w9, w10, hk3, z17, z18, z19, rd_w64_in1]
  exact fin_exit (pc := 2322) (by simp) h (by simp [set_apply, code]) (by simp only [after]; exact ((hagT3.write64 _ _).write64 _ _).write64 _ _)

set_option maxHeartbeats 4000000 in
/-- A first deposit from 2377 (its shares worked out and checked) to its end, against `drest5`: the two
transfers, the signed mint and the pool's stores. -/
theorem dphase5f {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB payA payB shares newSupply : UInt64}
    {bump decA decB : UInt8}
    (hH : CpiSeesContents s.cpiHandler) (hK : CpiKeepsLens s.cpiHandler) (htA : tokenProg s pA = true) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : 0x200001000 - 64 ≤ s.stackSp.toNat) (hsp' : s.stackSp.toNat ≤ 0x200001000)
    (hag : AgreeFrom inputStart E s)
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
    (r9 : rg 9 = c1) (r10 : rg 10 = 0x200002000)
    (s0 : E.readU64 8589942488 = a0) (s2 : E.readU64 8589942592 = c2) (s3 : E.readU64 8589942512 = c3)
    (s4 : E.readU64 8589942536 = c4) (s5 : E.readU64 8589942584 = c5) (s6 : E.readU64 8589942576 = c6)
    (s7 : E.readU64 8589942568 = c7) (s8 : E.readU64 8589942560 = c8) (s9 : E.readU64 8589942552 = c9)
    (s10 : E.readU64 8589942544 = c10) (s11 : E.readU64 8589942504 = c11) (s12 : E.readU64 8589942520 = pA)
    (s13 : E.readU64 8589942528 = pB) (s14 : E.readU64 8589942448 = shares) (r6 : rg 6 = newSupply) (r7 : rg 7 = payB)
    (r8 : rg 8 = payA) (s20 : E.readU64 8589942480 = bump.toUInt64)
    (s21 : E.readU64 8589942472 = decA.toUInt64) (s22 : E.readU64 8589942464 = decB.toUInt64)
    (h : Halts is ⟨rg, 2377, [f], E⟩ o) :
    Fin f o (drest5 a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB payA payB shares payA payB newSupply bump decA decB s) := by
  unfold drest5
  have hin := inputStart.toNat_lt
  have hinN : inputStart.toNat = 17179869184 := rfl
  have hs0 : s.stackSp.toNat ≤ inputStart.toNat := by omega
  have g23 := hg2; have g24 := Gap.trans g23 hg3; have g25 := Gap.trans g24 hg4; have g26 := Gap.trans g25 hg5
  have g27 := Gap.trans g26 hg6; have g28 := Gap.trans g27 hg7; have g29 := Gap.trans g28 hg8
  have g2t := Gap.trans g29 hg9
  have g34 := hg3; have g35 := Gap.trans g34 hg4; have g36 := Gap.trans g35 hg5; have g37 := Gap.trans g36 hg6
  have g38 := Gap.trans g37 hg7; have g39 := Gap.trans g38 hg8; have g3t := Gap.trans g39 hg9
  have g45 := hg4; have g46 := Gap.trans g45 hg5; have g47 := Gap.trans g46 hg6; have g48 := Gap.trans g47 hg7
  have g49 := Gap.trans g48 hg8; have g4t := Gap.trans g49 hg9
  have g56 := hg5; have g57 := Gap.trans g56 hg6; have g58 := Gap.trans g57 hg7; have g59 := Gap.trans g58 hg8
  have g5t := Gap.trans g59 hg9
  have g67 := hg6; have g68 := Gap.trans g67 hg7; have g69 := Gap.trans g68 hg8; have g6t := Gap.trans g69 hg9
  have g78 := hg7; have g79 := Gap.trans g78 hg8; have g7t := Gap.trans g79 hg9
  have g89 := hg8; have g8t := Gap.trans g89 hg9
  have g02 := Gap.trans hg0 hg1; have g03 := Gap.trans g02 g23; have g04 := Gap.trans g02 g24
  have g05 := Gap.trans g02 g25; have g06 := Gap.trans g02 g26; have g07 := Gap.trans g02 g27
  have g08 := Gap.trans g02 g28; have g09 := Gap.trans g02 g29; have g0t := Gap.trans g02 g2t
  -- the first transfer
  sstep []
  rw [ttc_src]
  generalize hb1 : s.stackSp - 32 = b1 at *
  have hb1N : b1.toNat + 32 = s.stackSp.toNat := by
    rw [← hb1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hbr1 : b1.toNat + 4096 < 2 ^ 64 := by omega
  iterate 15 bstep [r9, r10, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s20, s21, s22, r6, r7, r8]
  generalize hS1 : (((({ s with stackSp := b1 } : SvmState).writeU64 (b1 + 0) c7).writeU64 (b1 + 8) c3).writeU64 (b1 + 16) c5).writeU64 (b1 + 24) a0 = S1 at *
  have hS1s : AgreeFrom inputStart S1 s := by
    rw [← hS1]
    refine ((((AgreeFrom.refl _ s).setStackSp b1).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_ |>.write64_left _ ?_ <;>
      (rw [UInt64.toNat_add]; simp; omega)
  have hS1c : S1.cpiHandler = s.cpiHandler := by rw [← hS1]; rfl
  have hS1p : S1.stackSp = b1 := by rw [← hS1]; rfl
  have q0 : S1.readU64 (b1 + 0) = c7 := by
    rw [← hS1]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.readU64_writeU64_same]
  have q1 : S1.readU64 (b1 + 8) = c3 := by
    rw [← hS1]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.readU64_writeU64_same]
  have q2 : S1.readU64 (b1 + 16) = c5 := by
    rw [← hS1]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.readU64_writeU64_same]
  have q3 : S1.readU64 (b1 + 24) = a0 := by
    rw [← hS1]; simp (disch := first | decide | assumption) only [Kit.readU64_writeU64_same]
  have q0' : S1.readU64 b1 = c7 := by have e : b1 + 0 = b1 := UInt64.add_zero _; rw [← e]; exact q0
  obtain ⟨env1, ⟨rgR, e0, e6, e7, e8, e9, e10, h⟩, hagT, hetaT, hfrT⟩ :=
    transfer_refines _ _ _ _ S1 _ b1 0 (by simp) (by rw [hS1c]; exact hH)
      (by simp only [writeU64_cpiHandler]; rw [hS1c]; exact hcpi)
      ((by agree_tac hag : AgreeFrom inputStart _ s).trans hS1s.symm)
      (by
        intro k hk
        rcases lt4_cases hk with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceMul]
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, q0'], by rw [q0]; exact hc7.1,
            by rw [q0]; exact hc7.2, by rw [q0]; exact len_agree hS1s hc7 hl7⟩
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, q1], by rw [q1]; exact hc3.1,
            by rw [q1]; exact hc3.2, by rw [q1]; exact len_agree hS1s hc3 hl3⟩
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, q2], by rw [q2]; exact hc5.1,
            by rw [q2]; exact hc5.2, by rw [q2]; exact len_agree hS1s hc5 hl5⟩
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, q3], by rw [q3]; exact hc0.1,
            by rw [q3]; exact hc0.2, by rw [q3]; exact len_agree hS1s hc0 hl0⟩)
      (by simp [set_apply]) (by simp [set_apply]; exact hpA.1) (by simp [set_apply]; exact hpA.2) (by simp [set_apply])
      (by simp [set_apply, inputStart]) (by simp [set_apply, inputStart]) (by simp [set_apply]) (by rw [hS1p]; omega) (by rw [hS1p]; omega) h
  simp only [set_apply] at e0 e6 e7 e8 e9 e10 hagT hfrT
  simp at e0 e6 e7 e8 e9 e10 hagT hfrT
  rcases cpiExecTC_cases pA b1 payA decA 0 S1 with ⟨⟨hok, hk0⟩ | ⟨herr, hkne⟩, hcA, hspA⟩
  case inr =>
    rw [herr]
    iterate 3 bstep [e0, e6, e7, e8, e9, e10, hkne]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, e0]) (by simp only [after]; exact hagT)
  rw [hok]
  simp only [andThen_ok]
  have ls1 : ∀ w : UInt64, InInput w → S1.readU64 (w + 80) = s.readU64 (w + 80) := fun w hw =>
    readU64_agree hS1s (inIn_add hw 80 (by decide)).1 (by have := inIn_add hw 80 (by decide); omega)
  have hS1a : 1024 ≤ S1.stackSp.toNat := by rw [hS1p]; omega
  have hS1b : S1.stackSp.toNat ≤ inputStart.toNat := by rw [hS1p]; omega
  have K1 := fun (w : UInt64) (hw : InInput w) w0 w1 w2 w3 =>
    keep4 (tp := pA) (amt := payA) (dec := decA) (sig := 0) hS1a hS1b hw q0 q1 q2 q3 hc7 hc3 hc5 hc0
      (by rw [ls1 _ hc7]; exact hl7) (by rw [ls1 _ hc3]; exact hl3) (by rw [ls1 _ hc5]; exact hl5)
      (by rw [ls1 _ hc0]; exact hl0) w0 w1 w2 w3
  have k8 := K1 c8 hc8 (fun a h1 h2 => away_lt (gap_len (ls1 _ hc7) g78) h1) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc3) g38) h1)
    (fun a h1 h2 => away_lt (gap_len (ls1 _ hc5) g58) h1) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc0) g08) h1)
  have k4 := K1 c4 hc4 (fun a h1 h2 => away_gt (gap_len (ls1 _ hc4) g47) h2) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc3) g34) h1)
    (fun a h1 h2 => away_gt (gap_len (ls1 _ hc4) g45) h2) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc0) g04) h1)
  have k6 := K1 c6 hc6 (fun a h1 h2 => away_gt (gap_len (ls1 _ hc6) g67) h2) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc3) g36) h1)
    (fun a h1 h2 => away_lt (gap_len (ls1 _ hc5) g56) h1) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc0) g06) h1)
  have k9 := K1 c9 hc9 (fun a h1 h2 => away_lt (gap_len (ls1 _ hc7) g79) h1) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc3) g39) h1)
    (fun a h1 h2 => away_lt (gap_len (ls1 _ hc5) g59) h1) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc0) g09) h1)
  have kt := K1 c10 hc10 (fun a h1 h2 => away_lt (gap_len (ls1 _ hc7) g7t) h1) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc3) g3t) h1)
    (fun a h1 h2 => away_lt (gap_len (ls1 _ hc5) g5t) h1) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc0) g0t) h1)
  have k2 := K1 c2 hc2 (fun a h1 h2 => away_gt (gap_len (ls1 _ hc2) g27) h2) (fun a h1 h2 => away_gt (gap_len (ls1 _ hc2) g23) h2)
    (fun a h1 h2 => away_gt (gap_len (ls1 _ hc2) g25) h2) (fun a h1 h2 => away_lt (gap_len (ls1 _ hc0) g02) h1)
  have ka := tc_len_kept (tp := pA) (amt := payA) (dec := decA) (sig := 0) (y := a0) 3 (by decide)
    (by rw [hS1c]; exact hK) (by rw [tokenProg_agree hS1s hpA]; exact htA) hpA hS1a hS1b (by simpa using q3) fun k hk => by
      rcases lt4_cases hk with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceMul]
      · exact ⟨by rw [q0]; exact hc7, by rw [q0, ls1 _ hc7]; exact hl7, fun _ a h1 h2 => by rw [q0]; exact away_gt (gap_len (ls1 _ hc0) g07) h2⟩
      · exact ⟨by rw [q1]; exact hc3, by rw [q1, ls1 _ hc3]; exact hl3, fun _ a h1 h2 => by rw [q1]; exact away_gt (gap_len (ls1 _ hc0) g03) h2⟩
      · exact ⟨by rw [q2]; exact hc5, by rw [q2, ls1 _ hc5]; exact hl5, fun _ a h1 h2 => by rw [q2]; exact away_gt (gap_len (ls1 _ hc0) g05) h2⟩
      · exact ⟨by rw [q3]; exact hc0, by rw [q3, ls1 _ hc0]; exact hl0, fun e => absurd rfl e⟩
  generalize hT1 : after (Kit.cpiExecTC pA b1 payA decA 0 S1) = T1 at *
  rw [hS1p] at hspA
  have lT : ∀ w : UInt64, InInput w → T1.readU64 (w + 80) = S1.readU64 (w + 80) → T1.readU64 (w + 80) = s.readU64 (w + 80) :=
    fun w hw e => e.trans (ls1 w hw)
  replace k8 := lT _ hc8 k8; replace k4 := lT _ hc4 k4; replace k6 := lT _ hc6 k6; replace k9 := lT _ hc9 k9
  replace kt := lT _ hc10 kt; replace k2 := lT _ hc2 k2; replace ka := lT _ hc0 ka
  -- the frame's words the rest reads, through the first transfer
  have u : ∀ (A v : UInt64), A.toNat + 8 + 384 ≤ 8589946880 → A.toNat + 8 ≤ 8589942744 → E.readU64 A = v →
      env1.readU64 A = v := by
    intro A v h1 h2 he; rw [fr_rd hfrT A h1]
    simp (disch := first | decide | addr_omega) only [rdlit64]; exact he
  have u0 := u _ _ (by decide) (by decide) s0; have u2 := u _ _ (by decide) (by decide) s2; have u4 := u _ _ (by decide) (by decide) s4
  have u6 := u _ _ (by decide) (by decide) s6; have u8 := u _ _ (by decide) (by decide) s8; have u9 := u _ _ (by decide) (by decide) s9
  have u10 := u _ _ (by decide) (by decide) s10; have u11 := u _ _ (by decide) (by decide) s11; have u13 := u _ _ (by decide) (by decide) s13
  have u14 := u _ _ (by decide) (by decide) s14; have u20 := u _ _ (by decide) (by decide) s20
  have u22 := u _ _ (by decide) (by decide) s22
  clear u
  -- the second transfer
  sstep []
  rw [ttc_src]
  have hT1N : T1.stackSp.toNat = b1.toNat - 344 := by
    rw [hspA, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp
  generalize hb2 : T1.stackSp - 32 = b2 at *
  have hb2N : b2.toNat + 32 = T1.stackSp.toNat := by
    rw [← hb2, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hbr2 : b2.toNat + 4096 < 2 ^ 64 := by omega
  iterate 17 bstep [e0, e6, e7, e8, e9, e10, hk0, u0, u2, u4, u6, u8, u9, u10, u11, u13, u14, u20, u22, r6, r7, r8]
  generalize hS2 : (((({ T1 with stackSp := b2 } : SvmState).writeU64 (b2 + 0) c8).writeU64 (b2 + 8) c4).writeU64 (b2 + 16) c6).writeU64 (b2 + 24) a0 = S2 at *
  have hS2s : AgreeFrom inputStart S2 T1 := by
    rw [← hS2]
    refine ((((AgreeFrom.refl _ T1).setStackSp b2).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_ |>.write64_left _ ?_ <;>
      (rw [UInt64.toNat_add]; simp; omega)
  have hS2c : S2.cpiHandler = T1.cpiHandler := by rw [← hS2]; rfl
  have hS2p : S2.stackSp = b2 := by rw [← hS2]; rfl
  have p0 : S2.readU64 (b2 + 0) = c8 := by
    rw [← hS2]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.readU64_writeU64_same]
  have p1 : S2.readU64 (b2 + 8) = c4 := by
    rw [← hS2]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.readU64_writeU64_same]
  have p2 : S2.readU64 (b2 + 16) = c6 := by
    rw [← hS2]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.readU64_writeU64_same]
  have p3 : S2.readU64 (b2 + 24) = a0 := by
    rw [← hS2]; simp (disch := first | decide | assumption) only [Kit.readU64_writeU64_same]
  have p0' : S2.readU64 b2 = c8 := by have e : b2 + 0 = b2 := UInt64.add_zero _; rw [← e]; exact p0
  have ls2 : ∀ w : UInt64, InInput w → S2.readU64 (w + 80) = T1.readU64 (w + 80) := fun w hw =>
    readU64_agree hS2s (inIn_add hw 80 (by decide)).1 (by have := inIn_add hw 80 (by decide); omega)
  obtain ⟨env2, ⟨rgS, f0, f6, f7, f8, f9, f10, h⟩, hagT2, hetaT2, hfrT2⟩ :=
    transfer_refines _ _ _ _ S2 _ b2 0 (by simp) (by rw [hS2c, hcA, hS1c]; exact hH)
      (by simp only [writeU64_cpiHandler]; rw [hS2c, hcA, hS1c, ← hetaT]; exact hcpi)
      ((by agree_tac hagT : AgreeFrom inputStart _ T1).trans hS2s.symm)
      (by
        intro k hk
        rcases lt4_cases hk with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceMul]
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, p0'], by rw [p0]; exact hc8.1,
            by rw [p0]; exact hc8.2, by rw [p0, ls2 _ hc8, k8]; exact hl8⟩
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, p1], by rw [p1]; exact hc4.1,
            by rw [p1]; exact hc4.2, by rw [p1, ls2 _ hc4, k4]; exact hl4⟩
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, p2], by rw [p2]; exact hc6.1,
            by rw [p2]; exact hc6.2, by rw [p2, ls2 _ hc6, k6]; exact hl6⟩
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, p3], by rw [p3]; exact hc0.1,
            by rw [p3]; exact hc0.2, by rw [p3, ls2 _ hc0, ka]; exact hl0⟩)
      (by simp [set_apply]) (by simp [set_apply]; exact hpB.1) (by simp [set_apply]; exact hpB.2) (by simp [set_apply])
      (by simp [set_apply, inputStart]) (by simp [set_apply, inputStart]) (by simp [set_apply]) (by rw [hS2p]; omega) (by rw [hS2p]; omega) h
  simp only [set_apply] at f0 f6 f7 f8 f9 f10 hagT2 hfrT2
  simp at f0 f6 f7 f8 f9 f10 hagT2 hfrT2
  rcases cpiExecTC_cases pB b2 payB decB 0 S2 with ⟨⟨hok2, hk2⟩ | ⟨herr2, hkne2⟩, hcB, hspB⟩
  case inr =>
    rw [herr2]
    iterate 3 bstep [f0, f6, f7, f8, f9, f10, hkne2]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, f0]) (by simp only [after]; exact hagT2)
  rw [hok2]
  simp only [andThen_ok]
  have hS2a : 1024 ≤ S2.stackSp.toNat := by rw [hS2p]; omega
  have hS2b : S2.stackSp.toNat ≤ inputStart.toNat := by rw [hS2p]; omega
  have ls2' : ∀ w : UInt64, InInput w → T1.readU64 (w + 80) = s.readU64 (w + 80) →
      S2.readU64 (w + 80) = s.readU64 (w + 80) := fun w hw e => (ls2 w hw).trans e
  have K2 := fun (w : UInt64) (hw : InInput w) w0 w1 w2 w3 =>
    keep4 (tp := pB) (amt := payB) (dec := decB) (sig := 0) hS2a hS2b hw p0 p1 p2 p3 hc8 hc4 hc6 hc0
      (by rw [ls2' _ hc8 k8]; exact hl8) (by rw [ls2' _ hc4 k4]; exact hl4) (by rw [ls2' _ hc6 k6]; exact hl6)
      (by rw [ls2' _ hc0 ka]; exact hl0) w0 w1 w2 w3
  have j9 := K2 c9 hc9 (fun a h1 h2 => away_lt (gap_len (ls2' _ hc8 k8) g89) h1)
    (fun a h1 h2 => away_lt (gap_len (ls2' _ hc4 k4) g49) h1)
    (fun a h1 h2 => away_lt (gap_len (ls2' _ hc6 k6) g69) h1) (fun a h1 h2 => away_lt (gap_len (ls2' _ hc0 ka) g09) h1)
  have jt := K2 c10 hc10 (fun a h1 h2 => away_lt (gap_len (ls2' _ hc8 k8) g8t) h1)
    (fun a h1 h2 => away_lt (gap_len (ls2' _ hc4 k4) g4t) h1)
    (fun a h1 h2 => away_lt (gap_len (ls2' _ hc6 k6) g6t) h1) (fun a h1 h2 => away_lt (gap_len (ls2' _ hc0 ka) g0t) h1)
  have j2 := K2 c2 hc2 (fun a h1 h2 => away_gt (gap_len (ls2' _ hc2 k2) g28) h2)
    (fun a h1 h2 => away_gt (gap_len (ls2' _ hc2 k2) g24) h2)
    (fun a h1 h2 => away_gt (gap_len (ls2' _ hc2 k2) g26) h2) (fun a h1 h2 => away_lt (gap_len (ls2' _ hc0 ka) g02) h1)
  replace j9 := j9.trans (ls2' _ hc9 k9); replace jt := jt.trans (ls2' _ hc10 kt); replace j2 := j2.trans (ls2' _ hc2 k2)
  generalize hT2 : after (Kit.cpiExecTC pB b2 payB decB 0 S2) = T2 at *
  rw [hS2p] at hspB
  have v : ∀ (A v : UInt64), A.toNat + 8 + 384 ≤ 8589946880 → A.toNat + 8 ≤ 8589942712 → env1.readU64 A = v →
      env2.readU64 A = v := by
    intro A v h1 h2 he; rw [fr_rd hfrT2 A h1]
    simp (disch := first | decide | addr_omega) only [rdlit64]; exact he
  have v2 := v _ _ (by decide) (by decide) u2; have v9 := v _ _ (by decide) (by decide) u9
  have v10 := v _ _ (by decide) (by decide) u10; have v11 := v _ _ (by decide) (by decide) u11
  have v14 := v _ _ (by decide) (by decide) u14
  have v20 := v _ _ (by decide) (by decide) u20
  clear v
  -- the signed mint
  iterate 34 bstep [f0, f6, f7, f8, f9, f10, hk2, v2, v9, v10, v11, v14, v20, r6, r7, r8]
  sstep [AccountView.keyPtr, ABI.accKeyOffset]
  have hT2N : T2.stackSp.toNat = b2.toNat - 344 := by
    rw [hspB, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp
  obtain ⟨S3, hS3eq, hS3c, hS3p, hS3a, a0', a1', a2', l1, l2, l3, l4, l5, l6, l7, l8, m0, m1, m2, m3, m4⟩ :=
    tmts_facts c11 c9 c10 c2 shares LeanAmm.tagAuth (c1 + 8) bump T2 (by omega) (by omega)
  rw [hS3eq]
  have hb3N : (T2.stackSp - 104).toNat + 104 = T2.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  generalize hb3 : T2.stackSp - 104 = b3 at *
  bstep [f0, f6, f7, f8, f9, f10]
  gen_env_as h E3 hE3
  have hc188 : inputStart.toNat ≤ (c1 + 8).toNat ∧ (c1 + 8).toNat + 32 < 2 ^ 64 := by
    have := inIn_add hc1 8 (by decide); omega
  have g1 : memReadU64 E3.mem (8589942608 + 88) = 8589942608 + 40 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g2 : memReadU64 E3.mem (8589942608 + 96) = 3 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g3 : memReadU64 E3.mem (8589942608 + 40) = 8589942608 + 32 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g4 : memReadU64 E3.mem (8589942608 + 48) = 4 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g5 : memReadU64 E3.mem (8589942608 + 56) = c1 + 8 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g6 : memReadU64 E3.mem (8589942608 + 64) = 32 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g7 : memReadU64 E3.mem (8589942608 + 72) = 8589942608 + 36 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g8 : memReadU64 E3.mem (8589942608 + 80) = 1 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have n0 : E3.mem (8589942608 + 32) = 97 := by
    rw [← hE3]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have n1 : E3.mem (8589942608 + 33) = 117 := by
    rw [← hE3]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have n2 : E3.mem (8589942608 + 34) = 116 := by
    rw [← hE3]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have n3 : E3.mem (8589942608 + 35) = 104 := by
    rw [← hE3]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have n4 : E3.mem (8589942608 + 36) = bump := by
    rw [← hE3]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_self]
  have m0' : S3.mem (b3 + 32) = 97 := by rw [m0]; decide
  have m1' : S3.mem (b3 + 33) = 117 := by rw [m1]; decide
  have m2' : S3.mem (b3 + 34) = 116 := by rw [m2]; decide
  have m3' : S3.mem (b3 + 35) = 104 := by rw [m3]; decide
  have e1 : env1.cpiHandler = E.cpiHandler := by
    have := congrArg SvmState.cpiHandler hetaT; simp only [writeU64_cpiHandler] at this; exact this.symm
  have e2 : env2.cpiHandler = E.cpiHandler := by
    have := congrArg SvmState.cpiHandler hetaT2; simp only [writeU64_cpiHandler] at this; rw [← this, e1]
  have hE3c : E3.cpiHandler = S3.cpiHandler := by
    rw [← hE3]; simp only [writeU64_cpiHandler, writeU32_cpiHandler, writeU8_cpiHandler]
    rw [e2, hcpi, hS3c, hcB, hS2c, hcA, hS1c]
  have hb38 : (b3 + 8).toNat = b3.toNat + 8 := by rw [UInt64.toNat_add]; simp; omega
  have hagE3 : AgreeFrom inputStart E3 S3 := by
    rw [← hE3]; refine AgreeFrom.trans ?_ hS3a.symm; agree_tac hagT2
  have ls3 : ∀ w : UInt64, InInput w → T2.readU64 (w + 80) = s.readU64 (w + 80) →
      (s.readU64 (w + 80)).toNat ≤ 10485760 → (S3.readU64 (w + 80)).toNat ≤ 10485760 := fun w hw he hl =>
    len_agree hS3a hw (by rw [he]; exact hl)
  obtain ⟨env3, ⟨rgU, w0, w6, w7, w8, w9, w10, h⟩, hagT3, hetaT3, hfrT3⟩ :=
    mint_refines _ _ _ _ S3 _ (b3 + 8) (b3 + 88) (by simp) (by rw [hS3c, hcB, hS2c, hcA, hS1c]; exact hH) hE3c hagE3
      (by
        intro k hk
        have : k = 0 ∨ k = 1 ∨ k = 2 := by
          have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
          rcases (by omega : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2) with h | h | h <;> simp [← UInt64.toNat_inj, h]
        rcases this with rfl | rfl | rfl <;> simp only [UInt64.reduceMul, UInt64.add_zero, UInt64.add_assoc, UInt64.reduceAdd]
        · refine ⟨?_, by rw [a0']; exact hc9, by rw [a0']; exact ls3 _ hc9 j9 hl9⟩
          rw [a0', ← hE3]; simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
        · refine ⟨?_, by rw [a1']; exact hc10, by rw [a1']; exact ls3 _ hc10 jt hl10⟩
          rw [a1', ← hE3]; simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
        · refine ⟨?_, by rw [a2']; exact hc2, by rw [a2']; exact ls3 _ hc2 j2 hl2⟩
          rw [a2', ← hE3]; simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32])
      (by simp [set_apply]) (by simp [set_apply]; exact hc11)
      (by
        simp only [set_apply]; simp only [show (4 : Nat) ≠ 10 from by decide, show (4 : Nat) ≠ 1 from by decide,
          show (4 : Nat) ≠ 5 from by decide, show (4 : Nat) ≠ 3 from by decide, show (4 : Nat) ≠ 2 from by decide,
          ite_true, ite_false]
        show seedView E3.mem (8589942608 + 88) 1 = _
        rw [seedView_layout g1 g2 g3 g4 g5 g6 g7 g8 n0 n1 n2 n3 n4,
          seedView_layout l1 l2 l3 l4 l5 l6 l7 l8 m0' m1' m2' m3' m4, bytes_agree hagE3 hc188.1 (by omega)])
      (by
        simp only [set_apply]; simp
        exact seedsOutside_layout (b := 8589942608) g1 g2 g3 g4 g5 g6 g7 g8 n0 n1 n2 n3 n4 (by decide) hc188.2
          (Or.inl (by decide)) (Or.inr (by simp [inputStart] at hc188 ⊢; omega)))
      (by
        rw [hS3p]
        exact seedsOutside_layout l1 l2 l3 l4 l5 l6 l7 l8 m0' m1' m2' m3' m4 (by omega) hc188.2
          (Or.inr (by rw [hb38]; omega)) (Or.inr (by rw [hb38]; simp [inputStart] at hc188 ⊢; omega)))
      (by simp [set_apply, inputStart]) (by simp [set_apply]) (by rw [hS3p, hb38]; omega)
      (by rw [hS3p, hb38]; omega) h
  simp only [set_apply] at w0 w6 w7 w8 w9 w10 hagT3 hfrT3
  simp at w0 w6 w7 w8 w9 w10 hagT3 hfrT3
  rcases mt_cases c11 (b3 + 8) shares (b3 + 88) S3 with ⟨⟨hok3, hk3⟩ | ⟨herr3, hkne3⟩, -, -⟩
  case inr =>
    rw [herr3]
    iterate 3 bstep [w0, w6, w7, w8, w9, w10, hkne3]
    exact fin_exit (pc := 2458) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, w0]) (by simp only [after]; exact hagT3)
  rw [hok3]
  simp only [andThen_ok]
  generalize hT3 : after (Kit.cpiExecMT c11 (b3 + 8) shares (b3 + 88) S3) = T3 at *
  have z : ∀ (A v : UInt64), A.toNat + 8 + 384 ≤ 8589946880 → A.toNat + 8 ≤ 8589942616 → env2.readU64 A = v →
      env3.readU64 A = v := by
    intro A v h1 h2 he
    rw [fr_rd hfrT3 A h1, ← hE3]
    simp (disch := first | decide | addr_omega) only [rdlit64, rdlit8, rdlit32]
    exact he
  clear z
  sstep [storeU64, rawStoreU64, UInt64.add_assoc, UInt64.reduceAdd, LeanAmm.offShares]
  iterate 6 bstep [w0, w6, w7, w8, w9, w10, f6, f7, f8, e6, e7, e8, hk3, r6, r7, r8, rd_w64_in1]
  exact fin_exit (pc := 2450) (by simp) h (by simp [set_apply, code]) (by simp only [after]; exact ((hagT3.write64 _ _).write64 _ _).write64 _ _)

end Spec.Amm
