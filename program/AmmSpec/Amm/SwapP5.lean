import AmmSpec.Amm.SwapLemmas

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- The swap's source from its first token transfer (`LeanAmm.swap`'s text from there). -/
def rest4 (a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 po : UInt64) (dir : UInt8) (amountIn resOut out newIn : UInt64)
    (decIn decOut bump : UInt8) : SolanaM Unit := do
  let d := AccountView.dataPtr c1
  let aToB := dir == 0
  tokenTransferChecked c9 c7 c3 c5 a0 amountIn decIn
  tokenTransferCheckedSigned po c6 c4 c8 c2 out decOut tagAuth (AccountView.keyPtr c1) bump
  storeU64 d (if aToB then offResA else offResB) newIn
  storeU64 d (if aToB then offResB else offResA) (resOut - out)

end

/-- The swap from 1715 (the amounts worked out and checked) to its end, against `rest4`: the two transfers and
the reserves' stores. -/
theorem phase5 {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 po amountIn minOut resIn resOut out newIn : UInt64} {dir decIn decOut bump : UInt8}
    (hH : CpiSeesContents s.cpiHandler) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : 0x200001000 - 16 ≤ s.stackSp.toNat) (hsp' : s.stackSp.toNat ≤ 0x200001000)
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
    (r6 : rg 6 = newIn) (r8 : rg 8 = out) (r9 : rg 9 = c1) (r10 : rg 10 = 0x200002000)
    (s0 : E.readU64 8589942544 = a0) (s1 : E.readU64 8589942552 = c9) (s2 : E.readU64 8589942560 = po)
    (s3 : E.readU64 8589942624 = c2) (s4 : E.readU64 8589942576 = c3) (s5 : E.readU64 8589942616 = c4)
    (s6 : E.readU64 8589942608 = c5) (s7 : E.readU64 8589942600 = c6) (s8 : E.readU64 8589942592 = c7)
    (s9 : E.readU64 8589942584 = c8) (s10 : E.readU64 8589942536 = amountIn) (s11 : E.readU64 8589942632 = minOut)
    (s12 : E.readU64 8589942488 = resIn) (s13 : E.readU64 8589942520 = resOut)
    (s14 : E.readU64 8589942512 = decIn.toUInt64) (s15 : E.readU64 8589942504 = decOut.toUInt64)
    (s16 : E.readU64 8589942496 = bump.toUInt64)
    (s17 : E.readU64 8589942568 = c1 + 88 + (if dir = 0 then 208 else 216))
    (s18 : E.readU64 8589942528 = c1 + 88 + (if dir = 0 then 216 else 208))
    (h : Halts is ⟨rg, 1715, [f], E⟩ o) :
    Fin f o (rest4 a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 po dir amountIn resOut out newIn decIn decOut bump s) := by
  unfold rest4
  have hin := inputStart.toNat_lt
  have hs0 : s.stackSp.toNat ≤ inputStart.toNat := by simp [inputStart]; omega
  sstep []
  rw [ttc_src]
  generalize hb1 : s.stackSp - 32 = b1 at *
  have hb1N : b1.toNat + 32 = s.stackSp.toNat := by
    rw [← hb1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hbr1 : b1.toNat + 4096 < 2 ^ 64 := by omega
  iterate 15 bstep [r6, r8, r9, r10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  have hS1s : AgreeFrom inputStart ((((({ s with stackSp := b1 } : SvmState).writeU64 (b1 + 0) c7).writeU64 (b1 + 8) c3).writeU64 (b1 + 16) c5).writeU64 (b1 + 24) a0) s := by
    refine ((((AgreeFrom.refl _ s).setStackSp b1).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_ |>.write64_left _ ?_ <;>
      (rw [UInt64.toNat_add]; simp; omega)
  have hS1c : ((((({ s with stackSp := b1 } : SvmState).writeU64 (b1 + 0) c7).writeU64 (b1 + 8) c3).writeU64 (b1 + 16) c5).writeU64 (b1 + 24) a0).cpiHandler = s.cpiHandler := rfl
  have hS1p : ((((({ s with stackSp := b1 } : SvmState).writeU64 (b1 + 0) c7).writeU64 (b1 + 8) c3).writeU64 (b1 + 16) c5).writeU64 (b1 + 24) a0).stackSp = b1 := rfl
  have rS1 : ∀ d : UInt64, d.toNat < 4000 → 32 ≤ d.toNat → ((((({ s with stackSp := b1 } : SvmState).writeU64 (b1 + 0) c7).writeU64 (b1 + 8) c3).writeU64 (b1 + 16) c5).writeU64 (b1 + 24) a0).readU64 (b1 + d) = s.readU64 (b1 + d) := by
    intro d h1 h2
    rw [Kit.rd_w64_off hbr1 (by decide) h1 (by simp; omega), Kit.rd_w64_off hbr1 (by decide) h1 (by simp; omega),
      Kit.rd_w64_off hbr1 (by decide) h1 (by simp; omega), Kit.rd_w64_off hbr1 (by decide) h1 (by simp; omega)]
    rfl
  have q0 : ((((({ s with stackSp := b1 } : SvmState).writeU64 (b1 + 0) c7).writeU64 (b1 + 8) c3).writeU64 (b1 + 16) c5).writeU64 (b1 + 24) a0).readU64 (b1 + 0) = c7 := by
    simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.readU64_writeU64_same]
  have q1 : ((((({ s with stackSp := b1 } : SvmState).writeU64 (b1 + 0) c7).writeU64 (b1 + 8) c3).writeU64 (b1 + 16) c5).writeU64 (b1 + 24) a0).readU64 (b1 + 8) = c3 := by
    simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.readU64_writeU64_same]
  have q2 : ((((({ s with stackSp := b1 } : SvmState).writeU64 (b1 + 0) c7).writeU64 (b1 + 8) c3).writeU64 (b1 + 16) c5).writeU64 (b1 + 24) a0).readU64 (b1 + 16) = c5 := by
    simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.readU64_writeU64_same]
  have q3 : ((((({ s with stackSp := b1 } : SvmState).writeU64 (b1 + 0) c7).writeU64 (b1 + 8) c3).writeU64 (b1 + 16) c5).writeU64 (b1 + 24) a0).readU64 (b1 + 24) = a0 := by
    simp (disch := first | decide | assumption) only [Kit.readU64_writeU64_same]
  have q0' : ((((({ s with stackSp := b1 } : SvmState).writeU64 (b1 + 0) c7).writeU64 (b1 + 8) c3).writeU64 (b1 + 16) c5).writeU64 (b1 + 24) a0).readU64 b1 = c7 := by
    have e : b1 + 0 = b1 := UInt64.add_zero _
    calc _ = ((((({ s with stackSp := b1 } : SvmState).writeU64 (b1 + 0) c7).writeU64 (b1 + 8) c3).writeU64 (b1 + 16) c5).writeU64 (b1 + 24) a0).readU64 (b1 + 0) := by rw [e]
      _ = c7 := q0
  generalize hS1 : (((({ s with stackSp := b1 } : SvmState).writeU64 (b1 + 0) c7).writeU64 (b1 + 8) c3).writeU64 (b1 + 16) c5).writeU64 (b1 + 24) a0 = S1 at *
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
      (by simp [set_apply]) (by simp [set_apply]; exact hc9.1) (by simp [set_apply]; exact hc9.2) (by simp [set_apply])
      (by simp [set_apply, inputStart]) (by simp [set_apply, inputStart]) (by simp [set_apply]) (by rw [hS1p]; omega) (by rw [hS1p]; omega) h
  simp only [set_apply] at e0 e6 e7 e8 e9 e10 hagT hfrT
  simp at e0 e6 e7 e8 e9 e10 hagT hfrT
  rcases cpiExecTC_cases c9 b1 amountIn decIn 0 S1 with ⟨⟨hok, hk0⟩ | ⟨herr, hkne⟩, hcA, hspA⟩
  case inr =>
    rw [herr]
    iterate 3 bstep [e0, e6, e7, e8, e9, e10, hkne]
    exact fin_exit (pc := 1790) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, e0]) (by simp only [after]; exact hagT)
  rw [hok]
  simp only [andThen_ok]
  have klc6 : (after (Kit.cpiExecTC c9 b1 amountIn decIn 0 S1)).readU64 (c6 + 80) = S1.readU64 (c6 + 80) :=
    keep_len (by rw [hS1p]; omega) (by rw [hS1p]; omega) hc6 fun k hk => by
      rcases lt4_cases hk with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceMul]
      · refine ⟨by rw [q0]; exact hc7, by rw [q0]; exact len_agree hS1s hc7 hl7, fun a h1 h2 => by rw [q0]; exact away_agree hS1s hc7 (away_gt hg6 h2)⟩
      · refine ⟨by rw [q1]; exact hc3, by rw [q1]; exact len_agree hS1s hc3 hl3, fun a h1 h2 => by rw [q1]; exact away_agree hS1s hc3 (away_lt (Gap.trans hg3 (Gap.trans hg4 hg5)) h1)⟩
      · refine ⟨by rw [q2]; exact hc5, by rw [q2]; exact len_agree hS1s hc5 hl5, fun a h1 h2 => by rw [q2]; exact away_agree hS1s hc5 (away_lt hg5 h1)⟩
      · refine ⟨by rw [q3]; exact hc0, by rw [q3]; exact len_agree hS1s hc0 hl0, fun a h1 h2 => by rw [q3]; exact away_agree hS1s hc0 (away_lt (Gap.trans hg0 (Gap.trans hg1 (Gap.trans hg2 (Gap.trans hg3 (Gap.trans hg4 hg5))))) h1)⟩
  have tlc6 : ((after (Kit.cpiExecTC c9 b1 amountIn decIn 0 S1)).readU64 (c6 + 80)).toNat ≤ 10485760 := by
    rw [klc6]; exact len_agree hS1s hc6 hl6
  have klc4 : (after (Kit.cpiExecTC c9 b1 amountIn decIn 0 S1)).readU64 (c4 + 80) = S1.readU64 (c4 + 80) :=
    keep_len (by rw [hS1p]; omega) (by rw [hS1p]; omega) hc4 fun k hk => by
      rcases lt4_cases hk with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceMul]
      · refine ⟨by rw [q0]; exact hc7, by rw [q0]; exact len_agree hS1s hc7 hl7, fun a h1 h2 => by rw [q0]; exact away_agree hS1s hc7 (away_gt (Gap.trans hg4 (Gap.trans hg5 hg6)) h2)⟩
      · refine ⟨by rw [q1]; exact hc3, by rw [q1]; exact len_agree hS1s hc3 hl3, fun a h1 h2 => by rw [q1]; exact away_agree hS1s hc3 (away_lt hg3 h1)⟩
      · refine ⟨by rw [q2]; exact hc5, by rw [q2]; exact len_agree hS1s hc5 hl5, fun a h1 h2 => by rw [q2]; exact away_agree hS1s hc5 (away_gt hg4 h2)⟩
      · refine ⟨by rw [q3]; exact hc0, by rw [q3]; exact len_agree hS1s hc0 hl0, fun a h1 h2 => by rw [q3]; exact away_agree hS1s hc0 (away_lt (Gap.trans hg0 (Gap.trans hg1 (Gap.trans hg2 hg3))) h1)⟩
  have tlc4 : ((after (Kit.cpiExecTC c9 b1 amountIn decIn 0 S1)).readU64 (c4 + 80)).toNat ≤ 10485760 := by
    rw [klc4]; exact len_agree hS1s hc4 hl4
  have klc8 : (after (Kit.cpiExecTC c9 b1 amountIn decIn 0 S1)).readU64 (c8 + 80) = S1.readU64 (c8 + 80) :=
    keep_len (by rw [hS1p]; omega) (by rw [hS1p]; omega) hc8 fun k hk => by
      rcases lt4_cases hk with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceMul]
      · refine ⟨by rw [q0]; exact hc7, by rw [q0]; exact len_agree hS1s hc7 hl7, fun a h1 h2 => by rw [q0]; exact away_agree hS1s hc7 (away_lt hg7 h1)⟩
      · refine ⟨by rw [q1]; exact hc3, by rw [q1]; exact len_agree hS1s hc3 hl3, fun a h1 h2 => by rw [q1]; exact away_agree hS1s hc3 (away_lt (Gap.trans hg3 (Gap.trans hg4 (Gap.trans hg5 (Gap.trans hg6 hg7)))) h1)⟩
      · refine ⟨by rw [q2]; exact hc5, by rw [q2]; exact len_agree hS1s hc5 hl5, fun a h1 h2 => by rw [q2]; exact away_agree hS1s hc5 (away_lt (Gap.trans hg5 (Gap.trans hg6 hg7)) h1)⟩
      · refine ⟨by rw [q3]; exact hc0, by rw [q3]; exact len_agree hS1s hc0 hl0, fun a h1 h2 => by rw [q3]; exact away_agree hS1s hc0 (away_lt (Gap.trans hg0 (Gap.trans hg1 (Gap.trans hg2 (Gap.trans hg3 (Gap.trans hg4 (Gap.trans hg5 (Gap.trans hg6 hg7))))))) h1)⟩
  have tlc8 : ((after (Kit.cpiExecTC c9 b1 amountIn decIn 0 S1)).readU64 (c8 + 80)).toNat ≤ 10485760 := by
    rw [klc8]; exact len_agree hS1s hc8 hl8
  have klc2 : (after (Kit.cpiExecTC c9 b1 amountIn decIn 0 S1)).readU64 (c2 + 80) = S1.readU64 (c2 + 80) :=
    keep_len (by rw [hS1p]; omega) (by rw [hS1p]; omega) hc2 fun k hk => by
      rcases lt4_cases hk with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceMul]
      · refine ⟨by rw [q0]; exact hc7, by rw [q0]; exact len_agree hS1s hc7 hl7, fun a h1 h2 => by rw [q0]; exact away_agree hS1s hc7 (away_gt (Gap.trans hg2 (Gap.trans hg3 (Gap.trans hg4 (Gap.trans hg5 hg6)))) h2)⟩
      · refine ⟨by rw [q1]; exact hc3, by rw [q1]; exact len_agree hS1s hc3 hl3, fun a h1 h2 => by rw [q1]; exact away_agree hS1s hc3 (away_gt hg2 h2)⟩
      · refine ⟨by rw [q2]; exact hc5, by rw [q2]; exact len_agree hS1s hc5 hl5, fun a h1 h2 => by rw [q2]; exact away_agree hS1s hc5 (away_gt (Gap.trans hg2 (Gap.trans hg3 hg4)) h2)⟩
      · refine ⟨by rw [q3]; exact hc0, by rw [q3]; exact len_agree hS1s hc0 hl0, fun a h1 h2 => by rw [q3]; exact away_agree hS1s hc0 (away_lt (Gap.trans hg0 hg1) h1)⟩
  have tlc2 : ((after (Kit.cpiExecTC c9 b1 amountIn decIn 0 S1)).readU64 (c2 + 80)).toNat ≤ 10485760 := by
    rw [klc2]; exact len_agree hS1s hc2 hl2
  generalize hT1 : after (Kit.cpiExecTC c9 b1 amountIn decIn 0 S1) = T1 at *
  iterate 36 bstep [e0, e6, e7, e8, e9, e10, hk0, fr_rd hfrT, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  sstep [AccountView.keyPtr, ABI.accKeyOffset]
  rw [hS1p] at hspA
  have hT1N : T1.stackSp.toNat = b1.toNat - 344 := by
    rw [hspA, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp
  obtain ⟨S2, hS2eq, hS2c, hS2p, hS2a, a0', a1', a2', a3', l1, l2, l3, l4, l5, l6, l7, l8, m0, m1, m2, m3, m4⟩ :=
    ttcs_facts po c6 c4 c8 c2 out decOut LeanAmm.tagAuth (c1 + 8) bump T1 (by omega) (by omega)
  rw [hS2eq]
  have hb2N : (T1.stackSp - 104).toNat + 104 = T1.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  generalize hb2 : T1.stackSp - 104 = b2 at *
  bstep [e0, e6, e7, e8, e9, e10]
  gen_env_as h E2 hE2
  have hc188 : inputStart.toNat ≤ (c1 + 8).toNat ∧ (c1 + 8).toNat + 32 < 2 ^ 64 := by
    have := inIn_add hc1 8 (by decide); omega
  have g1 : memReadU64 E2.mem (8589942640 + 88) = 8589942640 + 40 := by
    rw [← hE2]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g2 : memReadU64 E2.mem (8589942640 + 96) = 3 := by
    rw [← hE2]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g3 : memReadU64 E2.mem (8589942640 + 40) = 8589942640 + 32 := by
    rw [← hE2]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g4 : memReadU64 E2.mem (8589942640 + 48) = 4 := by
    rw [← hE2]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g5 : memReadU64 E2.mem (8589942640 + 56) = c1 + 8 := by
    rw [← hE2]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g6 : memReadU64 E2.mem (8589942640 + 64) = 32 := by
    rw [← hE2]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g7 : memReadU64 E2.mem (8589942640 + 72) = 8589942640 + 36 := by
    rw [← hE2]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g8 : memReadU64 E2.mem (8589942640 + 80) = 1 := by
    rw [← hE2]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have n0 : E2.mem (8589942640 + 32) = 97 := by
    rw [← hE2]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have n1 : E2.mem (8589942640 + 33) = 117 := by
    rw [← hE2]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have n2 : E2.mem (8589942640 + 34) = 116 := by
    rw [← hE2]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have n3 : E2.mem (8589942640 + 35) = 104 := by
    rw [← hE2]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have n4 : E2.mem (8589942640 + 36) = bump := by
    rw [← hE2]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_self]
  have m0' : S2.mem (b2 + 32) = 97 := by rw [m0]; decide
  have m1' : S2.mem (b2 + 33) = 117 := by rw [m1]; decide
  have m2' : S2.mem (b2 + 34) = 116 := by rw [m2]; decide
  have m3' : S2.mem (b2 + 35) = 104 := by rw [m3]; decide
  have hE2c : E2.cpiHandler = S2.cpiHandler := by
    rw [← hE2, hS2c, hcA, hS1c]; simp only [writeU64_cpiHandler, writeU32_cpiHandler, writeU8_cpiHandler]
    rw [← hetaT]; simp only [writeU64_cpiHandler]; exact hcpi
  have hagE2 : AgreeFrom inputStart E2 S2 := by
    rw [← hE2]; refine AgreeFrom.trans ?_ hS2a.symm; agree_tac hagT
  have hb2T : b2.toNat + 104 = b1.toNat - 344 := by omega
  have hb288 : b2 + 88 ≠ 0 := fun e => by
    have := congrArg UInt64.toNat e; rw [UInt64.toNat_add] at this; simp at this; omega
  have ER : ∀ A : UInt64, A.toNat + 8 + 384 ≤ 8589946880 → E2.readU64 A = E2.readU64 A := fun _ _ => rfl
  obtain ⟨env2, ⟨rgS, f0, f6, f7, f8, f9, f10, h⟩, hagT2, hetaT2, hfrT2⟩ :=
    transfer_refines _ _ _ _ S2 _ b2 (b2 + 88) (by simp) (by rw [hS2c, hcA, hS1c]; exact hH) hE2c hagE2
      (by
        intro k hk
        rcases lt4_cases hk with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceMul]
        · refine ⟨?_, by rw [a0']; exact hc6.1, by rw [a0']; exact hc6.2, by rw [a0']; exact len_agree hS2a hc6 tlc6⟩
          rw [a0', ← hE2]; simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
        · refine ⟨?_, by rw [a1']; exact hc4.1, by rw [a1']; exact hc4.2, by rw [a1']; exact len_agree hS2a hc4 tlc4⟩
          rw [a1', ← hE2]; simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
        · refine ⟨?_, by rw [a2']; exact hc8.1, by rw [a2']; exact hc8.2, by rw [a2']; exact len_agree hS2a hc8 tlc8⟩
          rw [a2', ← hE2]; simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
        · refine ⟨?_, by rw [a3']; exact hc2.1, by rw [a3']; exact hc2.2, by rw [a3']; exact len_agree hS2a hc2 tlc2⟩
          rw [a3', ← hE2]; simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32])
      (by simp [set_apply]) (by simp [set_apply]; exact hpo.1) (by simp [set_apply]; exact hpo.2)
      (iff_of_false (by simp [set_apply]) hb288)
      (fun _ => by
        simp only [set_apply]; simp only [show (5 : Nat) ≠ 10 from by decide, show (5 : Nat) ≠ 1 from by decide,
          show (5 : Nat) = 5 from rfl, ite_true, ite_false]
        rw [hS2p]
        refine ⟨?_, ?_, ?_⟩
        · show seedView E2.mem (8589942640 + 88) 1 = _
          rw [seedView_layout g1 g2 g3 g4 g5 g6 g7 g8 n0 n1 n2 n3 n4,
            seedView_layout l1 l2 l3 l4 l5 l6 l7 l8 m0' m1' m2' m3' m4, bytes_agree hagE2 hc188.1 (by omega)]
        · simp
          exact seedsOutside_layout (b := 8589942640) g1 g2 g3 g4 g5 g6 g7 g8 n0 n1 n2 n3 n4 (by decide) hc188.2
            (Or.inl (by decide)) (Or.inr (by simp [inputStart] at hc188 ⊢; omega))
        · exact seedsOutside_layout l1 l2 l3 l4 l5 l6 l7 l8 m0' m1' m2' m3' m4 (by omega) hc188.2
            (Or.inr (by omega)) (Or.inr (by simp [inputStart] at hc188 ⊢; omega)))
      (by simp [set_apply, inputStart]) (by simp [set_apply]) (by rw [hS2p]; omega) (by rw [hS2p]; omega) h
  simp only [set_apply] at f0 f6 f7 f8 f9 f10 hagT2 hfrT2
  simp at f0 f6 f7 f8 f9 f10 hagT2 hfrT2
  rcases cpiExecTC_cases po b2 out decOut (b2 + 88) S2 with ⟨⟨hok2, hk2⟩ | ⟨herr2, hkne2⟩, -, -⟩
  case inr =>
    rw [herr2]
    iterate 3 bstep [f0, f6, f7, f8, f9, f10, hkne2]
    exact fin_exit (pc := 1790) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, f0]) (by simp only [after]; exact hagT2)
  rw [hok2]
  simp only [andThen_ok]
  generalize hT2 : after (Kit.cpiExecTC po b2 out decOut (b2 + 88) S2) = T2 at *
  sstep [storeU64, rawStoreU64]
  iterate 9 bstep [f0, f6, f7, f8, f9, f10, hk2, fr_rd hfrT2, fr_rd hfrT, ← hE2, rd_w64_in, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
  exact fin_exit (pc := 1776) (by simp) h (by simp [set_apply, code]) (by simp only [after]; exact (hagT2.write64 _ _).write64 _ _)

end Spec.Amm
