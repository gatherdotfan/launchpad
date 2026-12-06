import AmmSpec.Amm.DepositP5n
import AmmSpec.Amm.OpenP4

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- A curve's source after its pool is recorded (`LeanAmm.openCurve`'s text from there): the creator, its A account,
the creator's transfer of `amountA` into the A vault, and the curve's reserves. -/
def crest5 (a0 ix c2 c4 c9 pA : UInt64) : SolanaM Unit := do
  let creator ← nextDistinct c9
  let creatorA ← nextDistinct creator
  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature
  let virtB ← loadU64 ix 4
  let amountA ← loadU64 ix 12
  SolanaM.require (virtB > 0 && amountA > 0) Err.invalidArgument
  let d := AccountView.dataPtr a0
  let decA ← loadU8 d offDecA
  tokenTransferChecked pA creatorA c2 c4 creator amountA decA
  storeU64 d offResA amountA
  storeU64 d offVirtB virtB

end

set_option maxHeartbeats 8000000 in
/-- A curve from 844 (its pool recorded) to its end, against `crest5`. -/
theorem cphase5 {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 ix c2 c4 c9 c10 c11 pA : UInt64}
    (hH : CpiSeesContents s.cpiHandler) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : 0x200001000 - 512 ≤ s.stackSp.toNat) (hsp' : s.stackSp.toNat ≤ 0x200001000)
    (hag : AgreeFrom inputStart E s)
    (hc0 : InInput a0) (hc2 : InInput c2) (hc4 : InInput c4) (hc9 : InInput c9) (hc10 : InInput c10)
    (hc11 : InInput c11) (hpA : InInput pA) (hix : InInput ix)
    (hn10 : nextAcc s c9 = c10) (hn11 : nextAcc s c10 = c11)
    (hl2 : (s.readU64 (c2 + 80)).toNat ≤ 10485760) (hl4 : (s.readU64 (c4 + 80)).toNat ≤ 10485760)
    (hl10 : (s.readU64 (c10 + 80)).toNat ≤ 10485760) (hl11 : (s.readU64 (c11 + 80)).toNat ≤ 10485760)
    (r6 : rg 6 = a0) (r7 : rg 7 = c2) (r8 : rg 8 = a0 + 88) (r10 : rg 10 = 0x200002000)
    (s9 : E.readU64 8589942648 = c9) (sA : E.readU64 8589942664 = pA) (s4 : E.readU64 8589942704 = c4)
    (si : E.readU64 8589942712 = ix)
    (h : Halts is ⟨rg, 844, [f], E⟩ o) :
    Fin f o (crest5 a0 ix c2 c4 c9 pA s) := by
  unfold crest5
  have hin := inputStart.toNat_lt
  have hinN : inputStart.toNat = 17179869184 := rfl
  have E8 : ∀ c k : UInt64, InInput c → k.toNat ≤ 2 ^ 20 → E.readU8 (c + k) = s.readU8 (c + k) := fun c k hc hk =>
    readU8_agree hag (inIn_add hc k hk).1
  have E8' : ∀ c : UInt64, InInput c → E.readU8 c = s.readU8 c := fun c hc => readU8_agree hag hc.1
  have E64 : ∀ c k : UInt64, InInput c → k.toNat ≤ 2 ^ 20 → E.readU64 (c + k) = s.readU64 (c + k) := fun c k hc hk =>
    readU64_agree hag (inIn_add hc k hk).1 (by have := inIn_add hc k hk; omega)
  have ENext : ∀ c : UInt64, InInput c → nextAcc E c = nextAcc s c := fun c hc => nextAcc_agree hag hc
  iterate 3 bstep [r6, r7, r8, r10, s9]
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, r6, r7, r8, r10, s9, hn10] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  by_cases hd1 : s.readU8 c10 = 255
  case neg =>
    simp only [hd1, ↓reduceIte] at hQ1; obtain ⟨hv1, he1⟩ := hQ1; rw [hv1] at x1_0; rw [he1] at h
    iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10]
    sstep [nextDistinct_src, hn10, hd1]
    exact fin_exit (pc := 898) (by simp) h (by simp [set_apply, code, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10]) (by simp only [after]; agree_tac hag)
  simp only [hd1, ↓reduceIte] at hQ1; obtain ⟨hv1, he1⟩ := hQ1; rw [hv1] at x1_0; rw [he1] at h
  sstep [nextDistinct_src, hn10, hd1]
  iterate 6 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10]
  obtain ⟨v2, e2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hn11] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
  by_cases hd2 : s.readU8 c11 = 255
  case neg =>
    simp only [hd2, ↓reduceIte] at hQ2; obtain ⟨hv2, he2⟩ := hQ2; rw [hv2] at x2_0; rw [he2] at h
    iterate 1 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10]
    sstep [nextDistinct_src, hn11, hd2]
    exact fin_exit (pc := 898) (by simp) h (by simp [set_apply, code, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10]) (by simp only [after]; agree_tac hag)
  simp only [hd2, ↓reduceIte] at hQ2; obtain ⟨hv2, he2⟩ := hQ2; rw [hv2] at x2_0; rw [he2] at h
  sstep [nextDistinct_src, hn11, hd2, AccountView.isSigner, ABI.accIsSignerOffset]
  iterate 4 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, E8]
  by_cases hsg : s.readU8 (c10 + 1) = 0
  case pos =>
    iterate 1 bstep [hsg]
    sstep [hsg]
    exact fin_exit (pc := 896) (by simp) h (by simp [set_apply, code]) (by simp only [after]; agree_tac hag)
  sstep [hsg, loadU64, rawLoadU64]
  iterate 6 bstep [hsg, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, si, E64]
  generalize hvb : s.readU64 (ix + 4) = virtB at *
  generalize ham : s.readU64 (ix + 12) = amountA at *
  by_cases hv : virtB = 0
  case pos =>
    iterate 1 bstep [hv]
    sstep [hv]
    exact fin_exit (pc := 887) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  have hv' : 0 < virtB := by
    rw [UInt64.lt_iff_toNat_lt]; have : virtB.toNat ≠ 0 := fun e => hv (UInt64.toNat_inj.mp e); simp; omega
  iterate 1 bstep [hv, hv']
  by_cases ha : amountA = 0
  case pos =>
    iterate 1 bstep [ha]
    sstep [hv', ha]
    exact fin_exit (pc := 887) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code]) (by simp only [after, fail_apply, andThen_err]; agree_tac hag)
  have ha' : 0 < amountA := by
    rw [UInt64.lt_iff_toNat_lt]; have : amountA.toNat ≠ 0 := fun e => ha (UInt64.toNat_inj.mp e); simp; omega
  sstep [hv', ha', loadU8, rawLoadU8, AccountView.dataPtr, ABI.accDataOffset, UInt64.add_assoc, UInt64.reduceAdd,
    LeanAmm.offDecA]
  rw [ttc_src]
  have hs0 : s.stackSp.toNat ≤ inputStart.toNat := by omega
  generalize hb1 : s.stackSp - 32 = b1 at *
  have hb1N : b1.toNat + 32 = s.stackSp.toNat := by
    rw [← hb1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  iterate 12 bstep [hv, hv', ha, ha', x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, E8, sA, s4, Kit.readU64_writeU64_same, rdlit64]
  have hbr1 : b1.toNat + 4096 < 2 ^ 64 := by omega
  generalize hS1 : (((({ s with stackSp := b1 } : SvmState).writeU64 (b1 + 0) c11).writeU64 (b1 + 8) c2).writeU64 (b1 + 16) c4).writeU64 (b1 + 24) c10 = S1 at *
  have hS1s : AgreeFrom inputStart S1 s := by
    rw [← hS1]
    refine ((((AgreeFrom.refl _ s).setStackSp b1).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_ |>.write64_left _ ?_ <;>
      (rw [UInt64.toNat_add]; simp; omega)
  have hS1c : S1.cpiHandler = s.cpiHandler := by rw [← hS1]; rfl
  have hS1p : S1.stackSp = b1 := by rw [← hS1]; rfl
  have q0 : S1.readU64 (b1 + 0) = c11 := by
    rw [← hS1]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.readU64_writeU64_same]
  have q1 : S1.readU64 (b1 + 8) = c2 := by
    rw [← hS1]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.readU64_writeU64_same]
  have q2 : S1.readU64 (b1 + 16) = c4 := by
    rw [← hS1]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.readU64_writeU64_same]
  have q3 : S1.readU64 (b1 + 24) = c10 := by
    rw [← hS1]; simp (disch := first | decide | assumption) only [Kit.readU64_writeU64_same]
  have hbr1 : b1.toNat + 4096 < 2 ^ 64 := by omega
  have q0' : S1.readU64 b1 = c11 := by have e : b1 + 0 = b1 := UInt64.add_zero _; rw [← e]; exact q0
  obtain ⟨env1, ⟨rgR, e0, e6, e7, e8, e9, e10, h⟩, hagT, hetaT, hfrT⟩ :=
    transfer_refines _ _ _ _ S1 _ b1 0 (by simp) (by rw [hS1c]; exact hH)
      (by simp only [writeU64_cpiHandler]; rw [hS1c]; exact hcpi)
      ((by agree_tac hag : AgreeFrom inputStart _ s).trans hS1s.symm)
      (by
        intro k hk
        rcases lt4_cases hk with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceMul]
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, q0'], by rw [q0]; exact hc11.1,
            by rw [q0]; exact hc11.2, by rw [q0]; exact len_agree hS1s hc11 hl11⟩
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, q1], by rw [q1]; exact hc2.1,
            by rw [q1]; exact hc2.2, by rw [q1]; exact len_agree hS1s hc2 hl2⟩
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, q2], by rw [q2]; exact hc4.1,
            by rw [q2]; exact hc4.2, by rw [q2]; exact len_agree hS1s hc4 hl4⟩
        · exact ⟨by simp (disch := decide) [set_apply, rdlit64, Kit.readU64_writeU64_same, q3], by rw [q3]; exact hc10.1,
            by rw [q3]; exact hc10.2, by rw [q3]; exact len_agree hS1s hc10 hl10⟩)
      (by simp [set_apply]) (by simp [set_apply]; exact hpA.1) (by simp [set_apply]; exact hpA.2) (by simp [set_apply])
      (by simp [set_apply, inputStart]) (by simp [set_apply, inputStart]) (by simp [set_apply]) (by rw [hS1p]; omega) (by rw [hS1p]; omega) h
  simp only [set_apply] at e0 e6 e7 e8 e9 e10 hagT hfrT
  simp at e0 e6 e7 e8 e9 e10 hagT hfrT
  rcases cpiExecTC_cases pA b1 amountA (s.readU8 (a0 + 97)) 0 S1 with ⟨⟨hok, hk0⟩ | ⟨herr, hkne⟩, hcA, hspA⟩
  case inr =>
    rw [herr]
    iterate 3 bstep [e0, e6, e7, e8, e9, e10, hkne]
    exact fin_exit (pc := 898) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, e0]) (by simp only [after]; exact hagT)
  rw [hok]
  simp only [andThen_ok]
  have uv : env1.readU64 8589942680 = virtB := by
    rw [fr_rd hfrT 8589942680 (by decide)]
    rw [rdlit64 _ _ _ _ (by decide) (by decide) (by decide), rdlit64 _ _ _ _ (by decide) (by decide) (by decide),
      rdlit64 _ _ _ _ (by decide) (by decide) (by decide), rdlit64 _ _ _ _ (by decide) (by decide) (by decide)]
    rw [Kit.readU64_writeU64_same]
  sstep [storeU64, rawStoreU64, UInt64.add_assoc, UInt64.reduceAdd, LeanAmm.offResA, LeanAmm.offVirtB]
  iterate 6 bstep [e0, e6, e7, e8, e9, e10, hk0, uv, rd_w64_in1]
  exact fin_exit (pc := 884) (by simp) h (by simp [set_apply, code]) (by simp only [after]; exact (hagT.write64 _ _).write64 _ _)

end Spec.Amm
