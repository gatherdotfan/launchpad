import AmmSpec.Amm.CurveP2
import AmmSpec.Amm.OpenP1

/-!
# The AMM build's curve opening

`open_curve_refines`: the function at 604 does what `LeanAmm.openCurve` does, under `OpenCurveRefines`' layout
hypotheses, for every CPI handler that sees only what a called program sees.
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

/-- The function at 604 does what `LeanAmm.openCurve` does, for memories satisfying `H`, as `OpenPoolRefines`
says of a pool: its program id and instruction (r2, r3) and its twelve accounts (from r1) lie in the input region,
and its frame is the one the entrypoint gives it. -/
def OpenCurveRefines (H : SvmState → Prop) : Prop :=
  ∀ (reg : Nat → UInt64) (f : Frame) (e s : SvmState) (o : Out), H s →
    { s with mem := e.mem } = e → AgreeFrom inputStart e s → s.stackSp = 0x200001000 →
    InInput (reg 2) → InInput (reg 3) → AcctsN' s (reg 1) 11 → reg 10 = 0x200002000 →
    Halts is ⟨reg, 604, [f], e⟩ o →
    ∃ e', Returns is f [] ((LeanAmm.openCurve (reg 1) (reg 2) (reg 3) (reg 4)).runEntry s).1 e' o ∧
      AgreeFrom inputStart e' ((LeanAmm.openCurve (reg 1) (reg 2) (reg 3) (reg 4)).runEntry s).2

set_option maxHeartbeats 4000000 in
theorem open_curve_refines : OpenCurveRefines (fun s => CpiSeesContents s.cpiHandler) := by
  intro reg f e s o hH hes hag hsp hprog hix hacc hr10 h
  rw [runEntry_fin]
  obtain ⟨hc0, hl0⟩ := hacc 0 (by decide)
  obtain ⟨hc1, hl1⟩ := hacc 1 (by decide)
  obtain ⟨hc2, hl2⟩ := hacc 2 (by decide)
  obtain ⟨hc3, hl3⟩ := hacc 3 (by decide)
  obtain ⟨hc4, hl4⟩ := hacc 4 (by decide)
  obtain ⟨hc5, hl5⟩ := hacc 5 (by decide)
  obtain ⟨hc6, hl6⟩ := hacc 6 (by decide)
  obtain ⟨hc7, hl7⟩ := hacc 7 (by decide)
  obtain ⟨hc8, hl8⟩ := hacc 8 (by decide)
  obtain ⟨hc9, hl9⟩ := hacc 9 (by decide)
  obtain ⟨hc10, hl10⟩ := hacc 10 (by decide)
  obtain ⟨hc11, hl11⟩ := hacc 11 (by decide)
  clear hacc
  simp only [skipV] at hc0 hl0 hc1 hl1 hc2 hl2 hc3 hl3 hc4 hl4 hc5 hl5 hc6 hl6 hc7 hl7 hc8 hl8 hc9 hl9 hc10 hl10 hc11 hl11
  generalize hn1 : nextAcc s (reg 1) = c1 at *
  generalize hn2 : nextAcc s c1 = c2 at *
  generalize hn3 : nextAcc s c2 = c3 at *
  generalize hn4 : nextAcc s c3 = c4 at *
  generalize hn5 : nextAcc s c4 = c5 at *
  generalize hn6 : nextAcc s c5 = c6 at *
  generalize hn7 : nextAcc s c6 = c7 at *
  generalize hn8 : nextAcc s c7 = c8 at *
  generalize hn9 : nextAcc s c8 = c9 at *
  generalize hn10 : nextAcc s c9 = c10 at *
  generalize hn11 : nextAcc s c10 = c11 at *
  unfold LeanAmm.openCurve
  simp (config := { implicitDefEqProofs := false }) only [↓bind_apply, SolanaM.require, andThen_ok]
  have E8 : ∀ c k : UInt64, InInput c → k.toNat ≤ 2 ^ 20 → e.readU8 (c + k) = s.readU8 (c + k) := fun c k hc hk =>
    readU8_agree hag (inIn_add hc k hk).1
  have E8' : ∀ c : UInt64, InInput c → e.readU8 c = s.readU8 c := fun c hc => readU8_agree hag hc.1
  have ENext : ∀ c : UInt64, InInput c → nextAcc e c = nextAcc s c := fun c hc => nextAcc_agree hag hc
  iterate 3 bstep [hr10]
  by_cases hlen : reg 4 < 20
  case pos =>
    iterate 2 bstep [hr10, hlen]
    have : ¬ reg 4 ≥ 20 := by simpa using hlen
    sstep [this]
    exact fin_exit (pc := 901) (by simp) h (by simp [set_apply, code]) (by simp only [after]; agree_tac hag)
  have hl20 : reg 4 ≥ 20 := by simpa using hlen
  sstep [hl20, LeanAmm.openCore, AccountView.requireNonDup]
  bstep [hr10, hlen]
  bstep [hr10, E8']
  by_cases hnd : s.readU8 (reg 1) = 255
  case neg =>
    bstep [hr10, hnd]
    iterate 3 bstep [hr10]
    sstep [hnd]
    exact fin_exit (pc := 898) (by simp) h (by simp [set_apply, code]) (by simp only [after]; agree_tac hag)
  bstep [hr10, hnd]
  sstep [hnd]
  iterate 3 bstep [hr10]
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, hr10, hn1] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  by_cases hd1 : s.readU8 c1 = 255
  case neg =>
    simp only [hd1, ↓reduceIte] at hQ1; obtain ⟨hv1, he1⟩ := hQ1; rw [hv1] at x1_0; rw [he1] at h
    iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10]
    sstep [nextDistinct_src, hn1, hd1]
    exact fin_exit (pc := 898) (by simp) h (by simp [set_apply, code, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10]) (by simp only [after]; agree_tac hag)
  simp only [hd1, ↓reduceIte] at hQ1; obtain ⟨hv1, he1⟩ := hQ1; rw [hv1] at x1_0; rw [he1] at h
  sstep [nextDistinct_src, hn1, hd1]
  iterate 6 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10]
  obtain ⟨v2, e2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hn2] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
  by_cases hd2 : s.readU8 c2 = 255
  case neg =>
    simp only [hd2, ↓reduceIte] at hQ2; obtain ⟨hv2, he2⟩ := hQ2; rw [hv2] at x2_0; rw [he2] at h
    iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10]
    sstep [nextDistinct_src, hn2, hd2]
    exact fin_exit (pc := 898) (by simp) h (by simp [set_apply, code, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10]) (by simp only [after]; agree_tac hag)
  simp only [hd2, ↓reduceIte] at hQ2; obtain ⟨hv2, he2⟩ := hQ2; rw [hv2] at x2_0; rw [he2] at h
  sstep [nextDistinct_src, hn2, hd2]
  iterate 6 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10]
  obtain ⟨v3, e3, rg3, hQ3, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ3 x3_0 x3_6 x3_7 x3_8 x3_9 x3_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, hn3] at hQ3 x3_6 x3_7 x3_8 x3_9 x3_10
  by_cases hd3 : s.readU8 c3 = 255
  case neg =>
    simp only [hd3, ↓reduceIte] at hQ3; obtain ⟨hv3, he3⟩ := hQ3; rw [hv3] at x3_0; rw [he3] at h
    iterate 3 bstep [x3_0, x3_6, x3_7, x3_8, x3_9, x3_10]
    sstep [nextDistinct_src, hn3, hd3]
    exact fin_exit (pc := 898) (by simp) h (by simp [set_apply, code, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10]) (by simp only [after]; agree_tac hag)
  simp only [hd3, ↓reduceIte] at hQ3; obtain ⟨hv3, he3⟩ := hQ3; rw [hv3] at x3_0; rw [he3] at h
  sstep [nextDistinct_src, hn3, hd3]
  iterate 7 bstep [x3_0, x3_6, x3_7, x3_8, x3_9, x3_10]
  obtain ⟨v4, e4, rg4, hQ4, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ4 x4_0 x4_6 x4_7 x4_8 x4_9 x4_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, hn4] at hQ4 x4_6 x4_7 x4_8 x4_9 x4_10
  by_cases hd4 : s.readU8 c4 = 255
  case neg =>
    simp only [hd4, ↓reduceIte] at hQ4; obtain ⟨hv4, he4⟩ := hQ4; rw [hv4] at x4_0; rw [he4] at h
    iterate 3 bstep [x4_0, x4_6, x4_7, x4_8, x4_9, x4_10]
    sstep [nextDistinct_src, hn4, hd4]
    exact fin_exit (pc := 898) (by simp) h (by simp [set_apply, code, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10]) (by simp only [after]; agree_tac hag)
  simp only [hd4, ↓reduceIte] at hQ4; obtain ⟨hv4, he4⟩ := hQ4; rw [hv4] at x4_0; rw [he4] at h
  sstep [nextDistinct_src, hn4, hd4]
  iterate 7 bstep [x4_0, x4_6, x4_7, x4_8, x4_9, x4_10]
  obtain ⟨v5, e5, rg5, hQ5, x5_0, x5_6, x5_7, x5_8, x5_9, x5_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ5 x5_0 x5_6 x5_7 x5_8 x5_9 x5_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, hn5] at hQ5 x5_6 x5_7 x5_8 x5_9 x5_10
  by_cases hd5 : s.readU8 c5 = 255
  case neg =>
    simp only [hd5, ↓reduceIte] at hQ5; obtain ⟨hv5, he5⟩ := hQ5; rw [hv5] at x5_0; rw [he5] at h
    iterate 3 bstep [x5_0, x5_6, x5_7, x5_8, x5_9, x5_10]
    sstep [nextDistinct_src, hn5, hd5]
    exact fin_exit (pc := 898) (by simp) h (by simp [set_apply, code, x5_0, x5_6, x5_7, x5_8, x5_9, x5_10]) (by simp only [after]; agree_tac hag)
  simp only [hd5, ↓reduceIte] at hQ5; obtain ⟨hv5, he5⟩ := hQ5; rw [hv5] at x5_0; rw [he5] at h
  sstep [nextDistinct_src, hn5, hd5]
  iterate 7 bstep [x5_0, x5_6, x5_7, x5_8, x5_9, x5_10]
  obtain ⟨v6, e6, rg6, hQ6, x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ6 x6_0 x6_6 x6_7 x6_8 x6_9 x6_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, x5_0, x5_6, x5_7, x5_8, x5_9, x5_10, hn6] at hQ6 x6_6 x6_7 x6_8 x6_9 x6_10
  by_cases hd6 : s.readU8 c6 = 255
  case neg =>
    simp only [hd6, ↓reduceIte] at hQ6; obtain ⟨hv6, he6⟩ := hQ6; rw [hv6] at x6_0; rw [he6] at h
    iterate 3 bstep [x6_0, x6_6, x6_7, x6_8, x6_9, x6_10]
    sstep [nextDistinct_src, hn6, hd6]
    exact fin_exit (pc := 898) (by simp) h (by simp [set_apply, code, x6_0, x6_6, x6_7, x6_8, x6_9, x6_10]) (by simp only [after]; agree_tac hag)
  simp only [hd6, ↓reduceIte] at hQ6; obtain ⟨hv6, he6⟩ := hQ6; rw [hv6] at x6_0; rw [he6] at h
  sstep [nextDistinct_src, hn6, hd6]
  iterate 7 bstep [x6_0, x6_6, x6_7, x6_8, x6_9, x6_10]
  obtain ⟨v7, e7, rg7, hQ7, x7_0, x7_6, x7_7, x7_8, x7_9, x7_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ7 x7_0 x7_6 x7_7 x7_8 x7_9 x7_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, hn7] at hQ7 x7_6 x7_7 x7_8 x7_9 x7_10
  by_cases hd7 : s.readU8 c7 = 255
  case neg =>
    simp only [hd7, ↓reduceIte] at hQ7; obtain ⟨hv7, he7⟩ := hQ7; rw [hv7] at x7_0; rw [he7] at h
    iterate 3 bstep [x7_0, x7_6, x7_7, x7_8, x7_9, x7_10]
    sstep [nextDistinct_src, hn7, hd7]
    exact fin_exit (pc := 898) (by simp) h (by simp [set_apply, code, x7_0, x7_6, x7_7, x7_8, x7_9, x7_10]) (by simp only [after]; agree_tac hag)
  simp only [hd7, ↓reduceIte] at hQ7; obtain ⟨hv7, he7⟩ := hQ7; rw [hv7] at x7_0; rw [he7] at h
  sstep [nextDistinct_src, hn7, hd7]
  iterate 2 bstep [x7_0, x7_6, x7_7, x7_8, x7_9, x7_10]
  have hg0 : Gap s (reg 1) c1 := hn1 ▸ gap_of_next hc0 hnd hl0
  have hg1 : Gap s c1 c2 := hn2 ▸ gap_of_next hc1 hd1 hl1
  have hg2 : Gap s c2 c3 := hn3 ▸ gap_of_next hc2 hd2 hl2
  have hg3 : Gap s c3 c4 := hn4 ▸ gap_of_next hc3 hd3 hl3
  have hg4 : Gap s c4 c5 := hn5 ▸ gap_of_next hc4 hd4 hl4
  have hg5 : Gap s c5 c6 := hn6 ▸ gap_of_next hc5 hd5 hl5
  have hg6 : Gap s c6 c7 := hn7 ▸ gap_of_next hc6 hd6 hl6
  have key := cphase2 (c8 := c8) (c9 := c9) (c10 := c10) (c11 := c11) hH (by simp only [writeU64_cpiHandler]; rw [← hes]) hsp
    (by agree_tac hag) hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hprog hix hl1 hl2 hl3 hl4 hl7 hl8 hl9 hl10 hl11
    hg0 hg1 hg2 hg3 hg4 hg5 hg6 hn8 hn9 hn10 hn11
    (by simp [set_apply, x7_6, x6_6, x5_6, x4_6, x3_6, x2_6, x1_6])
    (by simp [set_apply, x7_7, x6_7, x5_7, x4_7, x3_7, x2_7, x1_7])
    (by simp [set_apply, x7_9, x6_9, x5_9, x4_9, x3_9, x2_9, x1_9])
    (by simp [set_apply, x7_10])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64]) h
  unfold crest2 at key
  simp only [LeanAmm.tokenProgramAt] at key ⊢
  sstep_at key
  sstep []
  exact key

end Spec.Amm
