import AmmSpec.Amm.WithdrawP2

/-!
# The AMM build's withdrawal

`withdraw_refines`: the function at 1116 does what `LeanAmm.withdraw` does, under `WithdrawRefines`' layout
hypotheses, for every CPI handler that sees only what a called program sees and keeps accounts within 10 MiB.
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

/-- The first `n + 1` accounts from `a0`, walked as lean-svm walks them, lie in the input region, each with at most
10 MiB of data (Solana's limit). The bound is asked at a duplicate entry too, where the word
read is the next entry's: inputs with a duplicate before an account holding over 10 MiB of lamports are left out
(AmmFinal.lean). -/
def AcctsN (s : SvmState) (a0 : UInt64) (n : Nat) : Prop :=
  ∀ k ≤ n, InInput (skipV s a0 k) ∧ (s.readU64 (skipV s a0 k + 80)).toNat ≤ 10485760

/-- The withdrawal function at 1116 does what `LeanAmm.withdraw` does, for memories satisfying `H`, as `SwapRefines`
says of the swap: its program id and instruction (r2, r3) and its fourteen accounts (from r1) lie in the input region,
and its frame is the one the entrypoint gives it. -/
def WithdrawRefines (H : SvmState → Prop) : Prop :=
  ∀ (reg : Nat → UInt64) (f : Frame) (e s : SvmState) (o : Out), H s →
    { s with mem := e.mem } = e → AgreeFrom inputStart e s → s.stackSp = 0x200001000 →
    InInput (reg 2) → InInput (reg 3) → AcctsN s (reg 1) 13 → reg 10 = 0x200002000 →
    Halts is ⟨reg, 1116, [f], e⟩ o →
    ∃ e', Returns is f [] ((LeanAmm.withdraw (reg 1) (reg 2) (reg 3) (reg 4)).runEntry s).1 e' o ∧
      AgreeFrom inputStart e' ((LeanAmm.withdraw (reg 1) (reg 2) (reg 3) (reg 4)).runEntry s).2

set_option maxHeartbeats 4000000 in
theorem withdraw_refines : WithdrawRefines (fun s => CpiSeesContents s.cpiHandler ∧ CpiLensBounded s.cpiHandler) := by
  intro reg f e s o ⟨hH, hL⟩ hes hag hsp hprog hix hacc hr10 h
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
  obtain ⟨hc12, hl12⟩ := hacc 12 (by decide)
  obtain ⟨hc13, hl13⟩ := hacc 13 (by decide)
  clear hacc
  simp only [skipV] at hc0 hl0 hc1 hl1 hc2 hl2 hc3 hl3 hc4 hl4 hc5 hl5 hc6 hl6 hc7 hl7 hc8 hl8 hc9 hl9 hc10 hl10 hc11 hl11 hc12 hl12 hc13 hl13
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
  generalize hn12 : nextAcc s c11 = c12 at *
  generalize hn13 : nextAcc s c12 = c13 at *
  rw [withdraw_eq]
  simp (config := { implicitDefEqProofs := false }) only [↓bind_apply, SolanaM.require, andThen_ok]
  have E8 : ∀ c k : UInt64, InInput c → k.toNat ≤ 2 ^ 20 → e.readU8 (c + k) = s.readU8 (c + k) := fun c k hc hk =>
    readU8_agree hag (inIn_add hc k hk).1
  have E8' : ∀ c : UInt64, InInput c → e.readU8 c = s.readU8 c := fun c hc => readU8_agree hag hc.1
  have ENext : ∀ c : UInt64, InInput c → nextAcc e c = nextAcc s c := fun c hc => nextAcc_agree hag hc
  iterate 3 bstep [hr10]
  by_cases hlen : reg 4 < 25
  case pos =>
    iterate 2 bstep [hr10, hlen]
    have : ¬ reg 4 ≥ 25 := by simpa using hlen
    sstep [this]
    exact fin_exit (pc := 1450) (by simp) h (by simp [set_apply, code]) (by simp only [after]; agree_tac hag)
  have : reg 4 ≥ 25 := by simpa using hlen
  sstep [this, LeanAmm.liquidityAccounts, AccountView.requireNonDup]
  bstep [hr10, hlen]
  bstep [hr10, E8']
  by_cases hnd : s.readU8 (reg 1) = 255
  case neg =>
    bstep [hr10, hnd]
    bstep [hr10]
    sstep [hnd]
    exact fin_exit (pc := 1447) (by simp) h (by simp [set_apply, code]) (by simp only [after]; agree_tac hag)
  bstep [hr10, hnd]
  sstep [hnd]
  iterate 3 bstep [hr10]
  obtain ⟨v1, e1, rg1, hQ1, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ1 x1_0 x1_6 x1_7 x1_8 x1_9 x1_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, hr10, hn1] at hQ1 x1_6 x1_7 x1_8 x1_9 x1_10
  by_cases hd1 : s.readU8 c1 = 255
  case neg =>
    simp only [hd1, ↓reduceIte] at hQ1; obtain ⟨rfl, rfl⟩ := hQ1
    iterate 3 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10]
    sstep [nextDistinct_src, hn1, hd1]
    exact fin_exit (pc := 1444) (by simp) h (by simp [set_apply, code, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10]) (by simp only [after]; agree_tac hag)
  simp only [hd1, ↓reduceIte] at hQ1; obtain ⟨rfl, rfl⟩ := hQ1
  sstep [nextDistinct_src, hn1, hd1]
  iterate 6 bstep [x1_0, x1_6, x1_7, x1_8, x1_9, x1_10]
  obtain ⟨v2, e2, rg2, hQ2, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ2 x2_0 x2_6 x2_7 x2_8 x2_9 x2_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, x1_0, x1_6, x1_7, x1_8, x1_9, x1_10, hn2] at hQ2 x2_6 x2_7 x2_8 x2_9 x2_10
  by_cases hd2 : s.readU8 c2 = 255
  case neg =>
    simp only [hd2, ↓reduceIte] at hQ2; obtain ⟨rfl, rfl⟩ := hQ2
    iterate 3 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10]
    sstep [nextDistinct_src, hn2, hd2]
    exact fin_exit (pc := 1444) (by simp) h (by simp [set_apply, code, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10]) (by simp only [after]; agree_tac hag)
  simp only [hd2, ↓reduceIte] at hQ2; obtain ⟨rfl, rfl⟩ := hQ2
  sstep [nextDistinct_src, hn2, hd2]
  iterate 7 bstep [x2_0, x2_6, x2_7, x2_8, x2_9, x2_10]
  obtain ⟨v3, e3, rg3, hQ3, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ3 x3_0 x3_6 x3_7 x3_8 x3_9 x3_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, x2_0, x2_6, x2_7, x2_8, x2_9, x2_10, hn3] at hQ3 x3_6 x3_7 x3_8 x3_9 x3_10
  by_cases hd3 : s.readU8 c3 = 255
  case neg =>
    simp only [hd3, ↓reduceIte] at hQ3; obtain ⟨rfl, rfl⟩ := hQ3
    iterate 3 bstep [x3_0, x3_6, x3_7, x3_8, x3_9, x3_10]
    sstep [nextDistinct_src, hn3, hd3]
    exact fin_exit (pc := 1444) (by simp) h (by simp [set_apply, code, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10]) (by simp only [after]; agree_tac hag)
  simp only [hd3, ↓reduceIte] at hQ3; obtain ⟨rfl, rfl⟩ := hQ3
  sstep [nextDistinct_src, hn3, hd3]
  iterate 7 bstep [x3_0, x3_6, x3_7, x3_8, x3_9, x3_10]
  obtain ⟨v4, e4, rg4, hQ4, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ4 x4_0 x4_6 x4_7 x4_8 x4_9 x4_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, x3_0, x3_6, x3_7, x3_8, x3_9, x3_10, hn4] at hQ4 x4_6 x4_7 x4_8 x4_9 x4_10
  by_cases hd4 : s.readU8 c4 = 255
  case neg =>
    simp only [hd4, ↓reduceIte] at hQ4; obtain ⟨rfl, rfl⟩ := hQ4
    iterate 3 bstep [x4_0, x4_6, x4_7, x4_8, x4_9, x4_10]
    sstep [nextDistinct_src, hn4, hd4]
    exact fin_exit (pc := 1444) (by simp) h (by simp [set_apply, code, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10]) (by simp only [after]; agree_tac hag)
  simp only [hd4, ↓reduceIte] at hQ4; obtain ⟨rfl, rfl⟩ := hQ4
  sstep [nextDistinct_src, hn4, hd4]
  iterate 7 bstep [x4_0, x4_6, x4_7, x4_8, x4_9, x4_10]
  obtain ⟨v5, e5, rg5, hQ5, x5_0, x5_6, x5_7, x5_8, x5_9, x5_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ5 x5_0 x5_6 x5_7 x5_8 x5_9 x5_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, x4_0, x4_6, x4_7, x4_8, x4_9, x4_10, hn5] at hQ5 x5_6 x5_7 x5_8 x5_9 x5_10
  by_cases hd5 : s.readU8 c5 = 255
  case neg =>
    simp only [hd5, ↓reduceIte] at hQ5; obtain ⟨rfl, rfl⟩ := hQ5
    iterate 3 bstep [x5_0, x5_6, x5_7, x5_8, x5_9, x5_10]
    sstep [nextDistinct_src, hn5, hd5]
    exact fin_exit (pc := 1444) (by simp) h (by simp [set_apply, code, x5_0, x5_6, x5_7, x5_8, x5_9, x5_10]) (by simp only [after]; agree_tac hag)
  simp only [hd5, ↓reduceIte] at hQ5; obtain ⟨rfl, rfl⟩ := hQ5
  sstep [nextDistinct_src, hn5, hd5]
  iterate 7 bstep [x5_0, x5_6, x5_7, x5_8, x5_9, x5_10]
  obtain ⟨v6, e6, rg6, hQ6, x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ6 x6_0 x6_6 x6_7 x6_8 x6_9 x6_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, x5_0, x5_6, x5_7, x5_8, x5_9, x5_10, hn6] at hQ6 x6_6 x6_7 x6_8 x6_9 x6_10
  by_cases hd6 : s.readU8 c6 = 255
  case neg =>
    simp only [hd6, ↓reduceIte] at hQ6; obtain ⟨rfl, rfl⟩ := hQ6
    iterate 3 bstep [x6_0, x6_6, x6_7, x6_8, x6_9, x6_10]
    sstep [nextDistinct_src, hn6, hd6]
    exact fin_exit (pc := 1444) (by simp) h (by simp [set_apply, code, x6_0, x6_6, x6_7, x6_8, x6_9, x6_10]) (by simp only [after]; agree_tac hag)
  simp only [hd6, ↓reduceIte] at hQ6; obtain ⟨rfl, rfl⟩ := hQ6
  sstep [nextDistinct_src, hn6, hd6]
  iterate 7 bstep [x6_0, x6_6, x6_7, x6_8, x6_9, x6_10]
  obtain ⟨v7, e7, rg7, hQ7, x7_0, x7_6, x7_7, x7_8, x7_9, x7_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ7 x7_0 x7_6 x7_7 x7_8 x7_9 x7_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, x6_0, x6_6, x6_7, x6_8, x6_9, x6_10, hn7] at hQ7 x7_6 x7_7 x7_8 x7_9 x7_10
  by_cases hd7 : s.readU8 c7 = 255
  case neg =>
    simp only [hd7, ↓reduceIte] at hQ7; obtain ⟨rfl, rfl⟩ := hQ7
    iterate 3 bstep [x7_0, x7_6, x7_7, x7_8, x7_9, x7_10]
    sstep [nextDistinct_src, hn7, hd7]
    exact fin_exit (pc := 1444) (by simp) h (by simp [set_apply, code, x7_0, x7_6, x7_7, x7_8, x7_9, x7_10]) (by simp only [after]; agree_tac hag)
  simp only [hd7, ↓reduceIte] at hQ7; obtain ⟨rfl, rfl⟩ := hQ7
  sstep [nextDistinct_src, hn7, hd7]
  iterate 7 bstep [x7_0, x7_6, x7_7, x7_8, x7_9, x7_10]
  obtain ⟨v8, e8, rg8, hQ8, x8_0, x8_6, x8_7, x8_8, x8_9, x8_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ8 x8_0 x8_6 x8_7 x8_8 x8_9 x8_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, x7_0, x7_6, x7_7, x7_8, x7_9, x7_10, hn8] at hQ8 x8_6 x8_7 x8_8 x8_9 x8_10
  by_cases hd8 : s.readU8 c8 = 255
  case neg =>
    simp only [hd8, ↓reduceIte] at hQ8; obtain ⟨rfl, rfl⟩ := hQ8
    iterate 3 bstep [x8_0, x8_6, x8_7, x8_8, x8_9, x8_10]
    sstep [nextDistinct_src, hn8, hd8]
    exact fin_exit (pc := 1444) (by simp) h (by simp [set_apply, code, x8_0, x8_6, x8_7, x8_8, x8_9, x8_10]) (by simp only [after]; agree_tac hag)
  simp only [hd8, ↓reduceIte] at hQ8; obtain ⟨rfl, rfl⟩ := hQ8
  sstep [nextDistinct_src, hn8, hd8]
  iterate 7 bstep [x8_0, x8_6, x8_7, x8_8, x8_9, x8_10]
  obtain ⟨v9, e9, rg9, hQ9, x9_0, x9_6, x9_7, x9_8, x9_9, x9_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ9 x9_0 x9_6 x9_7 x9_8 x9_9 x9_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, x8_0, x8_6, x8_7, x8_8, x8_9, x8_10, hn9] at hQ9 x9_6 x9_7 x9_8 x9_9 x9_10
  by_cases hd9 : s.readU8 c9 = 255
  case neg =>
    simp only [hd9, ↓reduceIte] at hQ9; obtain ⟨rfl, rfl⟩ := hQ9
    iterate 3 bstep [x9_0, x9_6, x9_7, x9_8, x9_9, x9_10]
    sstep [nextDistinct_src, hn9, hd9]
    exact fin_exit (pc := 1444) (by simp) h (by simp [set_apply, code, x9_0, x9_6, x9_7, x9_8, x9_9, x9_10]) (by simp only [after]; agree_tac hag)
  simp only [hd9, ↓reduceIte] at hQ9; obtain ⟨rfl, rfl⟩ := hQ9
  sstep [nextDistinct_src, hn9, hd9]
  iterate 7 bstep [x9_0, x9_6, x9_7, x9_8, x9_9, x9_10]
  obtain ⟨v10, e10, rg10, hQ10, x10_0, x10_6, x10_7, x10_8, x10_9, x10_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ10 x10_0 x10_6 x10_7 x10_8 x10_9 x10_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, x9_0, x9_6, x9_7, x9_8, x9_9, x9_10, hn10] at hQ10 x10_6 x10_7 x10_8 x10_9 x10_10
  by_cases hd10 : s.readU8 c10 = 255
  case neg =>
    simp only [hd10, ↓reduceIte] at hQ10; obtain ⟨rfl, rfl⟩ := hQ10
    iterate 3 bstep [x10_0, x10_6, x10_7, x10_8, x10_9, x10_10]
    sstep [nextDistinct_src, hn10, hd10]
    exact fin_exit (pc := 1444) (by simp) h (by simp [set_apply, code, x10_0, x10_6, x10_7, x10_8, x10_9, x10_10]) (by simp only [after]; agree_tac hag)
  simp only [hd10, ↓reduceIte] at hQ10; obtain ⟨rfl, rfl⟩ := hQ10
  sstep [nextDistinct_src, hn10, hd10]
  iterate 7 bstep [x10_0, x10_6, x10_7, x10_8, x10_9, x10_10]
  obtain ⟨v11, e11, rg11, hQ11, x11_0, x11_6, x11_7, x11_8, x11_9, x11_10, h⟩ :=
    call_step (by simp) nextDistinct_does (by simp) trivial h
  simp only [set_apply] at hQ11 x11_0 x11_6 x11_7 x11_8 x11_9 x11_10
  simp (disch := first | decide | assumption) [Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32, rd8_w64', rd8_w64, nextAcc_w64, ENext, E8', E8, x10_0, x10_6, x10_7, x10_8, x10_9, x10_10, hn11] at hQ11 x11_6 x11_7 x11_8 x11_9 x11_10
  by_cases hd11 : s.readU8 c11 = 255
  case neg =>
    simp only [hd11, ↓reduceIte] at hQ11; obtain ⟨rfl, rfl⟩ := hQ11
    iterate 3 bstep [x11_0, x11_6, x11_7, x11_8, x11_9, x11_10]
    sstep [nextDistinct_src, hn11, hd11]
    exact fin_exit (pc := 1444) (by simp) h (by simp [set_apply, code, x11_0, x11_6, x11_7, x11_8, x11_9, x11_10]) (by simp only [after]; agree_tac hag)
  simp only [hd11, ↓reduceIte] at hQ11; obtain ⟨rfl, rfl⟩ := hQ11
  sstep [nextDistinct_src, hn11, hd11]
  iterate 2 bstep [x11_0, x11_6, x11_7, x11_8, x11_9, x11_10]
  have hg0 : Gap s (reg 1) c1 := hn1 ▸ gap_of_next hc0 hnd hl0
  have hg1 : Gap s c1 c2 := hn2 ▸ gap_of_next hc1 hd1 hl1
  have hg2 : Gap s c2 c3 := hn3 ▸ gap_of_next hc2 hd2 hl2
  have hg3 : Gap s c3 c4 := hn4 ▸ gap_of_next hc3 hd3 hl3
  have hg4 : Gap s c4 c5 := hn5 ▸ gap_of_next hc4 hd4 hl4
  have hg5 : Gap s c5 c6 := hn6 ▸ gap_of_next hc5 hd5 hl5
  have hg6 : Gap s c6 c7 := hn7 ▸ gap_of_next hc6 hd6 hl6
  have hg7 : Gap s c7 c8 := hn8 ▸ gap_of_next hc7 hd7 hl7
  have hg8 : Gap s c8 c9 := hn9 ▸ gap_of_next hc8 hd8 hl8
  have hg9 : Gap s c9 c10 := hn10 ▸ gap_of_next hc9 hd9 hl9
  have key := wphase2 hH hL (by simp only [writeU64_cpiHandler]; rw [← hes]) hsp (by agree_tac hag) hc0 hc1 hc2 hc3
    hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hix hprog hn12 hn13 hl0 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10
    hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 (by simp [set_apply, x11_9]) (by simp [set_apply, x11_10])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    (by simp (disch := decide) only [Kit.readU64_writeU64_same, rdlit64])
    h
  unfold wrest2 at key
  sstep_at key
  exact key

end Spec.Amm
