import AmmSpec.Amm.WLemmas

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

section
open LeanSVM.Math LeanSVM.CPI LeanAmm

/-- The withdrawal's source from its burn (`LeanAmm.withdraw`'s text from there). -/
def wrest4 (a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB : UInt64) (shares outA outB newA newB newSupply : UInt64)
    (bump decA decB : UInt8) : SolanaM Unit := do
  let d := AccountView.dataPtr c1
  tokenBurn c11 c10 c9 a0 shares
  tokenTransferCheckedSigned pA c5 c3 c7 c2 outA decA tagAuth (AccountView.keyPtr c1) bump
  tokenTransferCheckedSigned pB c6 c4 c8 c2 outB decB tagAuth (AccountView.keyPtr c1) bump
  storeU64 d offResA newA
  storeU64 d offResB newB
  storeU64 d offShares newSupply

end

/-- A slot read after a store into an account's data. -/
theorem rd_w64_in1 {e : SvmState} {c v : UInt64} (hc : InInput c) (k : UInt64) (hk : k.toNat ≤ 2 ^ 20)
    (A : UInt64) (hA : A.toNat + 8 ≤ inputStart.toNat) : (e.writeU64 (c + k) v).readU64 A = e.readU64 A := by
  have := inIn_add hc k hk
  have hin := inputStart.toNat_lt
  exact Kit.readU64_writeU64_disjoint _ _ _ _
    (Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega)))
    (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))
    (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))

/-- The withdrawal from 1349 (the amounts worked out and checked) to its end, against `wrest4`: the burn, the two
signed transfers and the pool's stores. -/
theorem wphase4 {f : Frame} {o : Out} {s E : SvmState} {rg : Nat → UInt64}
    {a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB shares outA outB newA newB newSupply : UInt64}
    {bump decA decB : UInt8}
    (hH : CpiSeesContents s.cpiHandler) (hL : CpiLensBounded s.cpiHandler) (hcpi : E.cpiHandler = s.cpiHandler)
    (hsp : 0x200001000 - 16 ≤ s.stackSp.toNat) (hsp' : s.stackSp.toNat ≤ 0x200001000)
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
    (r6 : rg 6 = bump.toUInt64) (r7 : rg 7 = shares) (r8 : rg 8 = c11) (r9 : rg 9 = c1) (r10 : rg 10 = 0x200002000)
    (s0 : E.readU64 8589942440 = a0) (s2 : E.readU64 8589942480 = c2) (s3 : E.readU64 8589942552 = c3)
    (s4 : E.readU64 8589942544 = c4) (s5 : E.readU64 8589942536 = c5) (s6 : E.readU64 8589942528 = c6)
    (s7 : E.readU64 8589942520 = c7) (s8 : E.readU64 8589942512 = c8) (s9 : E.readU64 8589942504 = c9)
    (s10 : E.readU64 8589942496 = c10) (s11 : E.readU64 8589942472 = pA) (s12 : E.readU64 8589942464 = pB)
    (s13 : E.readU64 8589942560 = newA) (s14 : E.readU64 8589942488 = newB) (s15 : E.readU64 8589942456 = newSupply)
    (s16 : E.readU64 8589942448 = decA.toUInt64) (s17 : E.readU64 8589942416 = decB.toUInt64)
    (s18 : E.readU64 8589942432 = outA) (s19 : E.readU64 8589942424 = outB)
    (h : Halts is ⟨rg, 1349, [f], E⟩ o) :
    Fin f o (wrest4 a0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 pA pB shares outA outB newA newB newSupply bump decA decB s) := by
  unfold wrest4
  have hin := inputStart.toNat_lt
  have hinN : inputStart.toNat = 17179869184 := rfl
  have hs0 : s.stackSp.toNat + 72 ≤ inputStart.toNat := by omega
  sstep []
  iterate 6 bstep [r6, r7, r8, r9, r10, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  obtain ⟨env1, ⟨rgR, e0, e6, e7, e8, e9, e10, h⟩, hagT, hetaT, hfrT⟩ :=
    burn_refines _ _ _ E s _ (by simp) hH hcpi hag (by simpa [set_apply] using hc11) (by simpa [set_apply] using hc10)
      (by simpa [set_apply] using hc9) (by simpa [set_apply] using hc0) (by simpa [set_apply] using hl10)
      (by simpa [set_apply] using hl9) (by simpa [set_apply] using hl0) (by simp [set_apply, inputStart])
      (by simp [set_apply]) (by omega) hs0 h
  simp only [set_apply] at e0 e6 e7 e8 e9 e10 hagT hfrT
  simp at e0 e6 e7 e8 e9 e10 hagT hfrT
  rcases burn_cases c11 c10 c9 a0 shares s with ⟨⟨hok, hk0⟩ | ⟨herr, hkne⟩, hcA, hspA⟩
  case inr =>
    rw [herr]
    iterate 3 bstep [e0, e6, e7, e8, e9, e10, hkne]
    exact fin_exit (pc := 1444) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, e0]) (by simp only [after]; exact hagT)
  rw [hok]
  simp only [andThen_ok]
  -- the burn keeps the lengths of the accounts the transfers are passed
  have bk : ∀ w : UInt64, InInput w → Gap s a0 w → Gap s w c9 →
      (after (CPI.tokenBurn c11 c10 c9 a0 shares s)).readU64 (w + 80) = s.readU64 (w + 80) := fun w hw g1 g2 =>
    burn_keep_len (by omega) hs0 hw hc10 hc9 hc0 hl10 hl9 hl0 (fun a _ h2 => away_gt (Gap.trans g2 hg9) h2)
      (fun a _ h2 => away_gt g2 h2) (fun a h1 _ => away_lt g1 h1)
  generalize hT1 : after (CPI.tokenBurn c11 c10 c9 a0 shares s) = T1 at *
  have g23 := hg2; have g24 := Gap.trans g23 hg3; have g25 := Gap.trans g24 hg4; have g26 := Gap.trans g25 hg5
  have g27 := Gap.trans g26 hg6; have g28 := Gap.trans g27 hg7; have g29 := Gap.trans g28 hg8
  have g34 := hg3; have g35 := Gap.trans g34 hg4; have g36 := Gap.trans g35 hg5; have g37 := Gap.trans g36 hg6
  have g38 := Gap.trans g37 hg7; have g39 := Gap.trans g38 hg8
  have g45 := hg4; have g46 := Gap.trans g45 hg5; have g47 := Gap.trans g46 hg6; have g48 := Gap.trans g47 hg7
  have g49 := Gap.trans g48 hg8
  have g56 := hg5; have g57 := Gap.trans g56 hg6; have g58 := Gap.trans g57 hg7; have g59 := Gap.trans g58 hg8
  have g67 := hg6; have g68 := Gap.trans g67 hg7; have g69 := Gap.trans g68 hg8
  have g78 := hg7; have g79 := Gap.trans g78 hg8
  have g89 := hg8
  have g02 := Gap.trans hg0 hg1; have g03 := Gap.trans g02 g23; have g04 := Gap.trans g02 g24
  have g05 := Gap.trans g02 g25; have g06 := Gap.trans g02 g26; have g07 := Gap.trans g02 g27
  have g08 := Gap.trans g02 g28
  have k2 := bk c2 hc2 g02 g29; have k3 := bk c3 hc3 g03 g39; have k4 := bk c4 hc4 g04 g49
  have k5 := bk c5 hc5 g05 g59; have k6 := bk c6 hc6 g06 g69; have k7 := bk c7 hc7 g07 g79
  have k8 := bk c8 hc8 g08 g89
  clear bk
  iterate 36 bstep [e0, e6, e7, e8, e9, e10, hk0, fr_rd hfrT, r6, r7, r8, r9, r10, s0, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19]
  sstep [AccountView.keyPtr, ABI.accKeyOffset]
  have hT1N : T1.stackSp.toNat = s.stackSp.toNat - 272 := by
    rw [hspA, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp
  obtain ⟨S2, hS2eq, hS2c, hS2p, hS2a, a0', a1', a2', a3', l1, l2, l3, l4, l5, l6, l7, l8, m0, m1, m2, m3, m4⟩ :=
    ttcs_facts pA c5 c3 c7 c2 outA decA LeanAmm.tagAuth (c1 + 8) bump T1 (by omega) (by omega)
  rw [hS2eq]
  have hb2N : (T1.stackSp - 104).toNat + 104 = T1.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  generalize hb2 : T1.stackSp - 104 = b2 at *
  bstep [e0, e6, e7, e8, e9, e10]
  gen_env_as h E2 hE2
  have hc188 : inputStart.toNat ≤ (c1 + 8).toNat ∧ (c1 + 8).toNat + 32 < 2 ^ 64 := by
    have := inIn_add hc1 8 (by decide); omega
  have g1 : memReadU64 E2.mem (8589942672 + 88) = 8589942672 + 40 := by
    rw [← hE2]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g2 : memReadU64 E2.mem (8589942672 + 96) = 3 := by
    rw [← hE2]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g3 : memReadU64 E2.mem (8589942672 + 40) = 8589942672 + 32 := by
    rw [← hE2]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g4 : memReadU64 E2.mem (8589942672 + 48) = 4 := by
    rw [← hE2]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g5 : memReadU64 E2.mem (8589942672 + 56) = c1 + 8 := by
    rw [← hE2]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g6 : memReadU64 E2.mem (8589942672 + 64) = 32 := by
    rw [← hE2]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g7 : memReadU64 E2.mem (8589942672 + 72) = 8589942672 + 36 := by
    rw [← hE2]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have g8 : memReadU64 E2.mem (8589942672 + 80) = 1 := by
    rw [← hE2]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have n0 : E2.mem (8589942672 + 32) = 97 := by
    rw [← hE2]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have n1 : E2.mem (8589942672 + 33) = 117 := by
    rw [← hE2]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have n2 : E2.mem (8589942672 + 34) = 116 := by
    rw [← hE2]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have n3 : E2.mem (8589942672 + 35) = 104 := by
    rw [← hE2]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have n4 : E2.mem (8589942672 + 36) = bump := by
    rw [← hE2]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_self]
  have m0' : S2.mem (b2 + 32) = 97 := by rw [m0]; decide
  have m1' : S2.mem (b2 + 33) = 117 := by rw [m1]; decide
  have m2' : S2.mem (b2 + 34) = 116 := by rw [m2]; decide
  have m3' : S2.mem (b2 + 35) = 104 := by rw [m3]; decide
  have hE2c : E2.cpiHandler = S2.cpiHandler := by
    rw [← hE2, hS2c, hcA]; simp only [writeU64_cpiHandler, writeU32_cpiHandler, writeU8_cpiHandler]
    rw [← hetaT]; exact hcpi
  have hagE2 : AgreeFrom inputStart E2 S2 := by
    rw [← hE2]; refine AgreeFrom.trans ?_ hS2a.symm; agree_tac hagT
  have hb288 : b2 + 88 ≠ 0 := fun e => by
    have := congrArg UInt64.toNat e; rw [UInt64.toNat_add] at this; simp at this; omega
  have L : ∀ w : UInt64, InInput w → T1.readU64 (w + 80) = s.readU64 (w + 80) →
      (s.readU64 (w + 80)).toNat ≤ 10485760 → (S2.readU64 (w + 80)).toNat ≤ 10485760 := fun w hw he hl =>
    len_agree hS2a hw (by rw [he]; exact hl)
  obtain ⟨env2, ⟨rgS, f0, f6, f7, f8, f9, f10, h⟩, hagT2, hetaT2, hfrT2⟩ :=
    transfer_refines _ _ _ _ S2 _ b2 (b2 + 88) (by simp) (by rw [hS2c, hcA]; exact hH) hE2c hagE2
      (by
        intro k hk
        rcases lt4_cases hk with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceMul]
        · refine ⟨?_, by rw [a0']; exact hc5.1, by rw [a0']; exact hc5.2, by rw [a0']; exact L _ hc5 k5 hl5⟩
          rw [a0', ← hE2]; simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
        · refine ⟨?_, by rw [a1']; exact hc3.1, by rw [a1']; exact hc3.2, by rw [a1']; exact L _ hc3 k3 hl3⟩
          rw [a1', ← hE2]; simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
        · refine ⟨?_, by rw [a2']; exact hc7.1, by rw [a2']; exact hc7.2, by rw [a2']; exact L _ hc7 k7 hl7⟩
          rw [a2', ← hE2]; simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
        · refine ⟨?_, by rw [a3']; exact hc2.1, by rw [a3']; exact hc2.2, by rw [a3']; exact L _ hc2 k2 hl2⟩
          rw [a3', ← hE2]; simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32])
      (by simp [set_apply]) (by simp [set_apply]; exact hpA.1) (by simp [set_apply]; exact hpA.2)
      (iff_of_false (by simp [set_apply]) hb288)
      (fun _ => by
        simp only [set_apply]; simp only [show (5 : Nat) ≠ 10 from by decide, show (5 : Nat) ≠ 1 from by decide,
          show (5 : Nat) = 5 from rfl, ite_true, ite_false]
        rw [hS2p]
        refine ⟨?_, ?_, ?_⟩
        · show seedView E2.mem (8589942672 + 88) 1 = _
          rw [seedView_layout g1 g2 g3 g4 g5 g6 g7 g8 n0 n1 n2 n3 n4,
            seedView_layout l1 l2 l3 l4 l5 l6 l7 l8 m0' m1' m2' m3' m4, bytes_agree hagE2 hc188.1 (by omega)]
        · simp
          exact seedsOutside_layout (b := 8589942672) g1 g2 g3 g4 g5 g6 g7 g8 n0 n1 n2 n3 n4 (by decide) hc188.2
            (Or.inl (by decide)) (Or.inr (by simp [inputStart] at hc188 ⊢; omega))
        · exact seedsOutside_layout l1 l2 l3 l4 l5 l6 l7 l8 m0' m1' m2' m3' m4 (by omega) hc188.2
            (Or.inr (by omega)) (Or.inr (by simp [inputStart] at hc188 ⊢; omega)))
      (by simp [set_apply, inputStart]) (by simp [set_apply]) (by rw [hS2p]; omega) (by rw [hS2p]; omega) h
  simp only [set_apply] at f0 f6 f7 f8 f9 f10 hagT2 hfrT2
  simp at f0 f6 f7 f8 f9 f10 hagT2 hfrT2
  rcases cpiExecTC_cases pA b2 outA decA (b2 + 88) S2 with ⟨⟨hok2, hk2⟩ | ⟨herr2, hkne2⟩, hcB, hspB⟩
  case inr =>
    rw [herr2]
    iterate 3 bstep [f0, f6, f7, f8, f9, f10, hkne2]
    exact fin_exit (pc := 1444) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, f0]) (by simp only [after]; exact hagT2)
  rw [hok2]
  simp only [andThen_ok]
  -- the lengths of the second transfer's accounts, after the first
  have ls : ∀ w : UInt64, InInput w → T1.readU64 (w + 80) = s.readU64 (w + 80) → S2.readU64 (w + 80) = s.readU64 (w + 80) :=
    fun w hw he => (readU64_agree hS2a (inIn_add hw 80 (by decide)).1 (by have := inIn_add hw 80 (by decide); omega)).trans he
  have q2 := ls c2 hc2 k2; have q3 := ls c3 hc3 k3; have q4 := ls c4 hc4 k4; have q5 := ls c5 hc5 k5
  have q6 := ls c6 hc6 k6; have q7 := ls c7 hc7 k7
  have hS2sp1 : 1024 ≤ S2.stackSp.toNat := by rw [hS2p]; omega
  have hS2sp2 : S2.stackSp.toNat ≤ inputStart.toNat := by rw [hS2p]; omega
  have kl6 : (after (Kit.cpiExecTC pA b2 outA decA (b2 + 88) S2)).readU64 (c6 + 80) = S2.readU64 (c6 + 80) :=
    keep_len hS2sp1 hS2sp2 hc6 fun k hk => by
      rcases lt4_cases hk with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceMul]
      · refine ⟨by rw [a0']; exact hc5, by rw [a0', q5]; exact hl5, fun a h1 h2 => by rw [a0']; exact away_lt (gap_len q5 g56) h1⟩
      · refine ⟨by rw [a1']; exact hc3, by rw [a1', q3]; exact hl3, fun a h1 h2 => by rw [a1']; exact away_lt (gap_len q3 g36) h1⟩
      · refine ⟨by rw [a2']; exact hc7, by rw [a2', q7]; exact hl7, fun a h1 h2 => by rw [a2']; exact away_gt (gap_len q6 g67) h2⟩
      · refine ⟨by rw [a3']; exact hc2, by rw [a3', q2]; exact hl2, fun a h1 h2 => by rw [a3']; exact away_lt (gap_len q2 g26) h1⟩
  have kl4 : (after (Kit.cpiExecTC pA b2 outA decA (b2 + 88) S2)).readU64 (c4 + 80) = S2.readU64 (c4 + 80) :=
    keep_len hS2sp1 hS2sp2 hc4 fun k hk => by
      rcases lt4_cases hk with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceMul]
      · refine ⟨by rw [a0']; exact hc5, by rw [a0', q5]; exact hl5, fun a h1 h2 => by rw [a0']; exact away_gt (gap_len q4 g45) h2⟩
      · refine ⟨by rw [a1']; exact hc3, by rw [a1', q3]; exact hl3, fun a h1 h2 => by rw [a1']; exact away_lt (gap_len q3 g34) h1⟩
      · refine ⟨by rw [a2']; exact hc7, by rw [a2', q7]; exact hl7, fun a h1 h2 => by rw [a2']; exact away_gt (gap_len q4 g47) h2⟩
      · refine ⟨by rw [a3']; exact hc2, by rw [a3', q2]; exact hl2, fun a h1 h2 => by rw [a3']; exact away_lt (gap_len q2 g24) h1⟩
  have kl8 : (after (Kit.cpiExecTC pA b2 outA decA (b2 + 88) S2)).readU64 (c8 + 80) = S2.readU64 (c8 + 80) :=
    keep_len hS2sp1 hS2sp2 hc8 fun k hk => by
      rcases lt4_cases hk with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceMul]
      · refine ⟨by rw [a0']; exact hc5, by rw [a0', q5]; exact hl5, fun a h1 h2 => by rw [a0']; exact away_lt (gap_len q5 g58) h1⟩
      · refine ⟨by rw [a1']; exact hc3, by rw [a1', q3]; exact hl3, fun a h1 h2 => by rw [a1']; exact away_lt (gap_len q3 g38) h1⟩
      · refine ⟨by rw [a2']; exact hc7, by rw [a2', q7]; exact hl7, fun a h1 h2 => by rw [a2']; exact away_lt (gap_len q7 g78) h1⟩
      · refine ⟨by rw [a3']; exact hc2, by rw [a3', q2]; exact hl2, fun a h1 h2 => by rw [a3']; exact away_lt (gap_len q2 g28) h1⟩
  have kl2 : ((after (Kit.cpiExecTC pA b2 outA decA (b2 + 88) S2)).readU64 (c2 + 80)).toNat ≤ 10485760 :=
    tc_len_bounded 3 (by decide) (by rw [hS2c, hcA]; exact hL) hS2sp1 hS2sp2 (by simpa using a3') fun k hk => by
      rcases lt4_cases hk with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceMul]
      · exact ⟨by rw [a0']; exact hc5, by rw [a0', q5]; exact hl5, fun _ a h1 h2 => by rw [a0']; exact away_gt (gap_len q2 g25) h2⟩
      · exact ⟨by rw [a1']; exact hc3, by rw [a1', q3]; exact hl3, fun _ a h1 h2 => by rw [a1']; exact away_gt (gap_len q2 g23) h2⟩
      · exact ⟨by rw [a2']; exact hc7, by rw [a2', q7]; exact hl7, fun _ a h1 h2 => by rw [a2']; exact away_gt (gap_len q2 g27) h2⟩
      · exact ⟨by rw [a3']; exact hc2, by rw [a3', q2]; exact hl2, fun e => absurd rfl e⟩
  have q8 := ls c8 hc8 k8
  have tl6 : ((after (Kit.cpiExecTC pA b2 outA decA (b2 + 88) S2)).readU64 (c6 + 80)).toNat ≤ 10485760 := by
    rw [kl6, q6]; exact hl6
  have tl4 : ((after (Kit.cpiExecTC pA b2 outA decA (b2 + 88) S2)).readU64 (c4 + 80)).toNat ≤ 10485760 := by
    rw [kl4, q4]; exact hl4
  have tl8 : ((after (Kit.cpiExecTC pA b2 outA decA (b2 + 88) S2)).readU64 (c8 + 80)).toNat ≤ 10485760 := by
    rw [kl8, q8]; exact hl8
  clear kl6 kl4 kl8
  generalize hT2 : after (Kit.cpiExecTC pA b2 outA decA (b2 + 88) S2) = T2 at *
  -- the frame's words the second transfer reads, through the first's stores
  have u : ∀ (A v : UInt64), A.toNat + 8 + 384 ≤ 8589946880 → A.toNat + 8 ≤ 8589942568 → E.readU64 A = v →
      env2.readU64 A = v := by
    intro A v h1 h2 he
    rw [fr_rd hfrT2 A h1, ← hE2]
    simp (disch := first | decide | addr_omega) only [rdlit64, rdlit8, rdlit32]
    rw [fr_rd hfrT A h1]; exact he
  have u6 := u _ _ (by decide) (by decide) s6; have u4 := u _ _ (by decide) (by decide) s4
  have u8 := u _ _ (by decide) (by decide) s8; have u2 := u _ _ (by decide) (by decide) s2
  have u12 := u _ _ (by decide) (by decide) s12; have u19 := u _ _ (by decide) (by decide) s19
  have u17 := u _ _ (by decide) (by decide) s17; have u13 := u _ _ (by decide) (by decide) s13
  have u14 := u _ _ (by decide) (by decide) s14; have u15 := u _ _ (by decide) (by decide) s15
  clear u
  iterate 34 bstep [f0, f6, f7, f8, f9, f10, hk2, u6, u4, u8, u2, u12, u19, u17]
  sstep []
  have hT2N : T2.stackSp.toNat = b2.toNat - 344 := by
    rw [hspB, hS2p, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp
  obtain ⟨S3, hS3eq, hS3c, hS3p, hS3a, a0'', a1'', a2'', a3'', p1, p2, p3, p4, p5, p6, p7, p8, o0, o1, o2, o3, o4⟩ :=
    ttcs_facts pB c6 c4 c8 c2 outB decB LeanAmm.tagAuth (c1 + 8) bump T2 (by omega) (by omega)
  rw [hS3eq]
  have hb3N : (T2.stackSp - 104).toNat + 104 = T2.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  generalize hb3 : T2.stackSp - 104 = b3 at *
  bstep [f0, f6, f7, f8, f9, f10]
  gen_env_as h E3 hE3
  have j1 : memReadU64 E3.mem (8589942568 + 88) = 8589942568 + 40 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have j2 : memReadU64 E3.mem (8589942568 + 96) = 3 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have j3 : memReadU64 E3.mem (8589942568 + 40) = 8589942568 + 32 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have j4 : memReadU64 E3.mem (8589942568 + 48) = 4 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have j5 : memReadU64 E3.mem (8589942568 + 56) = c1 + 8 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have j6 : memReadU64 E3.mem (8589942568 + 64) = 32 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have j7 : memReadU64 E3.mem (8589942568 + 72) = 8589942568 + 36 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have j8 : memReadU64 E3.mem (8589942568 + 80) = 1 := by
    rw [← hE3]; simp (disch := decide) only [memReadU64_eq, UInt64.reduceAdd, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
  have t0 : E3.mem (8589942568 + 32) = 97 := by
    rw [← hE3]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have t1 : E3.mem (8589942568 + 33) = 117 := by
    rw [← hE3]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have t2 : E3.mem (8589942568 + 34) = 116 := by
    rw [← hE3]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have t3 : E3.mem (8589942568 + 35) = 104 := by
    rw [← hE3]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_ne]
    simp [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; try decide
  have t4 : E3.mem (8589942568 + 36) = bump := by
    rw [← hE3]; simp (disch := decide) only [UInt64.reduceAdd, Kit.mem_writeU64_outside, Kit.mem_writeU8_self]
  have o0' : S3.mem (b3 + 32) = 97 := by rw [o0]; decide
  have o1' : S3.mem (b3 + 33) = 117 := by rw [o1]; decide
  have o2' : S3.mem (b3 + 34) = 116 := by rw [o2]; decide
  have o3' : S3.mem (b3 + 35) = 104 := by rw [o3]; decide
  have hE3c : E3.cpiHandler = S3.cpiHandler := by
    rw [← hE3, hS3c, hcB, hS2c, hcA]; simp only [writeU64_cpiHandler, writeU32_cpiHandler, writeU8_cpiHandler]
    rw [← hetaT2]; show E2.cpiHandler = _
    rw [← hE2]; simp only [writeU64_cpiHandler, writeU32_cpiHandler, writeU8_cpiHandler]
    rw [← hetaT]; exact hcpi
  have hagE3 : AgreeFrom inputStart E3 S3 := by
    rw [← hE3]; refine AgreeFrom.trans ?_ hS3a.symm; agree_tac hagT2
  have hb388 : b3 + 88 ≠ 0 := fun e => by
    have := congrArg UInt64.toNat e; rw [UInt64.toNat_add] at this; simp at this; omega
  obtain ⟨env3, ⟨rgU, w0, w6, w7, w8, w9, w10, h⟩, hagT3, hetaT3, hfrT3⟩ :=
    transfer_refines _ _ _ _ S3 _ b3 (b3 + 88) (by simp) (by rw [hS3c, hcB, hS2c, hcA]; exact hH) hE3c hagE3
      (by
        intro k hk
        rcases lt4_cases hk with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceMul]
        · refine ⟨?_, by rw [a0'']; exact hc6.1, by rw [a0'']; exact hc6.2, by rw [a0'']; exact len_agree hS3a hc6 tl6⟩
          rw [a0'', ← hE3]; simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
        · refine ⟨?_, by rw [a1'']; exact hc4.1, by rw [a1'']; exact hc4.2, by rw [a1'']; exact len_agree hS3a hc4 tl4⟩
          rw [a1'', ← hE3]; simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
        · refine ⟨?_, by rw [a2'']; exact hc8.1, by rw [a2'']; exact hc8.2, by rw [a2'']; exact len_agree hS3a hc8 tl8⟩
          rw [a2'', ← hE3]; simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32]
        · refine ⟨?_, by rw [a3'']; exact hc2.1, by rw [a3'']; exact hc2.2, by rw [a3'']; exact len_agree hS3a hc2 kl2⟩
          rw [a3'', ← hE3]; simp (disch := decide) [set_apply, Kit.readU64_writeU64_same, rdlit64, rdlit8, rdlit32])
      (by simp [set_apply]) (by simp [set_apply]; exact hpB.1) (by simp [set_apply]; exact hpB.2)
      (iff_of_false (by simp [set_apply]) hb388)
      (fun _ => by
        simp only [set_apply]; simp only [show (5 : Nat) ≠ 10 from by decide, show (5 : Nat) ≠ 1 from by decide,
          show (5 : Nat) = 5 from rfl, ite_true, ite_false]
        rw [hS3p]
        refine ⟨?_, ?_, ?_⟩
        · show seedView E3.mem (8589942568 + 88) 1 = _
          rw [seedView_layout j1 j2 j3 j4 j5 j6 j7 j8 t0 t1 t2 t3 t4,
            seedView_layout p1 p2 p3 p4 p5 p6 p7 p8 o0' o1' o2' o3' o4, bytes_agree hagE3 hc188.1 (by omega)]
        · simp
          exact seedsOutside_layout (b := 8589942568) j1 j2 j3 j4 j5 j6 j7 j8 t0 t1 t2 t3 t4 (by decide) hc188.2
            (Or.inl (by decide)) (Or.inr (by simp [inputStart] at hc188 ⊢; omega))
        · exact seedsOutside_layout p1 p2 p3 p4 p5 p6 p7 p8 o0' o1' o2' o3' o4 (by omega) hc188.2
            (Or.inr (by omega)) (Or.inr (by simp [inputStart] at hc188 ⊢; omega)))
      (by simp [set_apply, inputStart]) (by simp [set_apply]) (by rw [hS3p]; omega) (by rw [hS3p]; omega) h
  simp only [set_apply] at w0 w6 w7 w8 w9 w10 hagT3 hfrT3
  simp at w0 w6 w7 w8 w9 w10 hagT3 hfrT3
  rcases cpiExecTC_cases pB b3 outB decB (b3 + 88) S3 with ⟨⟨hok3, hk3⟩ | ⟨herr3, hkne3⟩, -, -⟩
  case inr =>
    rw [herr3]
    iterate 3 bstep [w0, w6, w7, w8, w9, w10, hkne3]
    exact fin_exit (pc := 1444) (by simp) h (by simp [fail_apply, andThen_err, set_apply, code, w0]) (by simp only [after]; exact hagT3)
  rw [hok3]
  simp only [andThen_ok]
  generalize hT3 : after (Kit.cpiExecTC pB b3 outB decB (b3 + 88) S3) = T3 at *
  have v : ∀ (A v : UInt64), A.toNat + 8 + 384 ≤ 8589946880 → A.toNat + 8 ≤ 8589942568 → env2.readU64 A = v →
      env3.readU64 A = v := by
    intro A v h1 h2 he
    rw [fr_rd hfrT3 A h1, ← hE3]
    simp (disch := first | decide | addr_omega) only [rdlit64, rdlit8, rdlit32]
    exact he
  have v13 := v _ _ (by decide) (by decide) u13; have v14 := v _ _ (by decide) (by decide) u14
  have v15 := v _ _ (by decide) (by decide) u15
  clear v
  sstep [storeU64, rawStoreU64, UInt64.add_assoc, UInt64.reduceAdd, LeanAmm.offShares]
  iterate 9 bstep [w0, w6, w7, w8, w9, w10, hk3, v13, v14, v15, rd_w64_in1]
  exact fin_exit (pc := 1436) (by simp) h (by simp [set_apply, code]) (by simp only [after]; exact ((hagT3.write64 _ _).write64 _ _).write64 _ _)

end Spec.Amm
