import AmmSpec.Amm.BurnProof

/-!
# The AMM build's signed token mint

lean-svm's `tokenMintToSigned` shares one outlined function, `cpiExecMintTo` (Kit's copy `Kit.cpiExecMT`): in
build/lean_amm.so it is at 1856, the token program in r1, the three accounts' words at r2, the amount in r3, the
signer seeds in r4. `mint_refines`: it does what the source's `cpiExecMT` does.
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

/-- The function at 1856 does what the source's `cpiExecMT` does: called with the token program in r1, the three
accounts' words at r2 (below the callee's frame; each account in the input region with at most 10 MiB of data), the
amount in r3 and the signer seeds in r4, on a memory `env` agreeing from `inputStart` up with the source's `s` (whose
`cpiExecMT` reads its three accounts at `accs` and its seeds at `sig`, with the same contents), it returns the source's
code and leaves a memory agreeing with the source's from `inputStart` up, and every byte below its frame as it was.
The seeds must not lie where either side writes its frame (`SeedsOutside`): the build writes `[r10 − 384, r10)`, the
source `[stackSp − 272, stackSp)`. -/
def MintRefines : Prop :=
  ∀ (reg : Nat → UInt64) (f : Frame) (fs : List Frame) (env s : SvmState) (o : Out) (accs sig : UInt64),
    fs.length + 2 < 64 → CpiSeesContents s.cpiHandler → env.cpiHandler = s.cpiHandler →
    AgreeFrom inputStart env s →
    (∀ k : UInt64, k < 3 → env.readU64 (reg 2 + 8 * k) = s.readU64 (accs + 8 * k) ∧
      InInput (s.readU64 (accs + 8 * k)) ∧ (s.readU64 (s.readU64 (accs + 8 * k) + 80)).toNat ≤ 10485760) →
    (reg 2).toNat + 24 + 4096 ≤ (reg 10).toNat →
    InInput (reg 1) →
    seedView env.mem (reg 4) 1 = seedView s.mem sig 1 →
    SeedsOutside env.mem (reg 4) (reg 10 - 384) (reg 10) → SeedsOutside s.mem sig (s.stackSp - 272) s.stackSp →
    (reg 10).toNat + 4096 ≤ inputStart.toNat → 4096 ≤ (reg 10).toNat →
    1024 ≤ s.stackSp.toNat → s.stackSp.toNat + 72 ≤ inputStart.toNat →
    Halts is ⟨reg, 1856, f :: fs, env⟩ o →
    ∃ env', Returns is f fs (code (Kit.cpiExecMT (reg 1) accs (reg 3) sig s)) env' o ∧
      AgreeFrom inputStart env' (after (Kit.cpiExecMT (reg 1) accs (reg 3) sig s)) ∧
      { env with mem := env'.mem } = env' ∧ ∀ x : UInt64, x.toNat + 384 < (reg 10).toNat → env'.mem x = env.mem x

theorem mint_refines : MintRefines := by
  intro reg f fs env s o accs sig hfs hH hcpi hag hacc hr2 ht hseed so1 so2 hr10 hr10' hsp hsp' h
  rw [cpiExecMT_eq]
  obtain ⟨lo, hlo, hloN⟩ : ∃ lo, reg 10 = lo + 384 ∧ lo.toNat + 384 = (reg 10).toNat :=
    ⟨reg 10 - 384, by simp, by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega⟩
  rw [← hloN] at hr2 hr10 hr10'
  rw [hlo, UInt64.add_sub_cancel] at so1
  obtain ⟨a0, hx, hlx⟩ := hacc 0 (by decide)
  obtain ⟨a1, hy, hly⟩ := hacc 1 (by decide)
  obtain ⟨a2, hz, hlz⟩ := hacc 2 (by decide)
  simp only [UInt64.reduceMul, UInt64.add_zero] at a0 a1 a2 hx hy hz hlx hly hlz
  have hin := inputStart.toNat_lt
  have hinN : inputStart.toNat = 17179869184 := rfl
  have rr : ∀ d : UInt64, d.toNat ≤ 16 → (env.writeU64 (lo + 96) (reg 4)).readU64 (reg 2 + d) = env.readU64 (reg 2 + d) :=
    fun d hd => Kit.readU64_writeU64_disjoint env (lo + 96) (reg 2 + d) (reg 4) (by addr_omega) (by addr_omega) (by addr_omega)
  have w0 := rr 0 (by decide); rw [UInt64.add_zero, a0] at w0
  have w1 := rr 8 (by decide); rw [a1] at w1
  have w2 := rr 16 (by decide); rw [a2] at w2
  clear rr a0 a1 a2 hacc
  generalize s.readU64 accs = x at *
  generalize s.readU64 (accs + 8) = y at *
  generalize s.readU64 (accs + 16) = z at *
  have hb : lo.toNat + 4096 < 2 ^ 64 := by omega
  iterate 35 (rw [halts_iff] at h; simp [step, set_apply, Src.get, alu64, load, store, hlo, UInt64.add_assoc,
    w0, w1, w2, set_set_same] at h)
  gen_env_as h e he
  obtain ⟨-, E1, R1, ⟨-, hE1⟩, -, x16, x17, x18, x19, x110, h⟩ :=
    call_step (by simp) writeAccountInfo_does (by simp; omega) trivial h
  simp only [set_apply] at hE1 x16 x17 x18 x19 x110
  simp at hE1 x16 x17 x18 x19 x110
  subst hE1
  iterate 3 (rw [halts_iff] at h; simp [step, set_apply, Src.get, alu64, load, store, set_set_same, hlo,
    UInt64.add_assoc, x16, x17, x18, x19, x110] at h)
  obtain ⟨-, E2, R2, ⟨-, hE2⟩, -, x26, x27, x28, x29, x210, h⟩ :=
    call_step (by simp) writeAccountInfo_does (by simp; omega) trivial h
  simp only [set_apply] at hE2 x26 x27 x28 x29 x210
  simp [x16, x17, x18, x19, x110] at hE2 x26 x27 x28 x29 x210
  subst hE2
  iterate 3 (rw [halts_iff] at h; simp [step, set_apply, Src.get, alu64, load, store, set_set_same, hlo,
    UInt64.add_assoc, x26, x27, x28, x29, x210] at h)
  obtain ⟨-, E3, R3, ⟨-, hE3⟩, -, x36, x37, x38, x39, x310, h⟩ :=
    call_step (by simp) writeAccountInfo_does (by simp; omega) trivial h
  simp only [set_apply] at hE3 x36 x37 x38 x39 x310
  simp [x26, x27, x28, x29, x210] at hE3 x36 x37 x38 x39 x310
  subst hE3
  gen_env_as h e1 he1
  have q : ∀ d : UInt64, d.toNat + 8 ≤ 200 → e1.readU64 (lo + d) = e.readU64 (lo + d) := fun d hd => by
    rw [← he1, rd_wInfo_below hb (by decide) (by simp; omega), rd_wInfo_below hb (by decide) (by simp; omega),
      rd_wInfo_below hb (by decide) (by simp; omega)]
  have e104 : e1.readU64 (lo + 104) = lo + 112 := by
    rw [q 104 (by decide), ← he]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.rd_w8_off,
      Kit.readU64_writeU64_same]
  have e96 : e1.readU64 (lo + 96) = reg 4 := by
    rw [q 96 (by decide), ← he]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.rd_w8_off,
      Kit.readU64_writeU64_same]
  have e88 : e1.readU64 (lo + 88) = lo + 152 := by
    rw [q 88 (by decide), ← he]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.rd_w8_off,
      Kit.readU64_writeU64_same]
  have e80 : e1.readU64 (lo + 80) = lo + 368 := by
    rw [q 80 (by decide), ← he]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.rd_w8_off,
      Kit.readU64_writeU64_same]
  iterate 13 (rw [halts_iff] at h; simp (disch := first | decide | assumption) [step, set_apply, Src.get, alu64, load,
    store, set_set_same, hlo, UInt64.add_assoc, x36, x37, x38, x39, x310, e104, e96, e88, e80, Kit.rd_w64_off] at h)
  have hmem : ((((e1.writeU64 (lo + 112) (reg 1 + 8)).writeU64 (lo + 120) (lo + 152)).writeU64 (lo + 128) 3).writeU64
      (lo + 136) (lo + 368)).writeU64 (lo + 144) 9 =
      t3Buf ((((env.writeU64 (lo + 96) (reg 4)).writeU64 (lo + 104) (lo + 112)).writeU64 (lo + 88) (lo + 152)).writeU64
        (lo + 80) (lo + 368)) (lo + 112) (reg 1) x y z 7 (reg 3) := by
    rw [← he1, ← he]; unfold t3Buf; simp only [UInt64.add_assoc, UInt64.reduceAdd]
  rw [hmem] at h
  generalize hE : (((env.writeU64 (lo + 96) (reg 4)).writeU64 (lo + 104) (lo + 112)).writeU64 (lo + 88) (lo + 152)).writeU64
    (lo + 80) (lo + 368) = E at h
  have hEc : E.cpiHandler = s.cpiHandler := by rw [← hE]; simp [hcpi]
  have hEfr : ∀ a : UInt64, a.toNat < lo.toNat + 80 ∨ lo.toNat + 112 ≤ a.toNat → E.mem a = env.mem a := by
    intro a ha; rw [← hE]
    rw [Kit.mem_writeU64_outside _ _ _ _ (by addr_omega) (by addr_omega),
      Kit.mem_writeU64_outside _ _ _ _ (by addr_omega) (by addr_omega),
      Kit.mem_writeU64_outside _ _ _ _ (by addr_omega) (by addr_omega),
      Kit.mem_writeU64_outside _ _ _ _ (by addr_omega) (by addr_omega)]
  have hb2N : (s.stackSp - 272).toNat + 272 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hb1N : (lo + 112).toNat = lo.toNat + 112 := by rw [UInt64.toNat_add]; simp; omega
  have h384 : (lo + 384).toNat = lo.toNat + 384 := by rw [← hlo]; exact hloN.symm
  have frame1 : ∀ a : UInt64, a.toNat < lo.toNat ∨ (lo + 384).toNat ≤ a.toNat →
      (t3Buf E (lo + 112) (reg 1) x y z 7 (reg 3)).mem a = env.mem a := by
    intro a ha; rw [h384] at ha
    rw [t3Buf_frame _ _ _ _ _ _ _ (by omega) a (by omega), hEfr a (by omega)]
  have frame2 : ∀ a : UInt64, a.toNat < (s.stackSp - 272).toNat ∨ s.stackSp.toNat ≤ a.toNat →
      (t3Buf { s with stackSp := s.stackSp - 272 } (s.stackSp - 272) (reg 1) x y z 7 (reg 3)).mem a = s.mem a := by
    intro a ha
    exact t3Buf_frame _ _ _ _ _ _ _ (by omega) a (by omega)
  have hagE : ∀ a : UInt64, inputStart.toNat ≤ a.toNat → E.mem a = ({ s with stackSp := s.stackSp - 272 }).mem a :=
    fun a ha => (hEfr a (by omega)).trans (hag a ha)
  have key : seedView (t3Buf E (lo + 112) (reg 1) x y z 7 (reg 3)).mem (reg 4) 1 =
      seedView (t3Buf { s with stackSp := s.stackSp - 272 } (s.stackSp - 272) (reg 1) x y z 7 (reg 3)).mem sig 1 := by
    rw [so1 _ frame1, hseed, ← so2 _ frame2]
  obtain ⟨rc, t1, t2, i1, i2, hagt, ht1, ht2⟩ := invoke_t3Buf (m1 := E) (m2 := { s with stackSp := s.stackSp - 272 })
    (b1 := lo + 112) (b2 := s.stackSp - 272) (sp1 := reg 4) (sl1 := 1) (sp2 := sig) (sl2 := 1) (tp := reg 1) (x := x)
    (y := y) (z := z) (op := 7) (amt := reg 3)
    (by rw [hEc]; exact hH) (by rw [hEc]) (by omega) (by omega) (by omega) (by omega) hagE ht hx hy hz key
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at i1
  rw [i2]; simp only [andThen_ok]
  rw [halts_iff] at h; simp [step, syscall, set_apply, i1] at h
  have fr : ∀ w : UInt64, w.toNat + 384 < (reg 10).toNat → t1.mem w = env.mem w := by
    intro w hw
    rw [← hloN] at hw
    have rE : ∀ a : UInt64, InInput a → E.readU64 (a + 80) = s.readU64 (a + 80) := fun a ha =>
      Kit.readU64_congr fun k hk => by
        have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
        exact hagE _ (by have := ha.1; have := ha.2; rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega)
    have := t3Buf_preserves (m := E) (b := lo + 112) (by omega) hx hy hz (by rw [rE _ hx]; exact hlx)
      (by rw [rE _ hy]; exact hly) (by rw [rE _ hz]; exact hlz) (by simpa only [UInt64.add_assoc, UInt64.reduceAdd] using i1) w
      (by omega)
    rw [this, frame1 w (by omega)]
  have eta : { env with mem := t1.mem } = t1 := by
    rw [← ht1, ← hE]
    simp only [writeU64_logs, writeU64_stackSp, writeU64_slot, writeU64_epochStartTimestamp, writeU64_epoch,
      writeU64_leaderScheduleEpoch, writeU64_unixTimestamp, writeU64_cpiHandler]
  by_cases hrc : rc = 0
  · subst hrc
    iterate 3 (rw [halts_iff] at h; simp [step, set_apply, Src.get, jumpTaken, alu64] at h)
    exact ⟨t1, by simpa [code, set_apply] using exit_returns (by simp) h, by simpa [after] using hagt, eta, fr⟩
  · iterate 3 (rw [halts_iff] at h; simp [step, set_apply, Src.get, jumpTaken, alu64, hrc] at h)
    exact ⟨t1, by simpa [code, set_apply, hrc] using exit_returns (by simp) h, by simpa [after, hrc] using hagt, eta, fr⟩

end Spec.Amm
