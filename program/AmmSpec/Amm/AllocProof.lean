import AmmSpec.Amm.A1Buf

/-!
# The AMM build's signed zero-byte `Allocate`

lean-svm's `systemAllocateSigned` is the build's function at 251: the System program, the account and the space in
r1..r3, the seed tag in r4, and in r5 the address of two words, the key seed's address and the bump.
`alloc_refines`: it does what the source's `systemAllocateSigned` does.
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

/-- The function at 251 does what the source's `systemAllocateSigned` does: called with the System program, the
account (in the input region, with at most 10 MiB of data) and the space in r1..r3, the tag in r4 and at r5 (below
the callee's frame) the key seed's address (in the input region) and the bump, on a memory `env` agreeing from
`inputStart` up with the source's `s`, it returns the source's code, leaves a memory agreeing with the source's from
`inputStart` up, and every byte below its frame as it was. -/
def AllocRefines : Prop :=
  ∀ (reg : Nat → UInt64) (f : Frame) (fs : List Frame) (env s : SvmState) (o : Out) (key : UInt64) (bump : UInt8),
    fs.length + 2 < 64 → CpiSeesContents s.cpiHandler → env.cpiHandler = s.cpiHandler →
    AgreeFrom inputStart env s → InInput (reg 1) → InInput (reg 2) →
    (s.readU64 (reg 2 + 80)).toNat ≤ 10485760 → inputStart.toNat ≤ key.toNat → key.toNat + 32 < 2 ^ 64 →
    env.readU64 (reg 5) = key → env.readU64 (reg 5 + 8) = bump.toUInt64 →
    (reg 5).toNat + 16 + 4096 ≤ (reg 10).toNat →
    (reg 10).toNat + 4096 ≤ inputStart.toNat → 4096 ≤ (reg 10).toNat →
    1024 ≤ s.stackSp.toNat → s.stackSp.toNat + 144 ≤ inputStart.toNat →
    Halts is ⟨reg, 251, f :: fs, env⟩ o →
    ∃ env', Returns is f fs (code (CPI.systemAllocateSigned (reg 1) (reg 2) (reg 3) (reg 4).toUInt32 key bump s)) env' o ∧
      AgreeFrom inputStart env' (after (CPI.systemAllocateSigned (reg 1) (reg 2) (reg 3) (reg 4).toUInt32 key bump s)) ∧
      { env with mem := env'.mem } = env' ∧ ∀ x : UInt64, x.toNat + 384 < (reg 10).toNat → env'.mem x = env.mem x

theorem alloc_refines : AllocRefines := by
  intro reg f fs env s o key bump hfs hH hcpi hag hs hp hlp hk1 hk2 r5k r5b hr5 hr10 hr10' hsp hsp' h
  rw [Kit.systemAllocateSigned_eq, sysAlloc_eq]
  obtain ⟨lo, hlo, hloN⟩ : ∃ lo, reg 10 = lo + 384 ∧ lo.toNat + 384 = (reg 10).toNat :=
    ⟨reg 10 - 384, by simp, by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega⟩
  rw [← hloN] at hr5 hr10 hr10'
  have hin := inputStart.toNat_lt
  have hinN : inputStart.toNat = 17179869184 := rfl
  have hb : lo.toNat + 4096 < 2 ^ 64 := by omega
  have w0 : (env.writeU64 (lo + 152) (reg 4)).readU64 (reg 5) = key := by
    rw [Kit.readU64_writeU64_disjoint _ _ _ _ (by addr_omega) (by addr_omega) (by addr_omega)]; exact r5k
  have w1 : ((env.writeU64 (lo + 152) (reg 4)).writeU64 (lo + 168) key).readU64 (reg 5 + 8) = bump.toUInt64 := by
    rw [Kit.readU64_writeU64_disjoint _ _ _ _ (by addr_omega) (by addr_omega) (by addr_omega),
      Kit.readU64_writeU64_disjoint _ _ _ _ (by addr_omega) (by addr_omega) (by addr_omega)]; exact r5b
  iterate 24 (rw [halts_iff] at h; simp [step, set_apply, Src.get, alu64, load, store, hlo, UInt64.add_assoc,
    w0, w1, set_set_same] at h)
  gen_env_as h e he
  obtain ⟨-, E1, R1, ⟨-, hE1⟩, -, x16, x17, x18, x19, x110, h⟩ :=
    call_step (by simp) writeAccountInfo_does (by simp; omega) trivial h
  simp only [set_apply] at hE1 x16 x17 x18 x19 x110
  simp at hE1 x16 x17 x18 x19 x110
  subst hE1
  gen_env_as h e1 he1
  have q : ∀ d : UInt64, d.toNat + 8 ≤ 240 → e1.readU64 (lo + d) = e.readU64 (lo + d) := fun d hd => by
    rw [← he1, rd_wInfo_below hb (by decide) (by simp; omega)]
  have e152 : e1.readU64 (lo + 152) = reg 4 := by
    rw [q 152 (by decide), ← he]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.rd_w8_off,
      Kit.rd_w32_off, Kit.readU64_writeU64_same]
  have e160 : e1.readU64 (lo + 160) = bump.toUInt64 := by
    rw [q 160 (by decide), ← he]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.rd_w8_off,
      Kit.rd_w32_off, Kit.readU64_writeU64_same]
  have e168 : e1.readU64 (lo + 168) = key := by
    rw [q 168 (by decide), ← he]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.rd_w8_off,
      Kit.rd_w32_off, Kit.readU64_writeU64_same]
  have e176 : e1.readU64 (lo + 176) = lo + 184 := by
    rw [q 176 (by decide), ← he]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.rd_w8_off,
      Kit.rd_w32_off, Kit.readU64_writeU64_same]
  have hbt : (bump.toUInt64).toUInt8 = bump := by simp
  iterate 31 (rw [halts_iff] at h; simp (disch := first | decide | assumption) [step, set_apply, Src.get, alu64, load,
    store, set_set_same, hlo, UInt64.add_assoc, x16, x17, x18, x19, x110, e152, e160, e168, e176, Kit.rd_w64_off,
    Kit.rd_w8_off, Kit.rd_w32_off] at h)
  gen_env_as h E2 hE2
  have hmem : E2 = a1Buf ((((env.writeU64 (lo + 152) (reg 4)).writeU64 (lo + 168) key).writeU64 (lo + 160)
      bump.toUInt64).writeU64 (lo + 176) (lo + 184)) (lo + 184) (reg 1) (reg 2) (reg 3) (reg 4).toUInt32 key bump := by
    rw [← hE2, ← he1, ← he]; unfold a1Buf; simp only [UInt64.add_assoc, UInt64.reduceAdd]
  rw [hmem] at h
  clear hmem hE2
  generalize hE : (((env.writeU64 (lo + 152) (reg 4)).writeU64 (lo + 168) key).writeU64 (lo + 160)
      bump.toUInt64).writeU64 (lo + 176) (lo + 184) = E at h
  have hEc : E.cpiHandler = s.cpiHandler := by rw [← hE]; simp [hcpi]
  have hEfr : ∀ a : UInt64, a.toNat < lo.toNat + 152 ∨ lo.toNat + 184 ≤ a.toNat → E.mem a = env.mem a := by
    intro a ha; rw [← hE]
    rw [Kit.mem_writeU64_outside _ _ _ _ (by addr_omega) (by addr_omega),
      Kit.mem_writeU64_outside _ _ _ _ (by addr_omega) (by addr_omega),
      Kit.mem_writeU64_outside _ _ _ _ (by addr_omega) (by addr_omega),
      Kit.mem_writeU64_outside _ _ _ _ (by addr_omega) (by addr_omega)]
  have hb2N : (s.stackSp - 200).toNat + 200 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have frame1 : ∀ a : UInt64, a.toNat < lo.toNat →
      (a1Buf E (lo + 184) (reg 1) (reg 2) (reg 3) (reg 4).toUInt32 key bump).mem a = env.mem a := by
    intro a ha
    rw [a1Buf_frame _ _ _ _ _ _ _ (by rw [UInt64.toNat_add]; simp; omega) a (by left; rw [UInt64.toNat_add]; simp; omega),
      hEfr a (by omega)]
  have hagE : ∀ a : UInt64, inputStart.toNat ≤ a.toNat → E.mem a = ({ s with stackSp := s.stackSp - 200 }).mem a :=
    fun a ha => (hEfr a (by omega)).trans (hag a ha)
  have hb184 : (lo + 184).toNat = lo.toNat + 184 := by rw [UInt64.toNat_add]; simp; omega
  obtain ⟨rc, t1, t2, i1, i2, hagt, ht1, ht2⟩ := invoke_a1Buf (m1 := E) (m2 := { s with stackSp := s.stackSp - 200 })
    (b1 := lo + 184) (b2 := s.stackSp - 200) (sys := reg 1) (pda := reg 2) (space := reg 3)
    (tag := (reg 4).toUInt32) (key := key) (bump := bump)
    (by rw [hEc]; exact hH) (by rw [hEc]) (by omega) (by omega) (by omega) (by omega) hagE hs hp ⟨hk1, hk2⟩
  have e184 : s.stackSp - 200 + 184 = s.stackSp - 200 + 96 + 88 := by rw [UInt64.add_assoc]; rfl
  rw [e184, i2]; simp only [andThen_ok]
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at i1
  rw [halts_iff] at h; simp [step, syscall, set_apply, i1] at h
  have fr : ∀ w : UInt64, w.toNat + 384 < (reg 10).toNat → t1.mem w = env.mem w := by
    intro w hw
    rw [← hloN] at hw
    have rE : E.readU64 (reg 2 + 80) = s.readU64 (reg 2 + 80) :=
      Kit.readU64_congr fun k hk => by
        have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
        exact hagE _ (by have := hp.1; have := hp.2; rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega)
    have := a1Buf_preserves (m := E) (b := lo + 184) (by omega) hp (by rw [rE]; exact hlp)
      (by simpa only [UInt64.add_assoc, UInt64.reduceAdd] using i1) w (by omega)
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
