import AmmSpec.Amm.TcBuf
import Spec.Tactics

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

open Lean Meta Elab Tactic in
/-- `gen_env`, naming the memory and its equation. -/
elab "gen_env_as " h:ident ppSpace x:ident ppSpace hx:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let ty ← instantiateMVars decl.type
  guard (ty.isAppOfArity ``Spec.Halts 3)
  let m := ty.getArg! 1
  guard (m.isAppOfArity ``Spec.Mach.mk 4)
  let env := m.getArg! 3
  let g ← getMainGoal
  let (_, _, g') ← g.generalizeHyp #[{ expr := env, xName? := x.getId, hName? := hx.getId }] #[decl.fvarId]
  replaceMainGoal [g']

theorem rd_wInfo_below {s : SvmState} {b c d acc : UInt64} (hb : b.toNat + 4096 < 2 ^ 64) (hc : c.toNat < 4000)
    (hd : d.toNat + 8 ≤ c.toNat) : (writeInfo s (b + c) acc).readU64 (b + d) = s.readU64 (b + d) := by
  unfold writeInfo
  simp (disch := region_omega) only [Kit.readU64_writeU8_outside, Kit.readU64_writeU64_disjoint]

theorem transfer_refines : TransferRefines := by
  intro reg f fs env s o accs sig hfs hH hcpi hag hacc hr2 hr1 hr1' hsig hseed hr10 hr10' hsp hsp' h
  rw [cpiExecTC_eq]
  obtain ⟨lo, hlo, hloN⟩ : ∃ lo, reg 10 = lo + 384 ∧ lo.toNat + 384 = (reg 10).toNat :=
    ⟨reg 10 - 384, by simp, by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega⟩
  rw [← hloN] at hr2 hr10 hr10'
  rw [hlo, UInt64.add_sub_cancel] at hseed
  obtain ⟨a0, hs0, hs0', hl0⟩ := hacc 0 (by decide)
  obtain ⟨a1, hs1, hs1', hl1⟩ := hacc 1 (by decide)
  obtain ⟨a2, hs2, hs2', hl2⟩ := hacc 2 (by decide)
  obtain ⟨a3, hs3, hs3', hl3⟩ := hacc 3 (by decide)
  simp only [UInt64.reduceMul, UInt64.add_zero] at a0 a1 a2 a3 hs0 hs0' hs1 hs1' hs2 hs2' hs3 hs3' hl0 hl1 hl2 hl3
  have hin := inputStart.toNat_lt
  have rr : ∀ d : UInt64, d.toNat ≤ 24 → (env.writeU64 (lo + 32) (reg 1)).readU64 (reg 2 + d) = env.readU64 (reg 2 + d) :=
    fun d hd => Kit.readU64_writeU64_disjoint env (lo + 32) (reg 2 + d) (reg 1) (by addr_omega) (by addr_omega) (by addr_omega)
  have w0 := rr 0 (by decide); rw [UInt64.add_zero, a0] at w0
  have w1 := rr 8 (by decide); rw [a1] at w1
  have w2 := rr 16 (by decide); rw [a2] at w2
  have w3 := rr 24 (by decide); rw [a3] at w3
  clear rr a0 a1 a2 a3 hacc
  generalize s.readU64 accs = src at *
  generalize s.readU64 (accs + 8) = mint at *
  generalize s.readU64 (accs + 16) = dst at *
  generalize s.readU64 (accs + 24) = auth at *
  have hb : lo.toNat + 4096 < 2 ^ 64 := by omega
  have rd0 : ∀ (t : SvmState) (v d : UInt64), 8 ≤ d.toNat → d.toNat < 4000 →
      (t.writeU64 lo v).readU64 (lo + d) = t.readU64 (lo + d) := fun t v d h1 h2 =>
    Kit.readU64_writeU64_disjoint _ _ _ _ (by addr_omega) (by addr_omega) (by addr_omega)
  iterate 41 (rw [halts_iff] at h; simp [step, set_apply, Src.get, alu64, load, store, hlo, UInt64.add_assoc,
    w0, w1, w2, w3, set_set_same] at h)
  gen_env_as h e he
  rw [halts_iff] at h; simp [step, set_apply, Src.get, alu64, load, store, set_set_same, hlo, UInt64.add_assoc] at h
  have r8 : e.readU64 (lo + 8) = lo + 144 := by
    rw [← he]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.rd_w8_off, rd0,
      Kit.readU64_writeU64_same]
  rw [halts_iff] at h; simp [step, set_apply, Src.get, alu64, load, store, set_set_same, hlo, UInt64.add_assoc, r8] at h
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
  iterate 3 (rw [halts_iff] at h; simp [step, set_apply, Src.get, alu64, load, store, set_set_same, hlo,
    UInt64.add_assoc, x36, x37, x38, x39, x310] at h)
  obtain ⟨-, E4, R4, ⟨-, hE4⟩, -, x46, x47, x48, x49, x410, h⟩ :=
    call_step (by simp) writeAccountInfo_does (by simp; omega) trivial h
  simp only [set_apply] at hE4 x46 x47 x48 x49 x410
  simp [x36, x37, x38, x39, x310] at hE4 x46 x47 x48 x49 x410
  subst hE4
  gen_env_as h e1 he1
  have q : ∀ d : UInt64, d.toNat + 8 ≤ 144 → e1.readU64 (lo + d) = e.readU64 (lo + d) := fun d hd => by
    rw [← he1, rd_wInfo_below hb (by decide) (by simp; omega), rd_wInfo_below hb (by decide) (by simp; omega),
      rd_wInfo_below hb (by decide) (by simp; omega), rd_wInfo_below hb (by decide) (by simp; omega)]
  have rdlo : ∀ (t : SvmState) (v c : UInt64), 8 ≤ c.toNat → c.toNat < 4000 →
      (t.writeU64 (lo + c) v).readU64 lo = t.readU64 lo := fun t v c h1 h2 =>
    Kit.readU64_writeU64_disjoint _ _ _ _ (by addr_omega) (by addr_omega) (by addr_omega)
  have rdlo8 : ∀ (t : SvmState) (v : UInt8) (c : UInt64), 8 ≤ c.toNat → c.toNat < 4000 →
      (t.writeU8 (lo + c) v).readU64 lo = t.readU64 lo := fun t v c h1 h2 =>
    Kit.readU64_writeU8_outside _ _ _ _ (by addr_omega) (by addr_omega)
  have e32 : e1.readU64 (lo + 32) = reg 1 := by
    rw [q 32 (by decide), ← he]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.rd_w8_off, rd0,
      Kit.readU64_writeU64_same]
  have e24 : e1.readU64 (lo + 24) = lo + 40 := by
    rw [q 24 (by decide), ← he]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.rd_w8_off, rd0,
      Kit.readU64_writeU64_same]
  have e16 : e1.readU64 (lo + 16) = lo + 80 := by
    rw [q 16 (by decide), ← he]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.rd_w8_off, rd0,
      Kit.readU64_writeU64_same]
  have e8 : e1.readU64 (lo + 8) = lo + 144 := by
    rw [q 8 (by decide), ← he]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, Kit.rd_w8_off, rd0,
      Kit.readU64_writeU64_same]
  have e0 : e1.readU64 lo = lo + 368 := by
    have := q 0 (by decide); rw [UInt64.add_zero] at this
    rw [this, ← he]; simp (disch := first | decide | assumption) only [rdlo, rdlo8, Kit.readU64_writeU64_same]
  iterate 9 (rw [halts_iff] at h; simp (disch := first | decide | assumption) [step, set_apply, Src.get, alu64, load,
    store, set_set_same, hlo, UInt64.add_assoc, x46, x47, x48, x49, x410, e32, e24, e16, e8, e0, Kit.rd_w64_off,
    rdlo] at h)
  -- the build's frame is `tcBuf` over the five spilled words
  have hmem : ((((e1.writeU64 (lo + 40) (reg 1 + 8)).writeU64 (lo + 48) (lo + 80)).writeU64 (lo + 56) 4).writeU64
      (lo + 64) (lo + 368)).writeU64 (lo + 72) 10 =
      tcBuf ((((((env.writeU64 (lo + 32) (reg 1)).writeU64 (lo + 24) (lo + 40)).writeU64 (lo + 16) (lo + 80)).writeU64
        (lo + 8) (lo + 144)).writeU64 lo (lo + 368))) (lo + 40) (reg 1) src mint dst auth (reg 3) (reg 4).toUInt8 := by
    rw [← he1, ← he]; unfold tcBuf; simp only [UInt64.add_assoc, UInt64.reduceAdd]
  rw [hmem] at h
  have r24 : (tcBuf ((((((env.writeU64 (lo + 32) (reg 1)).writeU64 (lo + 24) (lo + 40)).writeU64 (lo + 16) (lo + 80)).writeU64
        (lo + 8) (lo + 144)).writeU64 lo (lo + 368))) (lo + 40) (reg 1) src mint dst auth (reg 3) (reg 4).toUInt8).readU64
        (lo + 24) = lo + 40 := by
    rw [← hmem]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, e24]
  have r8' : (tcBuf ((((((env.writeU64 (lo + 32) (reg 1)).writeU64 (lo + 24) (lo + 40)).writeU64 (lo + 16) (lo + 80)).writeU64
        (lo + 8) (lo + 144)).writeU64 lo (lo + 368))) (lo + 40) (reg 1) src mint dst auth (reg 3) (reg 4).toUInt8).readU64
        (lo + 8) = lo + 144 := by
    rw [← hmem]; simp (disch := first | decide | assumption) only [Kit.rd_w64_off, e8]
  generalize hE : (((((env.writeU64 (lo + 32) (reg 1)).writeU64 (lo + 24) (lo + 40)).writeU64 (lo + 16) (lo + 80)).writeU64
        (lo + 8) (lo + 144)).writeU64 lo (lo + 368)) = E at h r24 r8'
  have hEc : E.cpiHandler = s.cpiHandler := by rw [← hE]; simp [hcpi]
  have hEfr : ∀ a : UInt64, a.toNat < lo.toNat ∨ lo.toNat + 40 ≤ a.toNat → E.mem a = env.mem a := by
    intro a ha; rw [← hE]
    rw [Kit.mem_writeU64_outside _ _ _ _ (by addr_omega) (by addr_omega),
      Kit.mem_writeU64_outside _ _ _ _ (by addr_omega) (by addr_omega),
      Kit.mem_writeU64_outside _ _ _ _ (by addr_omega) (by addr_omega),
      Kit.mem_writeU64_outside _ _ _ _ (by addr_omega) (by addr_omega),
      Kit.mem_writeU64_outside _ _ _ _ (by addr_omega) (by addr_omega)]
  have hb2N : (s.stackSp - 344).toNat + 344 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hb1N : (lo + 40).toNat = lo.toNat + 40 := by rw [UInt64.toNat_add]; simp; omega
  have h384 : (lo + 384).toNat = lo.toNat + 384 := by rw [← hlo]; exact hloN.symm
  have frame1 : ∀ a : UInt64, a.toNat < lo.toNat ∨ (lo + 384).toNat ≤ a.toNat →
      (tcBuf E (lo + 40) (reg 1) src mint dst auth (reg 3) (reg 4).toUInt8).mem a = env.mem a := by
    intro a ha; rw [h384] at ha
    rw [tcBuf_frame _ _ _ _ _ _ _ _ (by omega) a (by omega), hEfr a (by omega)]
  have frame2 : ∀ a : UInt64, a.toNat < (s.stackSp - 344).toNat ∨ s.stackSp.toNat ≤ a.toNat →
      (tcBuf { s with stackSp := s.stackSp - 344 } (s.stackSp - 344) (reg 1) src mint dst auth (reg 3)
        (reg 4).toUInt8).mem a = s.mem a := by
    intro a ha
    exact tcBuf_frame _ _ _ _ _ _ _ _ (by omega) a (by omega)
  have hagE : ∀ a : UInt64, inputStart.toNat ≤ a.toNat → E.mem a = ({ s with stackSp := s.stackSp - 344 }).mem a :=
    fun a ha => (hEfr a (by omega)).trans (hag a ha)
  have key : ∀ sl1 : UInt64, (reg 5 = 0 → sl1 = 0) → (reg 5 ≠ 0 → sl1 = 1) →
      seedView (tcBuf E (lo + 40) (reg 1) src mint dst auth (reg 3) (reg 4).toUInt8).mem (reg 5) sl1 =
      seedView (tcBuf { s with stackSp := s.stackSp - 344 } (s.stackSp - 344) (reg 1) src mint dst auth (reg 3)
        (reg 4).toUInt8).mem sig (if (sig == 0) = true then 0 else 1) := by
    intro sl1 h0 h1
    by_cases hz : reg 5 = 0
    · rw [h0 hz, hsig.mp hz]; simp [seedView]
    · have hs' : sig ≠ 0 := fun e => hz (hsig.mpr e)
      obtain ⟨hv, so1, so2⟩ := hseed hz
      rw [h1 hz, so1 _ frame1, hv, ← so2 _ frame2]; simp [hs']
  have tail : ∀ (sl1 : UInt64) (rg : Nat → UInt64), (reg 5 = 0 → sl1 = 0) → (reg 5 ≠ 0 → sl1 = 1) →
      rg 1 = lo + 40 → rg 2 = lo + 144 → rg 3 = 4 → rg 4 = reg 5 → rg 5 = sl1 →
      Halts is ⟨rg, 597, f :: fs, tcBuf E (lo + 40) (reg 1) src mint dst auth (reg 3) (reg 4).toUInt8⟩ o →
      ∃ env', Returns is f fs (code (andThen
          (sysInvokeSignedC (s.stackSp - 344) (s.stackSp - 344 + 104) 4 sig (if (sig == 0) = true then 0 else 1)
            (tcBuf { s with stackSp := s.stackSp - 344 } (s.stackSp - 344) (reg 1) src mint dst auth (reg 3)
              (reg 4).toUInt8)) fun rc => SolanaM.require (rc == 0) rc)) env' o ∧
        AgreeFrom inputStart env' (after (andThen
          (sysInvokeSignedC (s.stackSp - 344) (s.stackSp - 344 + 104) 4 sig (if (sig == 0) = true then 0 else 1)
            (tcBuf { s with stackSp := s.stackSp - 344 } (s.stackSp - 344) (reg 1) src mint dst auth (reg 3)
              (reg 4).toUInt8)) fun rc => SolanaM.require (rc == 0) rc)) ∧
        { env with mem := env'.mem } = env' ∧ ∀ x : UInt64, x.toNat + 384 < (reg 10).toNat → env'.mem x = env.mem x := by
    intro sl1 rg c0 c1 q1 q2 q3 q4 q5 h
    obtain ⟨rc, t1, t2, i1, i2, hagt, ht1, ht2⟩ := invoke_tcBuf (m1 := E) (m2 := { s with stackSp := s.stackSp - 344 })
      (b1 := lo + 40) (b2 := s.stackSp - 344) (sp1 := reg 5) (sl1 := sl1) (sp2 := sig)
      (sl2 := if (sig == 0) = true then 0 else 1) (by rw [hEc]; exact hH) (by rw [hEc]) (by omega) (by omega)
      (by omega) (by omega) hagE ⟨hr1, hr1'⟩ ⟨hs0, hs0'⟩ ⟨hs1, hs1'⟩ ⟨hs2, hs2'⟩ ⟨hs3, hs3'⟩ (key sl1 c0 c1)
    simp only [UInt64.add_assoc, UInt64.reduceAdd] at i1
    rw [i2]; simp only [andThen_ok]
    rw [halts_iff] at h; simp [step, syscall, q1, q2, q3, q4, q5, i1] at h
    have fr : ∀ x : UInt64, x.toNat + 384 < (reg 10).toNat → t1.mem x = env.mem x := by
      intro x hx
      rw [← hloN] at hx
      have pres := (sysInvokeSignedC_preserves_non_writable _ _ _ _ _ _ _ _ i1).2 x
      rw [pres ?_, frame1 x (by omega)]
      have rE : ∀ a : UInt64, InInput a → E.readU64 (a + 80) = s.readU64 (a + 80) := fun a ha =>
        Kit.readU64_congr fun k hk => by
          have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
          exact hagE _ (by have := ha.1; have := ha.2; rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega)
      have f80 : ∀ a : UInt64, InInput a → (lo + 40).toNat + 344 ≤ (a + 80).toNat ∧ (a + 80).toNat + 8 < 2 ^ 64 :=
        fun a ha => by have := ha.1; have := ha.2; rw [hb1N, UInt64.toNat_add]; simp; omega
      obtain ⟨⟨i0l, i0d, i0p, i0o⟩, ⟨i1l, i1d, i1p, i1o⟩, ⟨i2l, i2d, i2p, i2o⟩, ⟨i3l, i3d, i3p, i3o⟩⟩ :=
        tcBuf_infos E (reg 1) src mint dst auth (reg 3) (reg 4).toUInt8 (by omega)
          (f80 _ ⟨hs0, hs0'⟩).1 (f80 _ ⟨hs0, hs0'⟩).2 (f80 _ ⟨hs1, hs1'⟩).1 (f80 _ ⟨hs1, hs1'⟩).2
          (f80 _ ⟨hs2, hs2'⟩).1 (f80 _ ⟨hs2, hs2'⟩).2 (f80 _ ⟨hs3, hs3'⟩).1 (f80 _ ⟨hs3, hs3'⟩).2
      rw [rE _ ⟨hs0, hs0'⟩] at i0d; rw [rE _ ⟨hs1, hs1'⟩] at i1d; rw [rE _ ⟨hs2, hs2'⟩] at i2d
      rw [rE _ ⟨hs3, hs3'⟩] at i3d
      simp only [UInt64.add_assoc, UInt64.reduceAdd] at i0l i0d i0p i0o i1l i1d i1p i1o i2l i2d i2p i2o i3l i3d i3p i3o
      have u4 : UInt64.toNat 4 = 4 := rfl
      have ip : ∀ c : UInt64, c.toNat ≤ 400 → (lo + c).toNat = lo.toNat + c.toNat := fun c hc => by
        rw [UInt64.toNat_add]; omega
      simp only [decodeCpiInvocation, u4, decodeCpiInfos, cpiAddrWritable, List.any_cons, List.any_nil,
        Bool.or_false, Bool.or_eq_false_iff, memReadU64_eq, UInt64.add_assoc, UInt64.reduceAdd]
      refine ⟨accountWritable_below ⟨hs0, hs0'⟩ i0l i0o i0p (by rw [i0d]; exact hl0) (by omega)
          (by simp only; rw [ip 144 (by decide)]; simp; omega) (by simp only; rw [ip 144 (by decide)]; simp; omega),
        accountWritable_below ⟨hs1, hs1'⟩ i1l i1o i1p (by rw [i1d]; exact hl1) (by omega)
          (by simp only; rw [ip 200 (by decide)]; simp; omega) (by simp only; rw [ip 200 (by decide)]; simp; omega),
        accountWritable_below ⟨hs2, hs2'⟩ i2l i2o i2p (by rw [i2d]; exact hl2) (by omega)
          (by simp only; rw [ip 256 (by decide)]; simp; omega) (by simp only; rw [ip 256 (by decide)]; simp; omega),
        accountWritable_below ⟨hs3, hs3'⟩ i3l i3o i3p (by rw [i3d]; exact hl3) (by omega)
          (by simp only; rw [ip 312 (by decide)]; simp; omega) (by simp only; rw [ip 312 (by decide)]; simp; omega)⟩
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
  by_cases hz : reg 5 = 0
  · iterate 7 (rw [halts_iff] at h; simp [step, set_apply, Src.get, jumpTaken, alu64, load, x47, x410, hz, hlo,
      UInt64.add_assoc, r8', r24] at h)
    exact tail 0 _ (fun _ => rfl) (fun e => absurd hz e) (by simp [set_apply]) (by simp [set_apply])
      (by simp [set_apply]) (by simp [set_apply, hz]) (by simp [set_apply]) h
  · iterate 8 (rw [halts_iff] at h; simp [step, set_apply, Src.get, jumpTaken, alu64, load, x47, x410, hz, hlo,
      UInt64.add_assoc, r8', r24] at h)
    exact tail 1 _ (fun e => absurd e hz) (fun _ => rfl) (by simp [set_apply]) (by simp [set_apply])
      (by simp [set_apply]) (by simp [set_apply]) (by simp [set_apply]) h

end Spec.Amm
