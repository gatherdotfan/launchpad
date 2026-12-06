import LaunchpadProofs.Buyback

namespace LaunchpadProofs

open LeanSVM LeanSVM.CPI Kit Launchpad LeanAmm

set_option linter.unusedSimpArgs false

/-! ## Copying bytes (`memcpy`) -/

theorem cp_only (dst src len : UInt64) : ∀ (n : Nat) (st : SvmState), Only st (sysMemcpy.loop dst src len n st)
  | 0, st => Only.refl st
  | n + 1, st => Only.trans (t := st.writeU8 _ _) ⟨_, st.stackSp, rfl⟩ (cp_only dst src len n _)

theorem cp_mem {dst src len x : UInt64} (hd : dst.toNat + len.toNat < 2 ^ 64)
    (hx : x.toNat < dst.toNat ∨ dst.toNat + len.toNat ≤ x.toNat) :
    ∀ (n : Nat) (st : SvmState), n ≤ len.toNat → (sysMemcpy.loop dst src len n st).mem x = st.mem x
  | 0, st, _ => rfl
  | n + 1, st, hn => by
    show (sysMemcpy.loop dst src len n _).mem x = _
    rw [cp_mem hd hx n _ (by omega)]
    apply mem_writeU8_ne
    intro e
    have e' := congrArg UInt64.toNat e
    have ho : ((len.toNat - (n + 1)).toUInt64).toNat = len.toNat - (n + 1) := by
      exact UInt64.toNat_ofNat_of_lt' (by have := len.toNat_lt; simp only [UInt64.size]; omega)
    rw [UInt64.toNat_add, ho] at e'
    simp only [UInt64.size, Nat.reducePow] at e'
    omega

theorem cp_stackSp (dst src len : UInt64) :
    ∀ (n : Nat) (st : SvmState), (sysMemcpy.loop dst src len n st).stackSp = st.stackSp
  | 0, _ => rfl
  | n + 1, st => (cp_stackSp dst src len n _).trans rfl

theorem cp_handler (dst src len : UInt64) (n : Nat) (st : SvmState) :
    (sysMemcpy.loop dst src len n st).cpiHandler = st.cpiHandler := (cp_only dst src len n st).handler

theorem kc_memcpy (dst src len : UInt64) : KeepsClock (sysMemcpy dst src len) := by
  intro s b s' h
  simp only [sysMemcpy, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h
  obtain ⟨m, sp, e⟩ := cp_only dst src len len.toNat s
  have := cp_stackSp dst src len len.toNat s
  rw [e]; exact ⟨rfl, rfl⟩

/-! ## Frame lemmas on the numbers the addresses stand for -/

theorem mw8 {s : SvmState} {a x : UInt64} {v : UInt8} (h : x.toNat ≠ a.toNat) : (s.writeU8 a v).mem x = s.mem x :=
  mem_writeU8_ne s a x v (fun e => h (congrArg UInt64.toNat e))

theorem mw32 {s : SvmState} {a x : UInt64} {v : UInt32} (h : x.toNat < a.toNat ∨ a.toNat + 4 ≤ x.toNat)
    (ha : a.toNat + 4 < 2 ^ 64) : (s.writeU32 a v).mem x = s.mem x :=
  Kit.mem_writeU32_outside s a x v (UInt64.le_iff_toNat_le.mpr (by simp; omega)) (by
    rcases h with h | h
    · exact Or.inl (UInt64.lt_iff_toNat_lt.mpr h)
    · exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add]; simp; omega)))

theorem mw64 {s : SvmState} {a x : UInt64} {v : UInt64} (h : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat)
    (ha : a.toNat + 8 < 2 ^ 64) : (s.writeU64 a v).mem x = s.mem x :=
  mem_writeU64_outside_nat s a x v ha h

theorem mcp {st : SvmState} {dst src len x : UInt64} (hd : dst.toNat + len.toNat < 2 ^ 64)
    (hx : x.toNat < dst.toNat ∨ dst.toNat + len.toNat ≤ x.toNat) :
    (sysMemcpy.loop dst src len len.toNat st).mem x = st.mem x := cp_mem hd hx _ _ (Nat.le_refl _)

theorem rd32' {s : SvmState} {a x : UInt64} {v : UInt32} (h : a.toNat + 4 ≤ x.toNat ∨ x.toNat + 8 ≤ a.toNat)
    (ha : a.toNat + 4 < 2 ^ 64) (hx : x.toNat + 8 < 2 ^ 64) : (s.writeU32 a v).readU64 x = s.readU64 x :=
  rd_of hx fun y h1 h2 => mw32 (by omega) ha

theorem rdcp {st : SvmState} {dst src len x : UInt64} (hd : dst.toNat + len.toNat < 2 ^ 64)
    (h : x.toNat + 8 ≤ dst.toNat ∨ dst.toNat + len.toNat ≤ x.toNat) (hx : x.toNat + 8 < 2 ^ 64) :
    (sysMemcpy.loop dst src len len.toNat st).readU64 x = st.readU64 x :=
  rd_of hx fun y h1 h2 => mcp hd (by omega)

/-- Side conditions about addresses: on the numbers they stand for. -/
macro "adisch" : tactic => `(tactic| first
  | (simp only [UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow, ne_eq, UInt64.size]; omega) | omega)

/-! ## Token-2022's token-metadata calls -/

/-- A Token-2022 token-metadata instruction (its first 8 bytes of data `disc`, its first account the mint), when it
succeeds: it writes nothing outside the mint's account (its lamports, data length and data, the data grown by at
most 10 KiB) and the call's four account records, and nothing in the mint's first 234 bytes of data (the base mint
and its extensions, which the metadata follows). -/
def MetadataSpec (h : Mem → CpiInvocation → UInt64 × Mem) (tokenProgram : UInt64 × UInt64 × UInt64 × UInt64)
    (disc : UInt64) : Prop :=
  ∀ mem inv mint rest,
    key { mem := mem } inv.progKeyPtr = tokenProgram → 8 ≤ inv.dataLen → rd mem inv.dataPtr = disc →
    inv.infos = mint :: rest → (h mem inv).1 = 0 →
    ∀ x : UInt64, (x.toNat < mint.lamportsPtr.toNat ∨ mint.dataPtr.toNat + mint.dataLen.toNat + 10240 ≤ x.toNat ∨
      (mint.dataPtr.toNat ≤ x.toNat ∧ x.toNat < mint.dataPtr.toNat + 234)) →
      (x.toNat < mint.infoPtr.toNat ∨ mint.infoPtr.toNat + 224 ≤ x.toNat) → (h mem inv).2 x = mem x

/-- Token metadata `Initialize`'s discriminator. -/
abbrev discInit : UInt64 := 0x8d4db858a21ee1d2
/-- Token metadata `UpdateAuthority`'s discriminator. -/
abbrev discFreeze : UInt64 := 0x7b566454e4a6e4d7

/-- Outside the mint's account, or in its first 234 bytes of data. -/
def OffMint (s : SvmState) (mint x : UInt64) : Prop :=
  x.toNat < mint.toNat + 72 ∨ mint.toNat + 88 + (s.readU64 (mint + 80)).toNat + 10240 ≤ x.toNat ∨
    (mint.toNat + 88 ≤ x.toNat ∧ x.toNat < mint.toNat + 88 + 234)

set_option maxHeartbeats 16000000 in
theorem metadataInit_ok {tp mint auth ks : Ptr} {bump : UInt8} {name nl sym sl uri ul : UInt64}
    {s s' : SvmState} {u : Unit} {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hsp : 1000 ≤ s.stackSp.toNat) (htp : AboveStack s.stackSp tp) (hmint : AboveStack s.stackSp mint)
    (hauth : AboveStack s.stackSp auth)
    (hT : MetadataSpec s.cpiHandler K discInit) (hprog : key s (tp + 8) = K)
    (hn : nl.toNat + sl.toNat + ul.toNat ≤ 242)
    (h : metadataInit tp mint auth ks bump name nl sym sl uri ul s = .ok u s') :
    s'.stackSp = s.stackSp - 768 ∧ s'.cpiHandler = s.cpiHandler ∧
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → OffMint s mint x → s'.mem x = s.mem x := by
  unfold metadataInit setAcc authSigner storeU64 storeU8 storeU32 stackAlloc memcpy at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceMul, bind_assoc', UInt64.mul_zero] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  have hbN : (s.stackSp - 440).toNat + 440 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hbR : (s.stackSp - 440).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := htp; omega
  generalize hb : s.stackSp - 440 = b at *
  repeat
    first
    | (obtain ⟨_, _, h1, h⟩ := bind_ok h
       first
       | (simp only [rawStoreU64, rawStoreU8, rawStoreU32, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1)
       | (simp only [sysMemcpy, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1)
       | (simp only [pure_apply, SvmStep.ok.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1))
  have hnl := nl.toNat_lt
  have hsl := sl.toNat_lt
  have hul := ul.toNat_lt
  generalize hA1 : b + (136 + (12 + nl)) = A1 at h
  generalize hA2 : b + (136 + (12 + (nl + 4))) = A2 at h
  generalize hA3 : b + (136 + (12 + (nl + (4 + sl)))) = A3 at h
  generalize hA4 : b + (136 + (12 + (nl + (4 + (sl + 4))))) = A4 at h
  generalize hL : 12 + (nl + (4 + (sl + (4 + ul)))) = L at h
  have a1 : A1.toNat = b.toNat + 148 + nl.toNat := by rw [← hA1]; adisch
  have a2 : A2.toNat = b.toNat + 152 + nl.toNat := by rw [← hA2]; adisch
  have a3 : A3.toNat = b.toNat + 152 + nl.toNat + sl.toNat := by rw [← hA3]; adisch
  have a4 : A4.toNat = b.toNat + 156 + nl.toNat + sl.toNat := by rw [← hA4]; adisch
  have aL : L.toNat = 20 + nl.toNat + sl.toNat + ul.toNat := by rw [← hL]; adisch
  clear hA1 hA2 hA3 hA4 hL
  obtain ⟨t0, ht0, h⟩ : ∃ t0, t0 = _ ∧ cpiExec tp b 4 (b + 136) L (b + 120) t0 = .ok u s' := ⟨_, rfl, h⟩
  have T0sp : t0.stackSp = b := by
    subst ht0; simp only [cp_stackSp, stackSp_writeU64, stackSp_writeU8, stackSp_writeU32]
  have T0h : t0.cpiHandler = s.cpiHandler := by
    subst ht0; simp only [cp_handler, cpiHandler_writeU64, cpiHandler_writeU8, cpiHandler_writeU32]
  have T0m : ∀ x : UInt64, x.toNat < b.toNat ∨ b.toNat + 440 ≤ x.toNat → t0.mem x = s.mem x := by
    intro x hx; subst ht0
    simp (disch := adisch) only [mcp, mw8, mw32, mw64]
  have T0a0 : t0.readU64 (b + 0) = mint := by
    subst ht0; simp (disch := adisch) only [rdcp, rd32', rd_apart8, rd_apart, rd_same]
  have T0a1 : t0.readU64 (b + 16) = auth := by
    subst ht0; simp (disch := adisch) only [rdcp, rd32', rd_apart8, rd_apart, rd_same]
  have T0a2 : t0.readU64 (b + 32) = mint := by
    subst ht0; simp (disch := adisch) only [rdcp, rd32', rd_apart8, rd_apart, rd_same]
  have T0a3 : t0.readU64 (b + 48) = auth := by
    subst ht0; simp (disch := adisch) only [rdcp, rd32', rd_apart8, rd_apart, rd_same]
  have T0d : t0.readU64 (b + 136) = discInit := by
    subst ht0; simp (disch := adisch) only [rdcp, rd32', rd_apart8, rd_apart, rd_same]
  clear ht0
  simp only [UInt64.add_zero] at T0a0
  obtain ⟨p1, p2⟩ := htp; obtain ⟨c1, c2⟩ := hmint; obtain ⟨a1', a2'⟩ := hauth
  obtain ⟨t1, H1, Sp1, F1, D1, M1, I1⟩ := cpiExec_ok (Or.inr (Or.inr (Or.inr rfl))) (by rw [T0sp]; omega)
    (by rw [T0sp]; exact ⟨by omega, p2⟩) (by rw [T0sp]; omega)
    (by
      simp only [accsFrom, UInt64.reduceToNat, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
        forall_eq, UInt64.add_assoc, UInt64.reduceAdd, T0a0, T0a1, T0a2, T0a3, T0sp]
      exact ⟨⟨by omega, c2⟩, ⟨by omega, a2'⟩, ⟨by omega, c2⟩, ⟨by omega, a2'⟩⟩) h
  rw [T0sp] at Sp1 F1 D1 M1 I1
  simp only [infosFrom, accsFrom, UInt64.reduceToNat, UInt64.add_assoc, UInt64.reduceAdd, T0a0, T0a1, T0a2,
    T0a3] at D1
  have TS : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → t1.mem x = s.mem x := fun x hx =>
    (F1 x (Or.inr (by omega))).trans (T0m x (Or.inr (by omega)))
  have hb' : (b - 328).toNat + 328 = b.toNat :=  by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  obtain ⟨Q, hQ, hs'⟩ := invoke_ok I1
  generalize hI : decodeCpiInvocation t1.mem (b - 328) (b - 328 + 104) 4 (b + 120)
    (if (b + 120 == 0) = true then 0 else 1) = inv at D1 hQ hs'
  have e80 : (mint + 80).toNat = mint.toNat + 80 := by lin
  have r80 : t0.readU64 (mint + 80) = s.readU64 (mint + 80) :=
    rd_of (by omega) fun x _ _ => T0m x (Or.inr (by omega))
  have e8 : (tp + 8).toNat = tp.toNat + 8 := by lin
  have e136 : (b + 136).toNat = b.toNat + 136 := by lin
  rw [H1, T0h] at hQ
  have hfr := hT t1.mem inv (infoAt t0 mint (b - 328 + 104)) _
    (by rw [D1]; show key t1 (tp + 8) = K; rw [← hprog]
        exact key_of (p := tp + 8) (by omega) fun x a _ => TS x (by omega))
    (by rw [D1]; show 8 ≤ L; exact UInt64.le_iff_toNat_le.mpr (by simp; omega))
    (by rw [D1]; show t1.readU64 (b + 136) = _
        rw [rd_of (by omega) fun x a _ => F1 x (Or.inr (by omega))]; exact T0d)
    (by rw [D1]) (by rw [hQ])
  rw [hQ] at hfr
  simp only [infoAt] at hfr
  refine ⟨?_, ?_, fun x hx hm => ?_⟩
  · rw [hs']; show t1.stackSp = _; rw [Sp1, ← hb]; apply UInt64.eq_of_toBitVec_eq; simp; bv_omega
  · rw [hs']; show t1.cpiHandler = _; rw [H1, T0h]
  · rw [hs']; show (if _ then Q x else t1.mem x) = _
    rw [hfr x (by unfold OffMint at hm; rw [r80]; lin) (by lin)]
    split <;> exact TS x hx

set_option maxHeartbeats 16000000 in
theorem metadataFreeze_ok {tp mint auth ks : Ptr} {bump : UInt8}
    {s s' : SvmState} {u : Unit} {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hsp : 1000 ≤ s.stackSp.toNat) (htp : AboveStack s.stackSp tp) (hmint : AboveStack s.stackSp mint)
    (hauth : AboveStack s.stackSp auth)
    (hT : MetadataSpec s.cpiHandler K discFreeze) (hprog : key s (tp + 8) = K)
    (h : metadataFreeze tp mint auth ks bump s = .ok u s') :
    s'.stackSp = s.stackSp - 488 ∧ s'.cpiHandler = s.cpiHandler ∧
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → OffMint s mint x → s'.mem x = s.mem x := by
  unfold metadataFreeze setAcc authSigner storeU64 storeU8 storeU32 stackAlloc at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceMul, bind_assoc', UInt64.mul_zero] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  have hbN : (s.stackSp - 160).toNat + 160 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hbR : (s.stackSp - 160).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := htp; omega
  generalize hb : s.stackSp - 160 = b at *
  repeat
    first
    | (obtain ⟨_, _, h1, h⟩ := bind_ok h
       first
       | (simp only [rawStoreU64, rawStoreU8, rawStoreU32, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1)
       | (simp only [pure_apply, SvmStep.ok.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1))
  obtain ⟨t0, ht0, h⟩ : ∃ t0, t0 = _ ∧ cpiExec tp b 2 (b + 104) 40 (b + 88) t0 = .ok u s' := ⟨_, rfl, h⟩
  have T0sp : t0.stackSp = b := by
    subst ht0; simp only [stackSp_writeU64, stackSp_writeU8, stackSp_writeU32]
  have T0h : t0.cpiHandler = s.cpiHandler := by
    subst ht0; simp only [cpiHandler_writeU64, cpiHandler_writeU8, cpiHandler_writeU32]
  have T0m : ∀ x : UInt64, x.toNat < b.toNat ∨ b.toNat + 160 ≤ x.toNat → t0.mem x = s.mem x := by
    intro x hx; subst ht0
    simp (disch := adisch) only [mw8, mw32, mw64]
  have T0a0 : t0.readU64 (b + 0) = mint := by
    subst ht0; simp (disch := adisch) only [rd32', rd_apart8, rd_apart, rd_same]
  have T0a1 : t0.readU64 (b + 16) = auth := by
    subst ht0; simp (disch := adisch) only [rd32', rd_apart8, rd_apart, rd_same]
  have T0d : t0.readU64 (b + 104) = discFreeze := by
    subst ht0; simp (disch := adisch) only [rd32', rd_apart8, rd_apart, rd_same]
  clear ht0
  simp only [UInt64.add_zero] at T0a0
  obtain ⟨p1, p2⟩ := htp; obtain ⟨c1, c2⟩ := hmint; obtain ⟨a1', a2'⟩ := hauth
  obtain ⟨t1, H1, Sp1, F1, D1, M1, I1⟩ := cpiExec_ok (Or.inr (Or.inl rfl)) (by rw [T0sp]; omega)
    (by rw [T0sp]; exact ⟨by omega, p2⟩) (by rw [T0sp]; omega)
    (by
      simp only [accsFrom, UInt64.reduceToNat, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
        forall_eq, UInt64.add_assoc, UInt64.reduceAdd, T0a0, T0a1, T0sp]
      exact ⟨⟨by omega, c2⟩, ⟨by omega, a2'⟩⟩) h
  rw [T0sp] at Sp1 F1 D1 M1 I1
  simp only [infosFrom, accsFrom, UInt64.reduceToNat, UInt64.add_assoc, UInt64.reduceAdd, T0a0, T0a1] at D1
  have TS : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → t1.mem x = s.mem x := fun x hx =>
    (F1 x (Or.inr (by omega))).trans (T0m x (Or.inr (by omega)))
  have hb' : (b - 328).toNat + 328 = b.toNat :=  by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  obtain ⟨Q, hQ, hs'⟩ := invoke_ok I1
  generalize hI : decodeCpiInvocation t1.mem (b - 328) (b - 328 + 104) 2 (b + 88)
    (if (b + 88 == 0) = true then 0 else 1) = inv at D1 hQ hs'
  have e80 : (mint + 80).toNat = mint.toNat + 80 := by lin
  have r80 : t0.readU64 (mint + 80) = s.readU64 (mint + 80) :=
    rd_of (by omega) fun x _ _ => T0m x (Or.inr (by omega))
  have e8 : (tp + 8).toNat = tp.toNat + 8 := by lin
  have e104 : (b + 104).toNat = b.toNat + 104 := by lin
  rw [H1, T0h] at hQ
  have hfr := hT t1.mem inv (infoAt t0 mint (b - 328 + 104)) _
    (by rw [D1]; show key t1 (tp + 8) = K; rw [← hprog]
        exact key_of (p := tp + 8) (by omega) fun x a _ => TS x (by omega))
    (by rw [D1]; show (8 : UInt64) ≤ 40; decide)
    (by rw [D1]; show t1.readU64 (b + 104) = _
        rw [rd_of (by omega) fun x a _ => F1 x (Or.inr (by omega))]; exact T0d)
    (by rw [D1]) (by rw [hQ])
  rw [hQ] at hfr
  simp only [infoAt] at hfr
  refine ⟨?_, ?_, fun x hx hm => ?_⟩
  · rw [hs']; show t1.stackSp = _; rw [Sp1, ← hb]; apply UInt64.eq_of_toBitVec_eq; simp; bv_omega
  · rw [hs']; show t1.cpiHandler = _; rw [H1, T0h]
  · rw [hs']; show (if _ then Q x else t1.mem x) = _
    rw [hfr x (by unfold OffMint at hm; rw [r80]; lin) (by lin)]
    split <;> exact TS x hx

/-! ## Token-2022's `SetAuthority(MintTokens, none)` -/

/-- Token `SetAuthority` of the mint's minting authority to none (data `[6, 0, 0]`, infos `[mint, authority]`),
when it succeeds: the mint is writable, at least 82 bytes, and its minting authority was set (tag 1) to the
authority given; it writes the 36 bytes of that authority (tag and key) to zero, and nothing else. -/
def RevokeSpec (h : Mem → CpiInvocation → UInt64 × Mem) (tokenProgram : UInt64 × UInt64 × UInt64 × UInt64) :
    Prop :=
  ∀ mem inv mint auth rest,
    key { mem := mem } inv.progKeyPtr = tokenProgram → 3 ≤ inv.dataLen → mem inv.dataPtr = 6 →
    mem (inv.dataPtr + 1) = 0 → mem (inv.dataPtr + 2) = 0 → inv.infos = mint :: auth :: rest → (h mem inv).1 = 0 →
    mint.isWritable = true ∧ 82 ≤ mint.dataLen ∧ bytesAt mem mint.dataPtr 4 = ⟨#[1, 0, 0, 0]⟩ ∧
    bytesAt mem (mint.dataPtr + 4) 32 = bytesAt mem auth.keyPtr 32 ∧
    ∀ x : UInt64, (h mem inv).2 x =
      if mint.dataPtr.toNat ≤ x.toNat ∧ x.toNat < mint.dataPtr.toNat + 36 then 0 else mem x

set_option maxHeartbeats 16000000 in
theorem revokeMint_ok {tp mint auth ks : Ptr} {bump : UInt8}
    {s s' : SvmState} {u : Unit} {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hsp : 1000 ≤ s.stackSp.toNat) (htp : AboveStack s.stackSp tp) (hmint : AboveStack s.stackSp mint)
    (hauth : AboveStack s.stackSp auth)
    (hT : RevokeSpec s.cpiHandler K) (hprog : key s (tp + 8) = K) (hmax : s.readU64 (mint + 80) ≤ 10485760)
    (h : revokeMint tp mint auth ks bump s = .ok u s') :
    s'.stackSp = s.stackSp - 448 ∧ s'.cpiHandler = s.cpiHandler ∧
    bytesAt s.mem (mint + 88) 4 = ⟨#[1, 0, 0, 0]⟩ ∧ bytesAt s.mem (mint + 88 + 4) 32 = bytesAt s.mem (auth + 8) 32 ∧
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
      s'.mem x = if mint.toNat + 88 ≤ x.toNat ∧ x.toNat < mint.toNat + 124 then 0 else s.mem x := by
  unfold revokeMint setAcc authSigner storeU64 storeU8 storeU32 stackAlloc at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceMul, bind_assoc', UInt64.mul_zero] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  have hbN : (s.stackSp - 120).toNat + 120 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hbR : (s.stackSp - 120).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := htp; omega
  generalize hb : s.stackSp - 120 = b at *
  repeat
    first
    | (obtain ⟨_, _, h1, h⟩ := bind_ok h
       first
       | (simp only [rawStoreU64, rawStoreU8, rawStoreU32, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1)
       | (simp only [pure_apply, SvmStep.ok.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1))
  obtain ⟨t0, ht0, h⟩ : ∃ t0, t0 = _ ∧ cpiExec tp b 2 (b + 32) 3 (b + 96) t0 = .ok u s' := ⟨_, rfl, h⟩
  have T0sp : t0.stackSp = b := by
    subst ht0; simp only [stackSp_writeU64, stackSp_writeU8, stackSp_writeU32]
  have T0h : t0.cpiHandler = s.cpiHandler := by
    subst ht0; simp only [cpiHandler_writeU64, cpiHandler_writeU8, cpiHandler_writeU32]
  have T0m : ∀ x : UInt64, x.toNat < b.toNat ∨ b.toNat + 120 ≤ x.toNat → t0.mem x = s.mem x := by
    intro x hx; subst ht0
    simp (disch := adisch) only [mw8, mw32, mw64]
  have T0a0 : t0.readU64 (b + 0) = mint := by
    subst ht0; simp (disch := adisch) only [rd32', rd_apart8, rd_apart, rd_same]
  have T0a1 : t0.readU64 (b + 16) = auth := by
    subst ht0; simp (disch := adisch) only [rd32', rd_apart8, rd_apart, rd_same]
  have T0o0 : t0.mem (b + 32) = 6 := by
    subst ht0; simp (disch := adisch) only [mw8, mw32, mw64, mem_writeU8_self]
  have T0o1 : t0.mem (b + 33) = 0 := by
    subst ht0; simp (disch := adisch) only [mw8, mw32, mw64, mem_writeU8_self]
  have T0o2 : t0.mem (b + 34) = 0 := by
    subst ht0; simp (disch := adisch) only [mw8, mw32, mw64, mem_writeU8_self]
  clear ht0
  simp only [UInt64.add_zero] at T0a0
  obtain ⟨p1, p2⟩ := htp; obtain ⟨c1, c2⟩ := hmint; obtain ⟨a1', a2'⟩ := hauth
  obtain ⟨t1, H1, Sp1, F1, D1, M1, I1⟩ := cpiExec_ok (Or.inr (Or.inl rfl)) (by rw [T0sp]; omega)
    (by rw [T0sp]; exact ⟨by omega, p2⟩) (by rw [T0sp]; omega)
    (by
      simp only [accsFrom, UInt64.reduceToNat, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
        forall_eq, UInt64.add_assoc, UInt64.reduceAdd, T0a0, T0a1, T0sp]
      exact ⟨⟨by omega, c2⟩, ⟨by omega, a2'⟩⟩) h
  rw [T0sp] at Sp1 F1 D1 M1 I1
  simp only [infosFrom, accsFrom, UInt64.reduceToNat, UInt64.add_assoc, UInt64.reduceAdd, T0a0, T0a1] at D1
  have TS : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → t1.mem x = s.mem x := fun x hx =>
    (F1 x (Or.inr (by omega))).trans (T0m x (Or.inr (by omega)))
  have hb' : (b - 328).toNat + 328 = b.toNat :=  by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  obtain ⟨Q, hQ, hs'⟩ := invoke_ok I1
  generalize hI : decodeCpiInvocation t1.mem (b - 328) (b - 328 + 104) 2 (b + 96)
    (if (b + 96 == 0) = true then 0 else 1) = inv at D1 hQ hs'
  have e80 : (mint + 80).toNat = mint.toNat + 80 := by lin
  have e88 : (mint + 88).toNat = mint.toNat + 88 := by lin
  have r80 : t0.readU64 (mint + 80) = s.readU64 (mint + 80) :=
    rd_of (by omega) fun x _ _ => T0m x (Or.inr (by omega))
  have e8 : (tp + 8).toNat = tp.toNat + 8 := by lin
  have ea8 : (auth + 8).toNat = auth.toNat + 8 := by lin
  have e32 : (b + 32).toNat = b.toNat + 32 := by lin
  rw [H1, T0h] at hQ
  obtain ⟨hw, hl, d4, d32, hfr⟩ := hT t1.mem inv (infoAt t0 mint (b - 328 + 104)) (infoAt t0 auth (b - 328 + 160)) _
    (by rw [D1]; show key t1 (tp + 8) = K; rw [← hprog]
        exact key_of (p := tp + 8) (by omega) fun x a _ => TS x (by omega))
    (by rw [D1]; show (3 : UInt64) ≤ 3; decide)
    (by rw [D1]; show t1.mem (b + 32) = 6; rw [F1 _ (Or.inr (by omega)), T0o0])
    (by rw [D1]; show t1.mem (b + 32 + 1) = 0
        rw [show b + 32 + 1 = b + 33 by rw [UInt64.add_assoc]; rfl, F1 _ (Or.inr (by lin)), T0o1])
    (by rw [D1]; show t1.mem (b + 32 + 2) = 0
        rw [show b + 32 + 2 = b + 34 by rw [UInt64.add_assoc]; rfl, F1 _ (Or.inr (by lin)), T0o2])
    (by rw [D1]) (by rw [hQ])
  rw [hQ] at hfr
  simp only [infoAt] at hw hl d4 d32 hfr
  rw [r80] at hl
  have bm : bytesAt t1.mem (mint + 88) 4 = bytesAt s.mem (mint + 88) 4 :=
    LaunchpadProofs.bytesAt_congr (by omega) fun x h1 h2 => TS x (by omega)
  have e92 : (mint + 88 + 4).toNat = mint.toNat + 92 := by lin
  have bm' : bytesAt t1.mem (mint + 88 + 4) 32 = bytesAt s.mem (mint + 88 + 4) 32 :=
    bytes_of (by omega) fun x a _ => TS x (by omega)
  have ba : bytesAt t1.mem (auth + 8) 32 = bytesAt s.mem (auth + 8) 32 :=
    bytes_of (by omega) fun x a _ => TS x (by omega)
  rw [bm] at d4
  rw [bm', ba] at d32
  refine ⟨?_, ?_, d4, d32, fun x hx => ?_⟩
  · rw [hs']; show t1.stackSp = _; rw [Sp1, ← hb]; apply UInt64.eq_of_toBitVec_eq; simp; bv_omega
  · rw [hs']; show t1.cpiHandler = _; rw [H1, T0h]
  · rw [hs']; show (if _ then Q x else t1.mem x) = _
    by_cases hin : mint.toNat + 88 ≤ x.toNat ∧ x.toNat < mint.toNat + 124
    · have hwx : cpiAddrWritable Q inv.infos x = true := by
        rw [D1]
        have := writable_field (m' := Q) (info := infoAt t0 mint (b - 328 + 104))
          (infos := [infoAt t0 mint (b - 328 + 104), infoAt t0 auth (b - 328 + 160)])
          (off := x - (mint + 88)) (k := 0) (by simp) hw
          (by simp only [infoAt]; rw [r80]
              have : (x - (mint + 88)).toNat = x.toNat - (mint.toNat + 88) := by
                rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e88]
              have := UInt64.le_iff_toNat_le.mp hl; simp at this; omega)
          (by simp only [infoAt]; rw [r80]; exact hmax) (by decide)
        simp only [infoAt] at this
        rwa [show mint + 88 + (x - (mint + 88)) + 0 = x by
          apply UInt64.eq_of_toBitVec_eq; simp; bv_omega] at this
      have hin' : (mint + 88).toNat ≤ x.toNat ∧ x.toNat < (mint + 88).toNat + 36 := by rw [e88]; omega
      rw [hfr x]; simp only [hwx, hin'.1, hin'.2, hin.1, hin.2, and_self, ↓reduceIte]
    · have hin' : ¬ ((mint + 88).toNat ≤ x.toNat ∧ x.toNat < (mint + 88).toNat + 36) := by rw [e88]; omega
      simp only [hin, ↓reduceIte]
      split
      · rw [hfr x]; simp only [hin', ↓reduceIte]; exact TS x hx
      · exact TS x hx

end LaunchpadProofs
