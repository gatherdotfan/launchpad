import LaunchpadProofs.Buyback

set_option launchpad.aomega true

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
  Kit.mem_writeU64_outside s a x v (UInt64.le_iff_toNat_le.mpr (by simp; omega)) (by
    rcases h with h | h
    · exact Or.inl (UInt64.lt_iff_toNat_lt.mpr h)
    · exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add]; simp; omega)))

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

/-- Token metadata `Initialize`'s discriminator. -/
abbrev discInit : UInt64 := 0x8d4db858a21ee1d2
/-- Token metadata `UpdateAuthority`'s discriminator. -/
abbrev discFreeze : UInt64 := 0x7b566454e4a6e4d7

/-- Token-2022's token-metadata `Initialize` (its first 8 bytes of data `discInit`, its first account the mint), when
it succeeds: the mint was writable (the call grows it); its new length is at most 10 KiB more (the runtime's limit on
growth in a call); and it writes nothing outside the mint's account (its lamports, data length and data, the data
grown by at most 10 KiB) and the call's account records, and nothing in the mint's first 234 bytes of data (the base
mint and its extensions, which the metadata follows). -/
def MetadataInitSpec (h : Mem → CpiInvocation → UInt64 × Mem) (tokenProgram : UInt64 × UInt64 × UInt64 × UInt64) :
    Prop :=
  ∀ mem inv mint rest,
    key { mem := mem } inv.progKeyPtr = tokenProgram → 8 ≤ inv.dataLen → rd mem inv.dataPtr = discInit →
    inv.infos = mint :: rest → (h mem inv).1 = 0 →
    mint.isWritable = true ∧
    (rd (h mem inv).2 (mint.lamportsPtr + 8)).toNat ≤ mint.dataLen.toNat + 10240 ∧
    ∀ x : UInt64, (x.toNat < mint.lamportsPtr.toNat ∨ mint.dataPtr.toNat + mint.dataLen.toNat + 10240 ≤ x.toNat ∨
      (mint.dataPtr.toNat ≤ x.toNat ∧ x.toNat < mint.dataPtr.toNat + 234)) →
      (x.toNat < mint.infoPtr.toNat ∨ mint.infoPtr.toNat + 224 ≤ x.toNat) → (h mem inv).2 x = mem x

/-- Token-2022's token-metadata `UpdateAuthority` (its first 8 bytes of data `discFreeze`, its first account the
mint), when it succeeds: it rewrites the metadata in place, a field of fixed size, so it writes nothing outside the
mint's lamports and data, nothing past its length, nothing in its first 234 bytes, and not its length. -/
def MetadataUpdateSpec (h : Mem → CpiInvocation → UInt64 × Mem) (tokenProgram : UInt64 × UInt64 × UInt64 × UInt64) :
    Prop :=
  ∀ mem inv mint rest,
    key { mem := mem } inv.progKeyPtr = tokenProgram → 8 ≤ inv.dataLen → rd mem inv.dataPtr = discFreeze →
    inv.infos = mint :: rest → (h mem inv).1 = 0 →
    ∀ x : UInt64, (x.toNat < mint.lamportsPtr.toNat ∨
      (mint.lamportsPtr.toNat + 8 ≤ x.toNat ∧ x.toNat < mint.lamportsPtr.toNat + 16) ∨
      mint.dataPtr.toNat + mint.dataLen.toNat ≤ x.toNat ∨
      (mint.dataPtr.toNat ≤ x.toNat ∧ x.toNat < mint.dataPtr.toNat + 234)) →
      (x.toNat < mint.infoPtr.toNat ∨ mint.infoPtr.toNat + 224 ≤ x.toNat) → (h mem inv).2 x = mem x

/-- Outside the mint's account and the 10 KiB past its data, or in its first 234 bytes of data. -/
def OffMint (s : SvmState) (mint x : UInt64) : Prop :=
  x.toNat < mint.toNat + 72 ∨ mint.toNat + 88 + (s.readU64 (mint + 80)).toNat + 10240 ≤ x.toNat ∨
    (mint.toNat + 88 ≤ x.toNat ∧ x.toNat < mint.toNat + 88 + 234)

/-- Outside the mint's lamports and data, or in its first 234 bytes of data. -/
def OffMintData (s : SvmState) (mint x : UInt64) : Prop :=
  x.toNat < mint.toNat + 72 ∨ (mint.toNat + 80 ≤ x.toNat ∧ x.toNat < mint.toNat + 88) ∨
    mint.toNat + 88 + (s.readU64 (mint + 80)).toNat ≤ x.toNat ∨
    (mint.toNat + 88 ≤ x.toNat ∧ x.toNat < mint.toNat + 88 + 234)

/-- The 8 bytes of a writable account's data length are written back. -/
theorem writable_len {m' : Mem} {info : CpiAccountInfo} {infos : List CpiAccountInfo} {k : UInt64}
    (hin : info ∈ infos) (hw : info.isWritable = true) (hk : k < 8) :
    cpiAddrWritable m' infos (info.lamportsPtr + 8 + k) = true := by
  unfold cpiAddrWritable
  rw [List.any_eq_true]
  refine ⟨info, hin, ?_⟩
  unfold cpiAccountWritable
  have e : info.lamportsPtr + 8 + k - (info.lamportsPtr + 8) = k := by
    rw [UInt64.add_comm _ k, UInt64.add_sub_cancel]
  simp only [hw, Bool.not_true, Bool.false_eq_true, ite_false, e, hk, decide_true, Bool.or_true, Bool.true_or]

set_option maxHeartbeats 16000000 in
theorem metadataInit_ok {tp mint auth ks : Ptr} {bump : UInt8} {name nl sym sl uri ul : UInt64}
    {s s' : SvmState} {u : Unit} {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hsp : 1000 ≤ s.stackSp.toNat) (htp : AboveStack s.stackSp tp) (hmint : AboveStack s.stackSp mint)
    (hauth : AboveStack s.stackSp auth)
    (hT : MetadataInitSpec s.cpiHandler K) (hprog : key s (tp + 8) = K)
    (hn : nl.toNat + sl.toNat + ul.toNat ≤ 242)
    (h : metadataInit tp mint auth ks bump name nl sym sl uri ul s = .ok u s') :
    s'.stackSp = s.stackSp - 768 ∧ s'.cpiHandler = s.cpiHandler ∧
    (s'.readU64 (mint + 80)).toNat ≤ (s.readU64 (mint + 80)).toNat + 10240 ∧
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
  obtain ⟨hw, hlen, hfr⟩ := hT t1.mem inv (infoAt t0 mint (b - 328 + 104)) _
    (by rw [D1]; show key t1 (tp + 8) = K; rw [← hprog]
        exact key_of (p := tp + 8) (by omega) fun x a _ => TS x (by omega))
    (by rw [D1]; show 8 ≤ L; exact UInt64.le_iff_toNat_le.mpr (by simp; omega))
    (by rw [D1]; show t1.readU64 (b + 136) = _
        rw [rd_of (by omega) fun x a _ => F1 x (Or.inr (by omega))]; exact T0d)
    (by rw [D1]) (by rw [hQ])
  rw [hQ] at hfr hlen
  simp only [infoAt] at hfr hlen hw
  refine ⟨?_, ?_, ?_, fun x hx hm => ?_⟩
  · rw [hs']; show t1.stackSp = _; rw [Sp1, ← hb]; apply UInt64.eq_of_toBitVec_eq; simp; bv_omega
  · rw [hs']; show t1.cpiHandler = _; rw [H1, T0h]
  · rw [r80] at hlen
    have e72 : (mint + 72 + 8).toNat = mint.toNat + 80 := by lin
    have : s'.readU64 (mint + 80) = rd Q (mint + 72 + 8) := by
      rw [show mint + 72 + 8 = mint + 80 by rw [UInt64.add_assoc]; rfl]
      apply rd_of (by omega)
      intro x h1 h2
      rw [hs']; show (if _ then Q x else t1.mem x) = Q x
      have hk : x - (mint + 72 + 8) < 8 := UInt64.lt_iff_toNat_lt.mpr (by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e72]; simp; omega)
      have := writable_len (m' := Q) (info := infoAt t0 mint (b - 328 + 104)) (infos := inv.infos)
        (k := x - (mint + 72 + 8)) (by rw [D1]; simp) (by simp only [infoAt]; exact hw) hk
      simp only [infoAt] at this
      rw [show mint + 72 + 8 + (x - (mint + 72 + 8)) = x by
        rw [UInt64.add_comm, UInt64.sub_add_cancel]] at this
      simp only [this, ↓reduceIte]
    rw [this]; exact hlen
  · rw [hs']; show (if _ then Q x else t1.mem x) = _
    rw [hfr x (by unfold OffMint at hm; rw [r80]; lin) (by lin)]
    split <;> exact TS x hx

set_option maxHeartbeats 16000000 in
theorem metadataFreeze_ok {tp mint auth ks : Ptr} {bump : UInt8}
    {s s' : SvmState} {u : Unit} {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hsp : 1000 ≤ s.stackSp.toNat) (htp : AboveStack s.stackSp tp) (hmint : AboveStack s.stackSp mint)
    (hauth : AboveStack s.stackSp auth)
    (hT : MetadataUpdateSpec s.cpiHandler K) (hprog : key s (tp + 8) = K)
    (h : metadataFreeze tp mint auth ks bump s = .ok u s') :
    s'.stackSp = s.stackSp - 488 ∧ s'.cpiHandler = s.cpiHandler ∧
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → OffMintData s mint x → s'.mem x = s.mem x := by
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
    rw [hfr x (by unfold OffMintData at hm; rw [r80]; lin) (by lin)]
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

/-! ## 16-bit reads and writes -/

theorem u16_bytes (v : UInt16) : v.toUInt8.toUInt16 ||| ((v >>> 8).toUInt8.toUInt16 <<< 8) = v := by
  apply UInt16.toNat_inj.mp
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, UInt16.toNat_toUInt8,
    UInt16.toNat_shiftRight]
  have hv := v.toNat_lt
  simp only [UInt16.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  have e : (v.toNat / 256 % 256) <<< 8 % 65536 = (v.toNat / 256) <<< 8 := by
    simp only [Nat.shiftLeft_eq, Nat.reducePow]; omega
  rw [e, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
  simp only [Nat.shiftLeft_eq, Nat.reducePow]
  omega

theorem w16_mem (s : SvmState) (a x : UInt64) (v : UInt16) :
    (s.writeU16 a v).mem x = ((s.writeU8 a v.toUInt8).writeU8 (a + 1) (v >>> 8).toUInt8).mem x := rfl

theorem rd16_same (s : SvmState) (a : UInt64) (v : UInt16) : (s.writeU16 a v).readU16 a = v := by
  unfold SvmState.readU16
  rw [w16_mem, w16_mem, mem_writeU8_self, mem_writeU8_ne _ _ _ _ (by
    intro e; have := congrArg UInt64.toNat e; rw [UInt64.toNat_add] at this; simp at this; omega),
    mem_writeU8_self]
  exact u16_bytes v

theorem rd16_of {s t : SvmState} {a : UInt64} (ha : a.toNat + 2 < 2 ^ 64)
    (h : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 2 → t.mem x = s.mem x) : t.readU16 a = s.readU16 a := by
  unfold SvmState.readU16
  rw [h a (by omega) (by omega), h (a + 1) (by rw [UInt64.toNat_add]; simp; omega) (by rw [UInt64.toNat_add]; simp; omega)]

theorem mw16 {s : SvmState} {a x : UInt64} {v : UInt16} (h : x.toNat < a.toNat ∨ a.toNat + 2 ≤ x.toNat)
    (ha : a.toNat + 2 < 2 ^ 64) : (s.writeU16 a v).mem x = s.mem x := by
  rw [w16_mem, mw8 (by rw [UInt64.toNat_add]; simp; omega), mw8 (by omega)]

theorem rd16' {s : SvmState} {a x : UInt64} {v : UInt16} (h : a.toNat + 2 ≤ x.toNat ∨ x.toNat + 8 ≤ a.toNat)
    (ha : a.toNat + 2 < 2 ^ 64) (hx : x.toNat + 8 < 2 ^ 64) : (s.writeU16 a v).readU64 x = s.readU64 x :=
  rd_of hx fun y h1 h2 => mw16 (by omega) ha


theorem rd16_w8 {s : SvmState} {a x : UInt64} {v : UInt8} (h1 : x.toNat ≠ a.toNat) (h2 : x.toNat + 1 ≠ a.toNat)
    (hx : x.toNat + 2 < 2 ^ 64) : (s.writeU8 a v).readU16 x = s.readU16 x :=
  rd16_of hx fun y _ _ => mw8 (by omega)

theorem rd16_w16 {s : SvmState} {a x : UInt64} {v : UInt16} (h : x.toNat + 2 ≤ a.toNat ∨ a.toNat + 2 ≤ x.toNat)
    (ha : a.toNat + 2 < 2 ^ 64) (hx : x.toNat + 2 < 2 ^ 64) : (s.writeU16 a v).readU16 x = s.readU16 x :=
  rd16_of hx fun y _ _ => mw16 (by omega) ha

theorem rd16_w64 {s : SvmState} {a x : UInt64} {v : UInt64} (h : x.toNat + 2 ≤ a.toNat ∨ a.toNat + 8 ≤ x.toNat)
    (ha : a.toNat + 8 < 2 ^ 64) (hx : x.toNat + 2 < 2 ^ 64) : (s.writeU64 a v).readU16 x = s.readU16 x :=
  rd16_of hx fun y _ _ => mw64 (by omega) ha

theorem mem_w16_lo (s : SvmState) (a : UInt64) (v : UInt16) : (s.writeU16 a v).mem a = v.toUInt8 := by
  rw [w16_mem, mem_writeU8_ne _ _ _ _ (by
    intro e; have := congrArg UInt64.toNat e; rw [UInt64.toNat_add] at this; simp at this; omega),
    mem_writeU8_self]

theorem kc_mem {s : SvmState} {dst src x : Ptr} (hd : dst.toNat + 32 < 2 ^ 64) (hs : src.toNat + 32 < 2 ^ 64)
    (hap : src.toNat + 32 ≤ dst.toNat ∨ dst.toNat + 32 ≤ src.toNat) (hx : x.toNat < dst.toNat ∨ dst.toNat + 32 ≤ x.toNat) :
    (keyCopy s dst src).mem x = s.mem x :=
  (keyCopy_ok (UInt64.le_iff_toNat_le.mpr (by simp; omega)) (UInt64.le_iff_toNat_le.mpr (by simp; omega))
    (by rcases hap with h | h
        · exact Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add]; simp; omega))
        · exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add]; simp; omega)))).2 x (by
    rcases hx with h | h
    · exact Or.inl (UInt64.lt_iff_toNat_lt.mpr h)
    · exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add]; simp; omega)))

theorem kc_key {s : SvmState} {dst src : Ptr} (hd : dst.toNat + 32 < 2 ^ 64) (hs : src.toNat + 32 < 2 ^ 64)
    (hap : src.toNat + 32 ≤ dst.toNat ∨ dst.toNat + 32 ≤ src.toNat) : key (keyCopy s dst src) dst = key s src :=
  (keyCopy_ok (UInt64.le_iff_toNat_le.mpr (by simp; omega)) (UInt64.le_iff_toNat_le.mpr (by simp; omega))
    (by rcases hap with h | h
        · exact Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add]; simp; omega))
        · exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add]; simp; omega)))).1

theorem kc_rd {s : SvmState} {dst src x : Ptr} (hd : dst.toNat + 32 < 2 ^ 64) (hs : src.toNat + 32 < 2 ^ 64)
    (hap : src.toNat + 32 ≤ dst.toNat ∨ dst.toNat + 32 ≤ src.toNat) (hx : x.toNat + 8 ≤ dst.toNat ∨ dst.toNat + 32 ≤ x.toNat)
    (hx' : x.toNat + 8 < 2 ^ 64) : (keyCopy s dst src).readU64 x = s.readU64 x :=
  rd_of hx' fun y _ _ => kc_mem hd hs hap (by omega)

theorem kc_rd16 {s : SvmState} {dst src x : Ptr} (hd : dst.toNat + 32 < 2 ^ 64) (hs : src.toNat + 32 < 2 ^ 64)
    (hap : src.toNat + 32 ≤ dst.toNat ∨ dst.toNat + 32 ≤ src.toNat) (hx : x.toNat + 2 ≤ dst.toNat ∨ dst.toNat + 32 ≤ x.toNat)
    (hx' : x.toNat + 2 < 2 ^ 64) : (keyCopy s dst src).readU16 x = s.readU16 x :=
  rd16_of hx' fun y _ _ => kc_mem hd hs hap (by omega)

/-- A key read across a write elsewhere. -/
theorem key_frame {s t : SvmState} {p : Ptr} (hp : p.toNat + 32 < 2 ^ 64)
    (h : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 → t.mem x = s.mem x) : key t p = key s p :=
  key_of hp h

/-! ### Reading through `zeroFill` -/

theorem zf_out {t : SvmState} {d n x : UInt64} (hn : d.toNat + n.toNat < 2 ^ 64)
    (h : x.toNat < d.toNat ∨ d.toNat + n.toNat ≤ x.toNat) : (zeroFill t d n).mem x = t.mem x := by
  rw [zeroFill_mem, if_neg]; rw [UInt64.toNat_sub]; have := x.toNat_lt; have := d.toNat_lt; intro hh; rcases h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)] at hh; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hh; omega

theorem zf_in {t : SvmState} {d n x : UInt64} (hn : d.toNat + n.toNat < 2 ^ 64)
    (h1 : d.toNat ≤ x.toNat) (h2 : x.toNat < d.toNat + n.toNat) : (zeroFill t d n).mem x = 0 := by
  rw [zeroFill_mem, if_pos]; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)]; omega

theorem zf_key {t : SvmState} {d n p : UInt64} (hn : d.toNat + n.toNat < 2 ^ 64) (hp : p.toNat + 32 < 2 ^ 64)
    (h : p.toNat + 32 ≤ d.toNat ∨ d.toNat + n.toNat ≤ p.toNat) : key (zeroFill t d n) p = key t p :=
  key_frame hp fun x h1 h2 => zf_out hn (by omega)

theorem zf_rd64 {t : SvmState} {d n p : UInt64} (hn : d.toNat + n.toNat < 2 ^ 64) (hp : p.toNat + 8 < 2 ^ 64)
    (h : p.toNat + 8 ≤ d.toNat ∨ d.toNat + n.toNat ≤ p.toNat) : (zeroFill t d n).readU64 p = t.readU64 p :=
  rd_of hp fun x h1 h2 => zf_out hn (by omega)

theorem zf_rd16 {t : SvmState} {d n p : UInt64} (hn : d.toNat + n.toNat < 2 ^ 64) (hp : p.toNat + 2 < 2 ^ 64)
    (h : p.toNat + 2 ≤ d.toNat ∨ d.toNat + n.toNat ≤ p.toNat) : (zeroFill t d n).readU16 p = t.readU16 p := by
  unfold SvmState.readU16
  have e : (p + 1).toNat = p.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  rw [zf_out hn (by omega), zf_out hn (by rw [e]; omega)]

theorem zf_rd64_in {t : SvmState} {d n p : UInt64} (hn : d.toNat + n.toNat < 2 ^ 64)
    (h1 : d.toNat ≤ p.toNat) (h2 : p.toNat + 8 ≤ d.toNat + n.toNat) : (zeroFill t d n).readU64 p = 0 := by
  have : (zeroFill t d n).readU64 p = ({ t with mem := fun _ => 0 } : SvmState).readU64 p :=
    rd_of (by omega) fun x a b => zf_in hn (by omega) (by omega)
  rw [this]; simp [SvmState.readU64, SvmState.readU32]

theorem zf_only (t : SvmState) (d n : UInt64) : Only t (zeroFill t d n) := ⟨_, t.stackSp, zeroFill_eq t d n⟩


theorem key_w64 {s : SvmState} {a p : Ptr} {v : UInt64} (h : a.toNat + 8 ≤ p.toNat ∨ p.toNat + 32 ≤ a.toNat)
    (ha : a.toNat + 8 < 2 ^ 64) (hp : p.toNat + 32 < 2 ^ 64) : key (s.writeU64 a v) p = key s p :=
  key_frame hp fun x _ _ => mw64 (by omega) ha

theorem key_w8 {s : SvmState} {a p : Ptr} {v : UInt8} (h : a.toNat < p.toNat ∨ p.toNat + 32 ≤ a.toNat)
    (hp : p.toNat + 32 < 2 ^ 64) : key (s.writeU8 a v) p = key s p :=
  key_frame hp fun x _ _ => mw8 (by omega)

theorem key_w16 {s : SvmState} {a p : Ptr} {v : UInt16} (h : a.toNat + 2 ≤ p.toNat ∨ p.toNat + 32 ≤ a.toNat)
    (ha : a.toNat + 2 < 2 ^ 64) (hp : p.toNat + 32 < 2 ^ 64) : key (s.writeU16 a v) p = key s p :=
  key_frame hp fun x _ _ => mw16 (by omega) ha

theorem key_kc {s : SvmState} {dst src p : Ptr} (hd : dst.toNat + 32 < 2 ^ 64) (hs : src.toNat + 32 < 2 ^ 64)
    (hap : src.toNat + 32 ≤ dst.toNat ∨ dst.toNat + 32 ≤ src.toNat) (h : dst.toNat + 32 ≤ p.toNat ∨ p.toNat + 32 ≤ dst.toNat)
    (hp : p.toNat + 32 < 2 ^ 64) : key (keyCopy s dst src) p = key s p :=
  key_frame hp fun x _ _ => kc_mem hd hs hap (by omega)

/-! ## The pool's record -/

/-- A new launch's record at `d`, the pool's data, in the state `t`, from the state `s`: each field, from Config's
parameters at `c`, the accounts' keys and the slot. -/
structure PoolRecord (s t : SvmState) (d c : Ptr) (bump : UInt8) (mint wsolMint vaultA vaultB lpMint auth creator : Ptr)
    (slot : UInt64) : Prop where
  magic : t.readU64 d = poolMagic
  bump : t.mem (d + 8) = bump
  decA : t.mem (d + 9) = launchDecimals
  decB : t.mem (d + 10) = wsolDecimals
  fee : t.readU16 (d + 12) = 0
  kMintA : key t (d + 16) = key s (mint + 8)
  kMintB : key t (d + 48) = key s (wsolMint + 8)
  kVaultA : key t (d + 80) = key s (vaultA + 8)
  kVaultB : key t (d + 112) = key s (vaultB + 8)
  kLpMint : key t (d + 144) = key s (lpMint + 8)
  kAuth : key t (d + 176) = key s (auth + 8)
  resA : t.readU64 (d + 208) = curveTokens
  resB : t.readU64 (d + 216) = 0
  virtA : t.readU64 (d + 232) = virtTokens
  virtB : t.readU64 (d + 240) = s.readU64 (c + 288) / 3
  version : t.mem (d + 256) = layoutVersion
  phase : t.mem (d + 257) = phaseCurve
  kind : t.mem (d + 258) = kindLaunch
  curveFee : t.readU16 (d + 260) = s.readU16 (c + 272)
  curveCreator : t.readU16 (d + 262) = s.readU16 (c + 274)
  snipeStart : t.readU16 (d + 264) = s.readU16 (c + 276)
  snipeSlots : t.readU16 (d + 266) = s.readU16 (c + 278)
  ammLp : t.readU16 (d + 268) = s.readU16 (c + 282)
  ammProtocol : t.readU16 (d + 270) = s.readU16 (c + 284)
  ammCreator : t.readU16 (d + 272) = s.readU16 (c + 286)
  kCreator : key t (d + 280) = key s (creator + 8)
  launchSlot : t.readU64 (d + 312) = slot
  graduation : t.readU64 (d + 320) = s.readU64 (c + 288)
  shares : t.readU64 (d + 224) = 0
  tail : ∀ x : UInt64, d.toNat + 328 ≤ x.toNat → x.toNat < d.toNat + 512 → t.mem x = 0

/-- `writeLaunchPool`'s result: the record (all 512 bytes zero first, so no shares and no running totals from
byte 328 on), and nothing outside the record changed. -/
structure PoolWritten (s t : SvmState) (d c : Ptr) (bump : UInt8) (mint wsolMint vaultA vaultB lpMint auth creator : Ptr)
    (slot : UInt64) : Prop where
  record : PoolRecord s t d c bump mint wsolMint vaultA vaultB lpMint auth creator slot
  frame : ∀ x : UInt64, (x.toNat < d.toNat ∨ d.toNat + 512 ≤ x.toNat) → t.mem x = s.mem x
  only : Only s t
  sp : t.stackSp = s.stackSp

/-- A `PoolRecord` carries over to states agreeing with these on what it reads: the seven keys and Config's
parameters in the state before, the record in the state after. -/
theorem PoolRecord.transport {s s2 t t2 : SvmState} {d c : Ptr} {bump : UInt8}
    {mint wsolMint vaultA vaultB lpMint auth creator : Ptr} {slot : UInt64}
    (hd : d.toNat + 2 ^ 20 < 2 ^ 64) (hc : c.toNat + 2 ^ 20 < 2 ^ 64)
    (q1 : mint.toNat + 2 ^ 20 < 2 ^ 64) (q2 : wsolMint.toNat + 2 ^ 20 < 2 ^ 64) (q3 : vaultA.toNat + 2 ^ 20 < 2 ^ 64)
    (q4 : vaultB.toNat + 2 ^ 20 < 2 ^ 64) (q5 : lpMint.toNat + 2 ^ 20 < 2 ^ 64) (q6 : auth.toNat + 2 ^ 20 < 2 ^ 64)
    (q7 : creator.toNat + 2 ^ 20 < 2 ^ 64)
    (hK : ∀ a ∈ [mint, wsolMint, vaultA, vaultB, lpMint, auth, creator], ∀ x : UInt64, a.toNat + 8 ≤ x.toNat →
      x.toNat < a.toNat + 40 → s2.mem x = s.mem x)
    (hC : ∀ x : UInt64, c.toNat + 272 ≤ x.toNat → x.toNat < c.toNat + 296 → s2.mem x = s.mem x)
    (hT : ∀ x : UInt64, d.toNat ≤ x.toNat → x.toNat < d.toNat + 512 → t2.mem x = t.mem x)
    (R : PoolRecord s t d c bump mint wsolMint vaultA vaultB lpMint auth creator slot) :
    PoolRecord s2 t2 d c bump mint wsolMint vaultA vaultB lpMint auth creator slot := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hK
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hK
  have hD : ∀ o : UInt64, o.toNat ≤ 1024 → (d + o).toNat = d.toNat + o.toNat := fun o ho => by
    rw [UInt64.toNat_add]; omega
  have hCc : ∀ o : UInt64, o.toNat ≤ 1024 → (c + o).toNat = c.toNat + o.toNat := fun o ho => by
    rw [UInt64.toNat_add]; omega
  have kk : ∀ a : Ptr, a.toNat + 2 ^ 20 < 2 ^ 64 → (∀ x : UInt64, a.toNat + 8 ≤ x.toNat → x.toNat < a.toNat + 40 →
      s2.mem x = s.mem x) → key s2 (a + 8) = key s (a + 8) := fun a ha h =>
    key_frame (by rw [UInt64.toNat_add]; simp; omega) fun x h1 h2 => h x (by rw [UInt64.toNat_add] at h1; simp at h1; omega)
      (by rw [UInt64.toNat_add] at h2; simp at h2; omega)
  have tk : ∀ o : UInt64, o.toNat + 32 ≤ 512 → key t2 (d + o) = key t (d + o) := fun o ho =>
    key_frame (by rw [hD o (by omega)]; omega) fun x h1 h2 => hT x (by rw [hD o (by omega)] at h1; omega)
      (by rw [hD o (by omega)] at h2; omega)
  have t64 : ∀ o : UInt64, o.toNat + 8 ≤ 512 → t2.readU64 (d + o) = t.readU64 (d + o) := fun o ho =>
    rd_of (by rw [hD o (by omega)]; omega) fun x h1 h2 => hT x (by rw [hD o (by omega)] at h1; omega)
      (by rw [hD o (by omega)] at h2; omega)
  have t16 : ∀ o : UInt64, o.toNat + 2 ≤ 512 → t2.readU16 (d + o) = t.readU16 (d + o) := fun o ho =>
    rd16_of (by rw [hD o (by omega)]; omega) fun x h1 h2 => hT x (by rw [hD o (by omega)] at h1; omega)
      (by rw [hD o (by omega)] at h2; omega)
  have t8 : ∀ o : UInt64, o.toNat < 512 → t2.mem (d + o) = t.mem (d + o) := fun o ho =>
    hT _ (by rw [hD o (by omega)]; omega) (by rw [hD o (by omega)]; omega)
  have c16 : ∀ o : UInt64, 272 ≤ o.toNat → o.toNat + 2 ≤ 296 → s2.readU16 (c + o) = s.readU16 (c + o) := fun o h1 h2 =>
    rd16_of (by rw [hCc o (by omega)]; omega) fun x a b => hC x (by rw [hCc o (by omega)] at a; omega)
      (by rw [hCc o (by omega)] at b; omega)
  have c64 : s2.readU64 (c + 288) = s.readU64 (c + 288) :=
    rd_of (by rw [hCc 288 (by decide)]; simp; omega) fun x a b => hC x (by rw [hCc 288 (by decide)] at a; simp at a; omega)
      (by rw [hCc 288 (by decide)] at b; simp at b; omega)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24,
    f25, f26, f27, f28, f29, f30⟩ := R
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [← f1, ← UInt64.add_zero d, t64 0 (by decide)]
  · rw [← f2, t8 8 (by decide)]
  · rw [← f3, t8 9 (by decide)]
  · rw [← f4, t8 10 (by decide)]
  · rw [← f5, t16 12 (by decide)]
  · rw [tk 16 (by decide), f6, kk mint q1 k1]
  · rw [tk 48 (by decide), f7, kk wsolMint q2 k2]
  · rw [tk 80 (by decide), f8, kk vaultA q3 k3]
  · rw [tk 112 (by decide), f9, kk vaultB q4 k4]
  · rw [tk 144 (by decide), f10, kk lpMint q5 k5]
  · rw [tk 176 (by decide), f11, kk auth q6 k6]
  · rw [← f12, t64 208 (by decide)]
  · rw [← f13, t64 216 (by decide)]
  · rw [← f14, t64 232 (by decide)]
  · rw [t64 240 (by decide), f15, c64]
  · rw [← f16, t8 256 (by decide)]
  · rw [← f17, t8 257 (by decide)]
  · rw [← f18, t8 258 (by decide)]
  · rw [t16 260 (by decide), f19, c16 272 (by decide) (by decide)]
  · rw [t16 262 (by decide), f20, c16 274 (by decide) (by decide)]
  · rw [t16 264 (by decide), f21, c16 276 (by decide) (by decide)]
  · rw [t16 266 (by decide), f22, c16 278 (by decide) (by decide)]
  · rw [t16 268 (by decide), f23, c16 282 (by decide) (by decide)]
  · rw [t16 270 (by decide), f24, c16 284 (by decide) (by decide)]
  · rw [t16 272 (by decide), f25, c16 286 (by decide) (by decide)]
  · rw [tk 280 (by decide), f26, kk creator q7 k7]
  · rw [← f27, t64 312 (by decide)]
  · rw [t64 320 (by decide), f28, c64]
  · rw [t64 224 (by decide), f29]
  · intro x h1 h2; rw [hT x (by omega) (by omega)]; exact f30 x h1 h2

set_option hygiene false in
/-- The side conditions of `writeLaunchPool_ok`: on the numbers the addresses stand for. -/
macro "pdisch" : tactic => `(tactic| first
  | ((try simp only [hD, hC, hM, hW, hVA, hVB, hL, hA, hR, UInt64.reduceToNat, Nat.reduceLeDiff, Nat.reducePow]);
     omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- `writeLaunchPool`, for a pool's data above the creator's and the mint's keys and below the other accounts and
Config's data. -/
theorem writeLaunchPool_ok {d c : Ptr} {bump : UInt8} {mint wsolMint vaultA vaultB lpMint auth creator : AccountView}
    {slot : UInt64} {s s' : SvmState} {u : Unit}
    (hlo1 : creator.toNat + 40 ≤ d.toNat) (hlo2 : mint.toNat + 40 ≤ d.toNat)
    (hi1 : d.toNat + 512 ≤ auth.toNat) (hi2 : d.toNat + 512 ≤ vaultA.toNat) (hi3 : d.toNat + 512 ≤ vaultB.toNat)
    (hi4 : d.toNat + 512 ≤ lpMint.toNat) (hi5 : d.toNat + 512 ≤ c.toNat) (hi6 : d.toNat + 512 ≤ wsolMint.toNat)
    (t1 : auth.toNat + 2 ^ 20 < 2 ^ 64) (t2 : vaultA.toNat + 2 ^ 20 < 2 ^ 64) (t3 : vaultB.toNat + 2 ^ 20 < 2 ^ 64)
    (t4 : lpMint.toNat + 2 ^ 20 < 2 ^ 64) (t5 : c.toNat + 2 ^ 20 < 2 ^ 64) (t6 : wsolMint.toNat + 2 ^ 20 < 2 ^ 64)
    (h : writeLaunchPool d c bump mint wsolMint vaultA vaultB lpMint auth creator slot s = .ok u s') :
    PoolWritten s s' d c bump mint wsolMint vaultA vaultB lpMint auth creator slot := by
  unfold writeLaunchPool at h
  rw [memset_bind] at h
  generalize ht0 : zeroFill s d Launchpad.poolSize = t0 at h
  have hn : d.toNat + (512 : UInt64).toNat < 2 ^ 64 := by simp; omega
  have hz : ∀ x : UInt64, d.toNat ≤ x.toNat → x.toNat < d.toNat + 512 → t0.mem x = 0 := fun x h1 h2 => by
    rw [← ht0]; exact zf_in hn h1 (by rw [show Launchpad.poolSize.toNat = 512 by decide]; exact h2)
  have hout : ∀ x : UInt64, x.toNat < d.toNat ∨ d.toNat + 512 ≤ x.toNat → t0.mem x = s.mem x := fun x hx => by
    rw [← ht0]; exact zf_out hn (by rw [show Launchpad.poolSize.toNat = 512 by decide]; exact hx)
  have hsp0 : t0.stackSp = s.stackSp := by rw [← ht0]; simp
  have hon0 : Only s t0 := by rw [← ht0]; exact zf_only s d 512
  clear ht0
  have hD : ∀ o : UInt64, o.toNat ≤ 1024 → (d + o).toNat = d.toNat + o.toNat := fun o ho => by
    rw [UInt64.toNat_add]; omega
  have z64 : t0.readU64 (d + 224) = 0 := by
    have e := hD 224 (by decide)
    have : t0.readU64 (d + 224) = ({ t0 with mem := fun _ => 0 } : SvmState).readU64 (d + 224) :=
      rd_of (by rw [e]; simp; omega) fun x a b => hz x (by rw [e] at a; simp at a; omega)
        (by rw [e] at b; simp at b; omega)
    rw [this]; simp [SvmState.readU64, SvmState.readU32]
  have W : PoolRecord t0 s' d c bump mint wsolMint vaultA vaultB lpMint auth creator slot ∧
      (∀ x : UInt64, (x.toNat < d.toNat ∨ d.toNat + 512 ≤ x.toNat) → s'.mem x = t0.mem x) ∧ Only t0 s' ∧
      s'.stackSp = t0.stackSp := by
    unfold storeU64 storeU8 storeU16 loadU64 loadU16 AccountView.keyPtr at h
    simp only [pubkeyCopy_bind, store64_bind, store8_bind, store16_bind, load64_bind, load16_bind,
      bind_bind', pure_bind', store64_run, SvmStep.ok.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hC : ∀ o : UInt64, o.toNat ≤ 1024 → (c + o).toNat = c.toNat + o.toNat := fun o ho => by
      rw [UInt64.toNat_add]; omega
    have hM : ∀ o : UInt64, o.toNat ≤ 1024 → (mint + o).toNat = mint.toNat + o.toNat := fun o ho => by
      rw [UInt64.toNat_add]; omega
    have hW : ∀ o : UInt64, o.toNat ≤ 1024 → (wsolMint + o).toNat = wsolMint.toNat + o.toNat := fun o ho => by
      rw [UInt64.toNat_add]; omega
    have hVA : ∀ o : UInt64, o.toNat ≤ 1024 → (vaultA + o).toNat = vaultA.toNat + o.toNat := fun o ho => by
      rw [UInt64.toNat_add]; omega
    have hVB : ∀ o : UInt64, o.toNat ≤ 1024 → (vaultB + o).toNat = vaultB.toNat + o.toNat := fun o ho => by
      rw [UInt64.toNat_add]; omega
    have hL : ∀ o : UInt64, o.toNat ≤ 1024 → (lpMint + o).toNat = lpMint.toNat + o.toNat := fun o ho => by
      rw [UInt64.toNat_add]; omega
    have hA : ∀ o : UInt64, o.toNat ≤ 1024 → (auth + o).toNat = auth.toNat + o.toNat := fun o ho => by
      rw [UInt64.toNat_add]; omega
    have hR : ∀ o : UInt64, o.toNat ≤ 1024 → (creator + o).toNat = creator.toNat + o.toNat := fun o ho => by
      rw [UInt64.toNat_add]; omega
    simp only [Launchpad.offMagic, Launchpad.offBump, Launchpad.offDecA, Launchpad.offDecB, Launchpad.offFee,
      Launchpad.offMintA, Launchpad.offMintB, Launchpad.offVaultA, Launchpad.offVaultB, Launchpad.offLpMint,
      Launchpad.offAuth, Launchpad.offResA, Launchpad.offResB, Launchpad.offVirtA, Launchpad.offVirtB,
      Launchpad.offVersion, Launchpad.offPhase, Launchpad.offKind, Launchpad.offCurveFee, Launchpad.offCurveCreator,
      Launchpad.offSnipeStart, Launchpad.offSnipeSlots, Launchpad.offAmmLp, Launchpad.offAmmProtocol,
      Launchpad.offAmmCreator, Launchpad.offCreator, Launchpad.offLaunchSlot, Launchpad.offGraduation, cGraduation,
      cCurveFee, cCurveCreator, cSnipeStart, cSnipeSlots, cAmmLp, cAmmProtocol, cAmmCreator, UInt64.add_zero,
      ABI.accKeyOffset, UInt64.add_assoc, UInt64.reduceAdd] at z64 ⊢
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩, ?_, ⟨_, _, rfl⟩, rfl⟩
    all_goals try intro x hx hx'
    all_goals try intro x hx
    all_goals try simp (disch := pdisch) only [rd_apart, rd_same, rd_apart8, rd16', kc_rd, mw8, mw16, mw64, kc_mem,
      mem_writeU8_self, mem_w16_lo, rd16_w8, rd16_w16, rd16_w64, kc_rd16, rd16_same, key_w64, key_w8, key_w16,
      key_kc, kc_key]
    all_goals first | exact z64 | exact hz x (by omega) hx'
  obtain ⟨R, F, O, SP⟩ := W
  refine ⟨PoolRecord.transport (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) ?_ ?_ (fun _ _ _ => rfl) R, fun x hx => (F x hx).trans (hout x hx), hon0.trans O, SP.trans hsp0⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun x h1 h2 => (hout x (by omega)).symm
  · exact fun x h1 h2 => (hout x (by omega)).symm

/-! ## What keeps the clock, in a launch -/

macro "intro_let" : tactic => `(tactic| simp only [])

theorem kc_store16 (p : UInt64) (v : UInt16) : KeepsClock (rawStoreU16 p v) := by
  intro s b s' h; simp only [rawStoreU16, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem kc_sysAlloc (sys pda : AccountView) (sp : UInt64) (tag : UInt32) (ks : Ptr) (bump : UInt8) :
    KeepsClock (systemAllocateSigned sys pda sp tag ks bump) := by
  rw [systemAllocateSigned_eq]
  unfold sysAllocCopy writeMeta writeInstruction stackAlloc storeU64 storeU8 storeU32
  keeps_clock
  all_goals first | exact kc_writeAccountInfo _ _ | skip

theorem kc_metadataInit (tp mint auth : AccountView) (ks : Ptr) (bump : UInt8) (a b c d e f : UInt64) :
    KeepsClock (metadataInit tp mint auth ks bump a b c d e f) := by
  unfold metadataInit setAcc authSigner storeU64 storeU8 storeU32 stackAlloc memcpy
  keeps_clock
  iterate 4
    all_goals try intro_let
    all_goals keeps_clock
    all_goals first | exact kc_cpiExec _ _ _ _ _ _ | exact kc_memcpy _ _ _ | skip

theorem kc_metadataFreeze (tp mint auth : AccountView) (ks : Ptr) (bump : UInt8) :
    KeepsClock (metadataFreeze tp mint auth ks bump) := by
  unfold metadataFreeze setAcc authSigner storeU64 storeU8 storeU32 stackAlloc
  keeps_clock
  all_goals first | exact kc_cpiExec _ _ _ _ _ _ | skip

theorem kc_revokeMint (tp mint auth : AccountView) (ks : Ptr) (bump : UInt8) :
    KeepsClock (revokeMint tp mint auth ks bump) := by
  unfold revokeMint setAcc authSigner storeU64 storeU8 storeU32 stackAlloc
  keeps_clock
  all_goals first | exact kc_cpiExec _ _ _ _ _ _ | skip

theorem kc_cpiExecMT (tp accs amt sg : UInt64) : KeepsClock (cpiExecMT tp accs amt sg) := by
  unfold cpiExecMT writeMeta writeInstruction stackAlloc storeU64 storeU8 loadU64
  keeps_clock
  all_goals first | exact kc_writeAccountInfo _ _ | skip

theorem kc_mintToSigned (tp mint dst pda amt : UInt64) (tag : UInt32) (ks : UInt64) (bump : UInt8) :
    KeepsClock (tokenMintToSigned tp mint dst pda amt tag ks bump) := by
  rw [tokenMintToSigned_eq]
  unfold stackAlloc storeU64 storeU8 storeU32
  keeps_clock
  all_goals first | exact kc_cpiExecMT _ _ _ _ | skip


/-! ## The launch's mint -/

/-- What `checkLaunchMint` checks of a launch's mint (with the pool's authority `auth`): Token-2022's, 234 bytes
long; its minting authority set, to `auth`; supply 0; 6 decimals; initialized; no freezing authority; a mint
account (type 1) with exactly one extension, the metadata pointer (type 18, 64 bytes), whose authority is none
and whose address is the mint itself. -/
structure LaunchMintOk (s : SvmState) (mint auth : Ptr) : Prop where
  owner : key s (mint + 40) = token2022Key
  len : s.readU64 (mint + 80) = 234
  hasAuth : s.readU32 (mint + 88) = 1
  auth : key s (mint + 88 + 4) = key s (auth + 8)
  supply : s.readU64 (mint + 88 + 36) = 0
  decimals : s.readU8 (mint + 88 + 44) = launchDecimals
  initialized : s.readU8 (mint + 88 + 45) = 1
  noFreeze : s.readU32 (mint + 88 + 46) = 0
  accountType : s.readU8 (mint + 88 + 165) = 1
  extType : s.readU16 (mint + 88 + 166) = 18
  extLen : s.readU16 (mint + 88 + 168) = 64
  ptrAuth : s.readU64 (mint + 88 + 170) = 0 ∧ s.readU64 (mint + 88 + 178) = 0 ∧ s.readU64 (mint + 88 + 186) = 0 ∧
    s.readU64 (mint + 88 + 194) = 0
  ptrAddr : key s (mint + 88 + 202) = key s (mint + 8)

theorem checkLaunchMint_ok {mint auth : Ptr} {s s' : SvmState} {u : Unit}
    (h : checkLaunchMint mint auth s = .ok u s') : s' = s ∧ LaunchMintOk s mint auth := by
  unfold checkLaunchMint keyIs AccountView.ownerPtr AccountView.keyPtr AccountView.dataLen AccountView.dataPtr loadU64
    loadU32 loadU8 loadU16 at h
  run_simp at h
  simp only [load32_bind] at h
  run_simp at h
  simp only [ite_err_ok, SvmStep.ok.injEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨w0, w1⟩, w2⟩, w3⟩, l, ha, au, su, de, i, h⟩ := h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  simp only [rawLoadU32, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  run_simp at h
  simp only [ite_err_ok, SvmStep.ok.injEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨f, t, ⟨e1, e2⟩, ⟨⟨⟨p0, p1⟩, p2⟩, p3⟩, pa, -, rfl⟩ := h
  exact ⟨rfl, by simp only [key, token2022Key, w0, w1, w2, w3], l, ha, au, su, de, i, f, t, e1, e2,
    ⟨p0, p1, p2, p3⟩, pa⟩

theorem AgreeAbove.rd16 {s t : SvmState} (A : AgreeAbove s t) {p : UInt64} (h1 : s.stackSp.toNat ≤ p.toNat)
    (h2 : p.toNat + 8 < 2 ^ 64) : t.readU16 p = s.readU16 p := by
  unfold SvmState.readU16
  rw [A p h1, A (p + 1) (by lin)]

theorem LaunchMintOk.back {s t : SvmState} (A : AgreeAbove s t) {m a : Ptr} (hm : AboveStack s.stackSp m)
    (ha : AboveStack s.stackSp a) (V : LaunchMintOk t m a) : LaunchMintOk s m a := by
  obtain ⟨m1, m2⟩ := hm; obtain ⟨a1, a2⟩ := ha
  obtain ⟨o, l, h, au, su, de, i, f, ty, e1, e2, ⟨p0, p1, p2, p3⟩, pa⟩ := V
  rw [A.key' (p := m + 40) (by lin) (by lin)] at o
  rw [A.rd (p := m + 80) (by lin) (by lin)] at l
  rw [A.rd32 (p := m + 88) (by lin) (by lin)] at h
  rw [A.key' (p := m + 88 + 4) (by lin) (by lin), A.key' (p := a + 8) (by lin) (by lin)] at au
  rw [A.rd (p := m + 88 + 36) (by lin) (by lin)] at su
  rw [A.rd8 (p := m + 88 + 44) (by lin)] at de
  rw [A.rd8 (p := m + 88 + 45) (by lin)] at i
  rw [A.rd32 (p := m + 88 + 46) (by lin) (by lin)] at f
  rw [A.rd8 (p := m + 88 + 165) (by lin)] at ty
  rw [A.rd16 (p := m + 88 + 166) (by lin) (by lin)] at e1
  rw [A.rd16 (p := m + 88 + 168) (by lin) (by lin)] at e2
  rw [A.rd (p := m + 88 + 170) (by lin) (by lin)] at p0
  rw [A.rd (p := m + 88 + 178) (by lin) (by lin)] at p1
  rw [A.rd (p := m + 88 + 186) (by lin) (by lin)] at p2
  rw [A.rd (p := m + 88 + 194) (by lin) (by lin)] at p3
  rw [A.key' (p := m + 88 + 202) (by lin) (by lin), A.key' (p := m + 8) (by lin) (by lin)] at pa
  exact ⟨o, l, h, au, su, de, i, f, ty, e1, e2, ⟨p0, p1, p2, p3⟩, pa⟩


/-! ## The creator's buy -/

/-- Where a launch puts its creator buy's eleven accounts (in the state `s`), in the launch's order: the creator,
the mint (its data, however long the metadata made it, before the pool), the pool, its authority, the two vaults,
then (past the LP mint and Config) the wSOL mint, SPL Token, Token-2022, and the creator's two token accounts; each
other account at least 10,336 bytes after the one before; the four token accounts and the two mints at most 10 MiB
long. -/
structure LaunchTradeLayout (s : SvmState) (t : Trade) : Prop where
  lenMint : (s.readU64 (t.mint + 80)).toNat ≤ 10485760
  above : s.stackSp.toNat ≤ t.user.toNat
  s1 : t.user.toNat + 10336 ≤ t.mint.toNat
  s2 : t.mint.toNat + 88 + (s.readU64 (t.mint + 80)).toNat ≤ t.pool.toNat
  s3 : t.pool.toNat + 10336 ≤ t.auth.toNat
  s4 : t.auth.toNat + 10336 ≤ t.vaultA.toNat
  s5 : t.vaultA.toNat + 10336 ≤ t.vaultB.toNat
  s6 : t.vaultB.toNat + 10336 ≤ t.wsolMint.toNat
  s7 : t.wsolMint.toNat + 10336 ≤ t.tokenProg.toNat
  s8 : t.tokenProg.toNat + 10336 ≤ t.tok22.toNat
  s9 : t.tok22.toNat + 10336 ≤ t.userA.toNat
  s10 : t.userA.toNat + 10336 ≤ t.userB.toNat
  top : t.userB.toNat + 2 ^ 24 < 2 ^ 64
  lenVA : s.readU64 (t.vaultA + 80) ≤ 10485760
  lenVB : s.readU64 (t.vaultB + 80) ≤ 10485760
  lenUA : s.readU64 (t.userA + 80) ≤ 10485760
  lenUB : s.readU64 (t.userB + 80) ≤ 10485760
  lenW : (s.readU64 (t.wsolMint + 80)).toNat ≤ 10485760

set_option maxHeartbeats 40000000 in
/-- A launch's creator buy: `curveBuy_ok`, for the accounts in the launch's order, with SPL Token as specified and
Token-2022 as specified for mints whose bytes have `P`, the launch's mint having it in the state `s0` the launch
leaves (`MintLocal P s0 t.mint`). -/
theorem curveBuyL_ok {t : Trade} {gross minOut extra r : UInt64} {s0 s s' : SvmState}
    {P : ByteArray → Prop}
    (o : StackOnly s0 s) (hsp : 1024 ≤ s.stackSp.toNat) (hsp0 : s0.stackSp.toNat ≤ s.stackSp.toNat + 64)
    (hL : LaunchTradeLayout s0 t)
    (hkT : key s0 (t.tokenProg + 8) = tokenProgramKey) (hk22 : key s0 (t.tok22 + 8) = token2022Key)
    (hT : TransferSpecAll s0.cpiHandler tokenProgramKey)
    (hT22 : TransferSpec P s0.cpiHandler token2022Key) (hP : MintLocal P s0 t.mint)
    (h : curveBuy t gross minOut extra s = .ok r s') :
    ∃ net leg fee cr bb tr, Bought s0 s' t gross minOut extra r net leg fee cr bb tr ∧
      ∃ L, s'.logs = L ++ event 2 1 (net + fee) r fee := by
  obtain ⟨lmint, hab, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, htop, lva, lvb, lua, lub, lw⟩ := hL
  have hu := t.user.toNat_lt
  -- the addresses, as numbers
  have P8 : (t.pool + 8).toNat = t.pool.toNat + 8 := by lin
  have P88 : (t.pool + 88).toNat = t.pool.toNat + 88 := by lin
  have Pw : ∀ c : UInt64, c.toNat ≤ 400 → (t.pool + 88 + c).toNat = t.pool.toNat + 88 + c.toNat := fun c hc => by
    rw [UInt64.toNat_add, P88]; omega
  have W8 := Pw 8 (by decide)
  have W208 := Pw 208 (by decide)
  have W216 := Pw 216 (by decide)
  have W257 := Pw 257 (by decide)
  have W336 := Pw 336 (by decide)
  have W344 := Pw 344 (by decide)
  have W352 := Pw 352 (by decide)
  have W360 := Pw 360 (by decide)
  have W368 := Pw 368 (by decide)
  have W400 := Pw 400 (by decide)
  simp only [UInt64.reduceToNat] at W8 W208 W216 W257 W336 W344 W352 W360 W368 W400
  have Au8 : (t.auth + 8).toNat = t.auth.toNat + 8 := by lin
  have M80 : (t.mint + 80).toNat = t.mint.toNat + 80 := by lin
  have M88 : (t.mint + 88).toNat = t.mint.toNat + 88 := by lin
  have K22 : (t.tok22 + 8).toNat = t.tok22.toNat + 8 := by lin
  have KT : (t.tokenProg + 8).toNat = t.tokenProg.toNat + 8 := by lin
  have VA80 : (t.vaultA + 80).toNat = t.vaultA.toNat + 80 := by lin
  have VB80 : (t.vaultB + 80).toNat = t.vaultB.toNat + 80 := by lin
  have UA80 : (t.userA + 80).toNat = t.userA.toNat + 80 := by lin
  have UB80 : (t.userB + 80).toNat = t.userB.toNat + 80 := by lin
  have VA : (t.vaultA + 152).toNat = t.vaultA.toNat + 152 := by lin
  have VB : (t.vaultB + 152).toNat = t.vaultB.toNat + 152 := by lin
  have UA : (t.userA + 152).toNat = t.userA.toNat + 152 := by lin
  have UB : (t.userB + 152).toNat = t.userB.toNat + 152 := by lin
  have VA7 : (t.vaultA + 72).toNat = t.vaultA.toNat + 72 := by lin
  have VB7 : (t.vaultB + 72).toNat = t.vaultB.toNat + 72 := by lin
  have UA7 : (t.userA + 72).toNat = t.userA.toNat + 72 := by lin
  have UB7 : (t.userB + 72).toNat = t.userB.toNat + 72 := by lin
  have WM80 : (t.wsolMint + 80).toNat = t.wsolMint.toNat + 80 := by lin
  -- reading the pool in `s` is reading it in `s0`
  have rd0 : ∀ c : UInt64, c.toNat ≤ 400 → s.readU64 (t.pool + 88 + c) = s0.readU64 (t.pool + 88 + c) :=
    fun c hc => o.rd (by rw [Pw c hc]; omega) (by rw [Pw c hc]; omega)
  have rd16 : ∀ c : UInt64, c.toNat ≤ 400 → s.readU16 (t.pool + 88 + c) = s0.readU16 (t.pool + 88 + c) :=
    fun c hc => o.rd16 (by rw [Pw c hc]; omega) (by rw [Pw c hc]; omega)
  unfold curveBuy loadU8 loadU64 loadU16 AccountView.dataPtr AccountView.keyPtr at h
  run_simp at h
  simp only [offPhase, phaseCurve, Launchpad.offResA, Launchpad.offResB, Launchpad.offVirtA, Launchpad.offVirtB,
    offCurveFee, offCurveCreator, Launchpad.offBump, ite_err_ok,
    rd0 208 (by decide), rd0 216 (by decide), rd0 232 (by decide), rd0 240 (by decide),
    rd16 260 (by decide), rd16 262 (by decide), o.2.2 (t.pool + 88 + 257) (by omega)] at h
  obtain ⟨ph, hx, hy, h⟩ := h
  -- the curve step and the fee split
  obtain ⟨⟨out, net, leg⟩, s2, h2, h⟩ := bind_ok h
  have B1 : Hold _ := Launchpad.Verify.curveBuyStep_ok _ _ _ _ _ _ _ _ _ _ _ _ (by omega) h2
  obtain ⟨o2, l2'⟩ := curveBuyStep_stack (by omega) h2
  dsimp only at h
  obtain ⟨⟨fee, cr, bb, tr⟩, s3, h3, h⟩ := bind_ok h
  have S1 : Hold _ := Launchpad.Verify.feeSplit_ok _ _ _ _ _ _ _ _ _ (by have := o2.2.1; omega) h3
  obtain ⟨o3, l3'⟩ := feeSplit_stack (by have := o2.2.1; omega) h3
  dsimp only at h
  obtain ⟨paid, s4, h4, k4⟩ := bind_ok h
  obtain ⟨hpaid, hpaidOk, e4⟩ := Kit.checkedAdd64_ok h4
  subst e4
  obtain rfl : paid = net + fee := UInt64.toNat_inj.mp (by rw [UInt64.toNat_add]; omega)
  simp only [load8_bind] at k4
  obtain ⟨_, t1, h6, k6⟩ := bind_ok k4
  obtain ⟨_, t2, h7, k7⟩ := bind_ok k6
  -- before the calls: as `s0` above its stack
  have O4 : StackOnly s0 s4 := (o.trans o2).trans o3
  have q2 := o2.2.1
  have q3 := o3.2.1
  have q0 := o.2.1
  have hh4 : s4.cpiHandler = s0.cpiHandler := O4.1.handler
  have ab4 : ∀ a : Ptr, s0.stackSp.toNat ≤ a.toNat → a.toNat ≤ t.userB.toNat →
      AboveStack s4.stackSp a := fun a h1 h2 => ⟨by omega, by omega⟩
  have hsB : t.userB.toNat + 217 < 2 ^ 64 := by omega
  have hdB : t.vaultB.toNat + 160 < 2 ^ 64 := by omega
  have hsA : t.vaultA.toNat + 217 < 2 ^ 64 := by omega
  have hdA : t.userA.toNat + 160 < 2 ^ 64 := by omega
  have fr4 : ∀ x : UInt64, s0.stackSp.toNat ≤ x.toNat → s4.mem x = s0.mem x := O4.2.2
  have abs0 : ∀ a : Ptr, s0.stackSp.toNat ≤ a.toNat → a.toNat ≤ t.userB.toNat →
      AboveStack s0.stackSp a := fun a h1 h2 => ⟨by omega, by omega⟩
  -- the user's wSOL to the SOL vault
  obtain ⟨X1, C1⟩ := xfer_plain (P := fun _ => True) (by omega) (ab4 _ (by omega) (by omega))
    (ab4 _ (by omega) (by omega)) (ab4 _ (by omega) (by omega)) (ab4 _ (by omega) (by omega))
    (ab4 _ (by omega) (by omega)) (hh4 ▸ hT)
    (by rw [key_of (by omega) (fun x h1 h2 => O4.2.2 x (by omega))]; exact hkT) (fun e => by have := congrArg UInt64.toNat e; omega)
    ⟨by rw [O4.rd (by omega) (by omega)]; exact lub, by rw [O4.rd (by omega) (by omega)]; exact lvb⟩
    (by rw [O4.rd (by omega) (by omega)]; exact lw) trivial h6
  have q4 := X1.1
  have q5 := X1.2.1
  have hh1 : t1.cpiHandler = s0.cpiHandler := X1.2.2.1.trans hh4
  have ab1 : ∀ a : Ptr, s0.stackSp.toNat ≤ a.toNat → a.toNat ≤ t.userB.toNat →
      AboveStack t1.stackSp a := fun a h1 h2 => ⟨by omega, by omega⟩
  -- a byte clear of the first transfer: as in `s0`
  have m1 : ∀ x : UInt64, s0.stackSp.toNat ≤ x.toNat → Clear x 1 t.userB t.vaultB → t1.mem x = s0.mem x :=
    fun x h0 hc => (X1.mem1 (by omega) hc hsB hdB).trans (O4.2.2 x h0)
  have lo1 : ∀ x : UInt64, s0.stackSp.toNat ≤ x.toNat → x.toNat < t.vaultB.toNat + 72 → t1.mem x = s0.mem x :=
    fun x h0 h1 => m1 x h0 (by clr)
  have lenM : t1.readU64 (t.mint + 80) = s0.readU64 (t.mint + 80) :=
    rd_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))
  have hP1 : MintLocal P t1 t.mint := hP.move lenM (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))
  -- the token vault to the user's token account, signed for the authority
  obtain ⟨X2, C2, D⟩ := xfer_signed (P := P) (K := token2022Key) (by omega) (ab1 _ (by omega) (by omega))
    (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega))
    (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega)) (hh1 ▸ hT22)
    (by rw [key_of (by omega) (fun x h1 h2 => m1 x (by omega) (by clr))]; exact hk22) (fun e => by have := congrArg UInt64.toNat e; omega)
    ⟨by rw [rd_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))]; exact lva,
     by rw [rd_of (by omega) (fun x h1 h2 => m1 x (by omega) (by clr))]; exact lua⟩
    (by rw [lenM]; exact lmint) hP1 h7
  have q6 := X2.1
  have q7 := X2.2.1
  have hh2 : t2.cpiHandler = s0.cpiHandler := X2.2.2.1.trans hh1
  have m2 : ∀ x : UInt64, s0.stackSp.toNat ≤ x.toNat → Clear x 1 t.userB t.vaultB → Clear x 1 t.vaultA t.userA →
      t2.mem x = s0.mem x :=
    fun x h0 c1 c2 => (X2.mem1 (by omega) c2 hsA hdA).trans (m1 x h0 c1)
  -- the pool's record, below every balance: as in `s0` before the tail
  have lo2 : ∀ x : UInt64, s0.stackSp.toNat ≤ x.toNat → x.toNat < t.vaultA.toNat → t2.mem x = s0.mem x :=
    fun x h1 h2 => m2 x h1 (by clr) (by clr)
  have pw2 : ∀ c : UInt64, c.toNat ≤ 400 → t2.readU64 (t.pool + 88 + c) = s0.readU64 (t.pool + 88 + c) :=
    fun c hc => rd_of (by rw [Pw c hc]; omega) (fun x h1 h2 => lo2 x (by rw [Pw c hc] at h1; omega)
      (by rw [Pw c hc] at h2; omega))
  -- the tail
  have hl : ∃ L, s'.logs = L ++ event 2 1 (net + fee) out fee := LastLog.of_run k7
  obtain ⟨rfl, hBn, T208, T216, T336, T344, T352, T368, T360, T257, Tsp, Th, Tf⟩ :=
    buyTail_ok (d := t.pool + 88) (by omega) k7
  rw [pw2 336 (by decide)] at T336
  rw [pw2 344 (by decide)] at T344
  rw [pw2 352 (by decide)] at T352
  rw [pw2 368 (by decide)] at T368
  rw [pw2 360 (by decide)] at T360
  -- above the pool's record: the tail changed nothing
  have hi : ∀ x : UInt64, (t.pool + 88 + 400).toNat ≤ x.toNat → s'.mem x = t2.mem x := by
    intro x hx
    exact Tf x (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega))
      (fun he => by rw [he] at hx; omega)
  have bal : ∀ a : UInt64, t.vaultA.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → s'.readU64 a = t2.readU64 a :=
    fun a h1 h2 => rd_of h2 (fun x hx1 hx2 => hi x (by omega))
  -- words through the second call, the first call, the code before
  have f2 : ∀ a : UInt64, s0.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → Clear a 8 t.vaultA t.userA →
      t2.readU64 a = t1.readU64 a := fun a h0 ha hc => X2.rd (by omega) hc ha hsA hdA
  have f1 : ∀ a : UInt64, s0.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → Clear a 8 t.userB t.vaultB →
      t1.readU64 a = s4.readU64 a := fun a h0 ha hc => X1.rd (by omega) hc ha hsB hdB
  have f0 : ∀ a : UInt64, s0.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → s4.readU64 a = s0.readU64 a :=
    fun a h0 h1 => O4.rd h0 h1
  -- what the calls' paths read, in `s4` and in `s0`
  obtain ⟨pAB, -, pNB⟩ := paths_congr fr4 (abs0 t.userB (by omega) (by omega)) (abs0 t.user (by omega) (by omega))
    (net + fee)
  obtain ⟨-, -, pNA⟩ := paths_congr fr4 (abs0 t.vaultA (by omega) (by omega)) (abs0 t.vaultA (by omega) (by omega)) 0
  obtain ⟨N1, M1⟩ := X1.native (src' := t.vaultA) (by simp only [tokNative]; lin) (by simp only [tokNative]; clr)
    (by simp only [tokNative]; lin) hsB hdB
  have bA : bytesAt t1.mem (t.auth + 8) 32 = bytesAt s0.mem (t.auth + 8) 32 :=
    bytes_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))
  have bP : bytesAt t1.mem (t.pool + 8) 32 = bytesAt s0.mem (t.pool + 8) 32 :=
    bytes_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))
  have bump : s4.readU8 (t.pool + 88 + 8) = s0.readU8 (t.pool + 88 + 8) := O4.rd8 (by omega)
  obtain ⟨CM1, CA1⟩ := C1
  obtain ⟨CM2, -⟩ := C2
  obtain ⟨-, -, -, x1s, x1d, x1n, -, x1f⟩ := X1
  obtain ⟨-, -, -, x2s, x2d, x2n, -, x2f⟩ := X2
  refine ⟨net, leg, fee, cr, bb, tr, {
    phase0 := ph, xOk := hx, yOk := hy, step := B1, split := S1, paidOk := hpaidOk, resBOk := hBn,
    userPaid := ?_, vaultGot := ?_, vaultPaid := ?_, userGot := ?_, paidChecked := ?_, gotChecked := ?_,
    lamportsB := ?_, lamportsA := ?_, resA := T208, resB := T216,
    creatorOwed := T336, buybackOwed := T344, treasuryOwed := T352, fees := T368, volume := T360,
    phase := ?_, frame := ?_, signer := ?_, stack := ?_, handler := ?_ }, hl⟩
  · rw [bal (t.userB + 152) (by omega) (by omega), f2 (t.userB + 152) (by omega) (by omega) (by clr),
      ← f0 (t.userB + 152) (by omega) (by omega)]; exact x1s
  · rw [bal (t.vaultB + 152) (by omega) (by omega), f2 (t.vaultB + 152) (by omega) (by omega) (by clr), x1d,
      f0 (t.vaultB + 152) (by omega) (by omega)]
  · rw [bal (t.vaultA + 152) (by omega) (by omega), ← f0 (t.vaultA + 152) (by omega) (by omega),
      ← f1 (t.vaultA + 152) (by omega) (by omega) (by clr)]; exact x2s
  · rw [bal (t.userA + 152) (by omega) (by omega), x2d, f1 (t.userA + 152) (by omega) (by omega) (by clr),
      f0 (t.userA + 152) (by omega) (by omega)]
  · refine ⟨CM1.back (fun x hx => fr4 x ?_) (by omega) (by omega) (by omega), pAB.mp CA1⟩
    unfold LaunchpadProofs.In at hx; simp only [UInt64.toNat_add, UInt64.reduceToNat] at hx; omega
  · refine CM2.back (fun x hx => ?_) (by omega) (by omega) (by omega)
    unfold LaunchpadProofs.In at hx; simp only [UInt64.toNat_add, UInt64.reduceToNat] at hx
    exact m1 x (by omega) (by clr)
  · intro hn
    obtain ⟨a1, a2⟩ := x1n (pNB.mpr hn)
    refine ⟨?_, ?_⟩
    · rw [bal (t.userB + 72) (by omega) (by omega), f2 (t.userB + 72) (by omega) (by omega) (by clr),
        ← f0 (t.userB + 72) (by omega) (by omega)]; exact a1
    · rw [bal (t.vaultB + 72) (by omega) (by omega), f2 (t.vaultB + 72) (by omega) (by omega) (by clr), a2,
        f0 (t.vaultB + 72) (by omega) (by omega)]
  · intro hn
    obtain ⟨a1, a2⟩ := x2n (N1.mpr (pNA.mpr hn))
    refine ⟨?_, ?_⟩
    · rw [bal (t.vaultA + 72) (by omega) (by omega), ← f0 (t.vaultA + 72) (by omega) (by omega),
        ← f1 (t.vaultA + 72) (by omega) (by omega) (by clr)]; exact a1
    · rw [bal (t.userA + 72) (by omega) (by omega), a2, f1 (t.userA + 72) (by omega) (by omega) (by clr),
        f0 (t.userA + 72) (by omega) (by omega)]
  · show s'.mem _ = _
    rw [T257, lo2 _ (by omega) (by omega), ph]
  · intro x hx n1 n2 o5 o6 o7 o8 o9 o10 o11 o12
    rw [Tf x o5 o6 o7 o8 o9 o10 o11 o12]
    have n1' : ¬ MayAt s4.mem t.userB t.vaultB x := by
      rwa [mayAt_congr fr4 (abs0 t.userB (by omega) (by omega)) x]
    have n2' : ¬ MayAt t1.mem t.vaultA t.userA x := by
      rw [M1 t.userA, mayAt_congr fr4 (abs0 t.vaultA (by omega) (by omega)) x]; exact n2
    rw [x2f x (by omega) n2', x1f x (by omega) n1', fr4 x hx]
  · intro cs pid hA hn
    have := D cs pid (hh1 ▸ hA) (by rw [bA]; exact hn)
    rwa [bA, bP, bump] at this
  · rw [Tsp]; constructor <;> omega
  · rw [Th]; exact hh2

end LaunchpadProofs
