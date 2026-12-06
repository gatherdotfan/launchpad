import AmmSpec.Amm.Transfer

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

/-- The 344-byte frame lean-svm's `cpiExecTransferChecked` writes at `b`, in its order: the data, the four metas,
the four account infos, the instruction's header. -/
def tcBuf (m : SvmState) (b tp src mint dst auth amt : UInt64) (dec : UInt8) : SvmState :=
  let m := ((m.writeU8 (b + 328) 12).writeU64 (b + 329) amt).writeU8 (b + 337) dec
  let m := ((m.writeU64 (b + 40) (src + 8)).writeU8 (b + 48) 1).writeU8 (b + 49) 0
  let m := ((m.writeU64 (b + 56) (mint + 8)).writeU8 (b + 64) 0).writeU8 (b + 65) 0
  let m := ((m.writeU64 (b + 72) (dst + 8)).writeU8 (b + 80) 1).writeU8 (b + 81) 0
  let m := ((m.writeU64 (b + 88) (auth + 8)).writeU8 (b + 96) 0).writeU8 (b + 97) 1
  let m := writeInfo (writeInfo (writeInfo (writeInfo m (b + 104) src) (b + 160) mint) (b + 216) dst) (b + 272) auth
  ((((m.writeU64 b (tp + 8)).writeU64 (b + 8) (b + 40)).writeU64 (b + 16) 4).writeU64 (b + 24) (b + 328)).writeU64
    (b + 32) 10

/-- The source's `cpiExecTC`: the frame `tcBuf` below its stack pointer, then the invocation. -/
theorem cpiExecTC_eq (tp accs amt : UInt64) (dec : UInt8) (sig : UInt64) (s : SvmState) :
    Kit.cpiExecTC tp accs amt dec sig s =
      andThen (sysInvokeSignedC (s.stackSp - 344) (s.stackSp - 344 + 104) 4 sig (if sig == 0 then 0 else 1)
        (tcBuf { s with stackSp := s.stackSp - 344 } (s.stackSp - 344) tp (s.readU64 accs) (s.readU64 (accs + 8))
          (s.readU64 (accs + 16)) (s.readU64 (accs + 24)) amt dec))
        (fun rc => SolanaM.require (rc == 0) rc) := by
  unfold Kit.cpiExecTC CPI.writeMeta CPI.writeInstruction storeU64 storeU8 loadU64 stackAlloc
  simp (config := { implicitDefEqProofs := false }) only [↓bind_apply, rawLoadU64, rawStoreU64, rawStoreU8,
    rawStackAlloc, andThen_ok, writeAccountInfo_src, UInt64.add_assoc, UInt64.reduceAdd, UInt64.add_zero,
    UInt64.reduceAnd]
  rfl

/-! ## Two frames with the same contents

`Sh P b1 b2 s1 s2`: the frames at `b1` and `b2` hold the same bytes at the offsets `P` marks (all below 344), and the
memories agree from `inputStart` up. Writing the same value at the same offset of each keeps it, and marks the
offsets written. -/

def Sh (P : Nat → Bool) (b1 b2 : UInt64) (s1 s2 : SvmState) : Prop :=
  (∀ k, P k = true → k < 344 ∧ s1.mem (b1 + k.toUInt64) = s2.mem (b2 + k.toUInt64)) ∧
  (∀ a : UInt64, inputStart.toNat ≤ a.toNat → s1.mem a = s2.mem a)

namespace Sh
variable {P : Nat → Bool} {b1 b2 : UInt64} {s1 s2 : SvmState}

theorem init (h : ∀ a : UInt64, inputStart.toNat ≤ a.toNat → s1.mem a = s2.mem a) :
    Sh (fun _ => false) b1 b2 s1 s2 := ⟨fun _ hk => (by cases hk), h⟩

theorem congrP {Q : Nat → Bool} (h : Sh P b1 b2 s1 s2) (hq : ∀ k, Q k = true → P k = true) : Sh Q b1 b2 s1 s2 :=
  ⟨fun k hk => h.1 k (hq k hk), h.2⟩

theorem setStackSp (h : Sh P b1 b2 s1 s2) (v : UInt64) : Sh P b1 b2 s1 { s2 with stackSp := v } := h

theorem w8 (h : Sh P b1 b2 s1 s2) (hb1 : b1.toNat + 344 ≤ inputStart.toNat) (hb2 : b2.toNat + 344 ≤ inputStart.toNat)
    {a1 a2 c : UInt64} (e1 : a1 = b1 + c) (e2 : a2 = b2 + c) (hc : c.toNat < 344) (v : UInt8) :
    Sh (fun k => P k || k == c.toNat) b1 b2 (s1.writeU8 a1 v) (s2.writeU8 a2 v) := by
  subst e1 e2
  have hin := inputStart.toNat_lt
  constructor
  · intro k hk
    simp only [Bool.or_eq_true, beq_iff_eq] at hk
    by_cases hkc : k = c.toNat
    · subst hkc; refine ⟨hc, ?_⟩; simp [SvmState.writeU8]
    · have hp := hk.resolve_right hkc
      obtain ⟨hk3, he⟩ := h.1 k hp
      have ne : k.toUInt64 ≠ c := by
        intro e; apply hkc; rw [← e]; simp; omega
      refine ⟨hk3, ?_⟩
      simp only [SvmState.writeU8]
      have n1 : (b1 + k.toUInt64 == b1 + c) = false := by simpa using ne
      have n2 : (b2 + k.toUInt64 == b2 + c) = false := by simpa using ne
      simp only [n1, n2]; exact he
  · intro a ha
    simp only [SvmState.writeU8]
    have n1 : (a == b1 + c) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro e; subst e; rw [UInt64.toNat_add] at ha; omega
    have n2 : (a == b2 + c) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro e; subst e; rw [UInt64.toNat_add] at ha; omega
    simp only [n1, n2]; exact h.2 a ha

/-- Different values written at the same offset: those offsets are no longer marked. -/
theorem w8x (h : Sh P b1 b2 s1 s2) (hb1 : b1.toNat + 344 ≤ inputStart.toNat) (hb2 : b2.toNat + 344 ≤ inputStart.toNat)
    {a1 a2 c : UInt64} (e1 : a1 = b1 + c) (e2 : a2 = b2 + c) (hc : c.toNat < 344) (v1 v2 : UInt8) :
    Sh (fun k => P k && k != c.toNat) b1 b2 (s1.writeU8 a1 v1) (s2.writeU8 a2 v2) := by
  subst e1 e2
  have hin := inputStart.toNat_lt
  constructor
  · intro k hk
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hk
    obtain ⟨hp, hkc⟩ := hk
    obtain ⟨hk3, he⟩ := h.1 k hp
    have ne : k.toUInt64 ≠ c := by
      intro e; apply hkc; rw [← e]; simp; omega
    refine ⟨hk3, ?_⟩
    simp only [SvmState.writeU8]
    have n1 : (b1 + k.toUInt64 == b1 + c) = false := by simpa using ne
    have n2 : (b2 + k.toUInt64 == b2 + c) = false := by simpa using ne
    simp only [n1, n2]; exact he
  · intro a ha
    simp only [SvmState.writeU8]
    have n1 : (a == b1 + c) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro e; subst e; rw [UInt64.toNat_add] at ha; omega
    have n2 : (a == b2 + c) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro e; subst e; rw [UInt64.toNat_add] at ha; omega
    simp only [n1, n2]; exact h.2 a ha

theorem w64 (h : Sh P b1 b2 s1 s2) (hb1 : b1.toNat + 344 ≤ inputStart.toNat) (hb2 : b2.toNat + 344 ≤ inputStart.toNat)
    {a1 a2 c : UInt64} (e1 : a1 = b1 + c) (e2 : a2 = b2 + c) (hc : c.toNat + 8 ≤ 344) (v : UInt64) :
    Sh (fun k => P k || (c.toNat ≤ k && k < c.toNat + 8)) b1 b2 (s1.writeU64 a1 v) (s2.writeU64 a2 v) := by
  have t : ∀ i : UInt64, i.toNat < 8 → (c + i).toNat = c.toNat + i.toNat := fun i hi => by
    rw [UInt64.toNat_add]; omega
  have ad : ∀ (x : UInt64) (i j : UInt64), x + i + j = x + (i + j) := fun _ _ _ => UInt64.add_assoc _ _ _
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16
  refine (((((((((h.w8 hb1 hb2 e1 e2 (by omega) _).w8 hb1 hb2 (c := c + 1) (by rw [e1]; simp only [UInt64.add_assoc, UInt64.reduceAdd]) (by rw [e2]; simp only [UInt64.add_assoc, UInt64.reduceAdd])
    (by rw [t 1 (by decide)]; simp; omega) _).w8 hb1 hb2 (c := c + 2) (by rw [e1]; simp only [UInt64.add_assoc, UInt64.reduceAdd]) (by rw [e2]; simp only [UInt64.add_assoc, UInt64.reduceAdd])
    (by rw [t 2 (by decide)]; simp; omega) _).w8 hb1 hb2 (c := c + 3) (by rw [e1]; simp only [UInt64.add_assoc, UInt64.reduceAdd]) (by rw [e2]; simp only [UInt64.add_assoc, UInt64.reduceAdd])
    (by rw [t 3 (by decide)]; simp; omega) _).w8 hb1 hb2 (c := c + 4) (by rw [e1]; simp only [UInt64.add_assoc, UInt64.reduceAdd]) (by rw [e2]; simp only [UInt64.add_assoc, UInt64.reduceAdd])
    (by rw [t 4 (by decide)]; simp; omega) _).w8 hb1 hb2 (c := c + 5) (by rw [e1]; simp only [UInt64.add_assoc, UInt64.reduceAdd]) (by rw [e2]; simp only [UInt64.add_assoc, UInt64.reduceAdd])
    (by rw [t 5 (by decide)]; simp; omega) _).w8 hb1 hb2 (c := c + 6) (by rw [e1]; simp only [UInt64.add_assoc, UInt64.reduceAdd]) (by rw [e2]; simp only [UInt64.add_assoc, UInt64.reduceAdd])
    (by rw [t 6 (by decide)]; simp; omega) _).w8 hb1 hb2 (c := c + 7) (by rw [e1]; simp only [UInt64.add_assoc, UInt64.reduceAdd]) (by rw [e2]; simp only [UInt64.add_assoc, UInt64.reduceAdd])
    (by rw [t 7 (by decide)]; simp; omega) _).congrP ?_)
  intro k hk
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk ⊢
  rw [t 1 (by decide), t 2 (by decide), t 3 (by decide), t 4 (by decide), t 5 (by decide), t 6 (by decide),
    t 7 (by decide)]
  simp only [UInt64.reduceToNat]
  by_cases hp : P k = true <;> simp only [hp] at hk ⊢ <;> simp at hk ⊢ <;> (try obtain ⟨hk1, hk2⟩ := hk) <;> omega

theorem w64x (h : Sh P b1 b2 s1 s2) (hb1 : b1.toNat + 344 ≤ inputStart.toNat) (hb2 : b2.toNat + 344 ≤ inputStart.toNat)
    {a1 a2 c : UInt64} (e1 : a1 = b1 + c) (e2 : a2 = b2 + c) (hc : c.toNat + 8 ≤ 344) (v1 v2 : UInt64) :
    Sh (fun k => P k && !(c.toNat ≤ k && k < c.toNat + 8)) b1 b2 (s1.writeU64 a1 v1) (s2.writeU64 a2 v2) := by
  have t : ∀ i : UInt64, i.toNat < 8 → (c + i).toNat = c.toNat + i.toNat := fun i hi => by
    rw [UInt64.toNat_add]; omega
  have ad : ∀ (x : UInt64) (i j : UInt64), x + i + j = x + (i + j) := fun _ _ _ => UInt64.add_assoc _ _ _
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16
  refine (((((((((h.w8x hb1 hb2 e1 e2 (by omega) _ _).w8x hb1 hb2 (c := c + 1) (by rw [e1]; simp only [UInt64.add_assoc, UInt64.reduceAdd]) (by rw [e2]; simp only [UInt64.add_assoc, UInt64.reduceAdd])
    (by rw [t 1 (by decide)]; simp; omega) _ _).w8x hb1 hb2 (c := c + 2) (by rw [e1]; simp only [UInt64.add_assoc, UInt64.reduceAdd]) (by rw [e2]; simp only [UInt64.add_assoc, UInt64.reduceAdd])
    (by rw [t 2 (by decide)]; simp; omega) _ _).w8x hb1 hb2 (c := c + 3) (by rw [e1]; simp only [UInt64.add_assoc, UInt64.reduceAdd]) (by rw [e2]; simp only [UInt64.add_assoc, UInt64.reduceAdd])
    (by rw [t 3 (by decide)]; simp; omega) _ _).w8x hb1 hb2 (c := c + 4) (by rw [e1]; simp only [UInt64.add_assoc, UInt64.reduceAdd]) (by rw [e2]; simp only [UInt64.add_assoc, UInt64.reduceAdd])
    (by rw [t 4 (by decide)]; simp; omega) _ _).w8x hb1 hb2 (c := c + 5) (by rw [e1]; simp only [UInt64.add_assoc, UInt64.reduceAdd]) (by rw [e2]; simp only [UInt64.add_assoc, UInt64.reduceAdd])
    (by rw [t 5 (by decide)]; simp; omega) _ _).w8x hb1 hb2 (c := c + 6) (by rw [e1]; simp only [UInt64.add_assoc, UInt64.reduceAdd]) (by rw [e2]; simp only [UInt64.add_assoc, UInt64.reduceAdd])
    (by rw [t 6 (by decide)]; simp; omega) _ _).w8x hb1 hb2 (c := c + 7) (by rw [e1]; simp only [UInt64.add_assoc, UInt64.reduceAdd]) (by rw [e2]; simp only [UInt64.add_assoc, UInt64.reduceAdd])
    (by rw [t 7 (by decide)]; simp; omega) _ _).congrP ?_)
  intro k hk
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, bne_iff_ne, ne_eq] at hk ⊢
  rw [t 1 (by decide), t 2 (by decide), t 3 (by decide), t 4 (by decide), t 5 (by decide), t 6 (by decide),
    t 7 (by decide)]
  simp only [UInt64.reduceToNat]
  by_cases hp : P k = true <;> simp only [hp] at hk ⊢ <;> simp at hk ⊢ <;> omega

theorem wInfo (h : Sh P b1 b2 s1 s2) (hb1 : b1.toNat + 344 ≤ inputStart.toNat) (hb2 : b2.toNat + 344 ≤ inputStart.toNat)
    {a1 a2 c : UInt64} (e1 : a1 = b1 + c) (e2 : a2 = b2 + c) (hc : c.toNat + 56 ≤ 344) {acc : UInt64}
    (ha : inputStart.toNat ≤ acc.toNat) (ha' : acc.toNat + 2 ^ 24 < 2 ^ 64) :
    Sh (fun k => P k || (c.toNat ≤ k && k < c.toNat + 51)) b1 b2 (writeInfo s1 a1 acc) (writeInfo s2 a2 acc) := by
  have t : ∀ i : UInt64, i.toNat < 56 → (c + i).toNat = c.toNat + i.toNat := fun i hi => by
    rw [UInt64.toNat_add]; omega
  have m : ∀ i : UInt64, i.toNat < 88 → s1.mem (acc + i) = s2.mem (acc + i) := fun i hi =>
    h.2 _ (by rw [UInt64.toNat_add]; omega)
  have r80 : s1.readU64 (acc + 80) = s2.readU64 (acc + 80) := Kit.readU64_congr fun k hk => by
    have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
    rw [UInt64.add_assoc]; exact m (80 + k) (by rw [UInt64.toNat_add]; simp; omega)
  have r1 : s1.readU8 (acc + 1) = s2.readU8 (acc + 1) := m 1 (by decide)
  have r2 : s1.readU8 (acc + 2) = s2.readU8 (acc + 2) := m 2 (by decide)
  have r3 : s1.readU8 (acc + 3) = s2.readU8 (acc + 3) := m 3 (by decide)
  unfold writeInfo
  rw [r80, r1, r2, r3]
  have q : ∀ (x i j : UInt64) (a : UInt64), a = x + i → a + j = x + (i + j) := fun x i j a e => by
    rw [e, UInt64.add_assoc]
  refine (((((((((h.w64 hb1 hb2 e1 e2 (by omega) _).w64 hb1 hb2 (q _ _ 8 _ e1) (q _ _ 8 _ e2)
    (by rw [t 8 (by decide)]; simp; omega) _).w64 hb1 hb2 (q _ _ 16 _ e1) (q _ _ 16 _ e2)
    (by rw [t 16 (by decide)]; simp; omega) _).w64 hb1 hb2 (q _ _ 24 _ e1) (q _ _ 24 _ e2)
    (by rw [t 24 (by decide)]; simp; omega) _).w64 hb1 hb2 (q _ _ 32 _ e1) (q _ _ 32 _ e2)
    (by rw [t 32 (by decide)]; simp; omega) _).w64 hb1 hb2 (q _ _ 40 _ e1) (q _ _ 40 _ e2)
    (by rw [t 40 (by decide)]; simp; omega) _).w8 hb1 hb2 (q _ _ 48 _ e1) (q _ _ 48 _ e2)
    (by rw [t 48 (by decide)]; simp; omega) _).w8 hb1 hb2 (q _ _ 49 _ e1) (q _ _ 49 _ e2)
    (by rw [t 49 (by decide)]; simp; omega) _).w8 hb1 hb2 (q _ _ 50 _ e1) (q _ _ 50 _ e2)
    (by rw [t 50 (by decide)]; simp; omega) _).congrP ?_
  intro k hk
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk ⊢
  rw [t 8 (by decide), t 16 (by decide), t 24 (by decide), t 32 (by decide), t 40 (by decide), t 48 (by decide),
    t 49 (by decide), t 50 (by decide)]
  simp only [UInt64.reduceToNat]
  by_cases hp : P k = true <;> simp only [hp] at hk ⊢ <;> simp at hk ⊢ <;> (try obtain ⟨hk1, hk2⟩ := hk) <;> omega

end Sh

/-- The offsets of `tcBuf` a decoder reads by value: the metas, the infos, the data (not the header, which holds
the frame's own addresses). -/
def tcRead (k : Nat) : Bool :=
  (40 ≤ k && k < 50) || (56 ≤ k && k < 66) || (72 ≤ k && k < 82) || (88 ≤ k && k < 98) || (104 ≤ k && k < 155) ||
  (160 ≤ k && k < 211) || (216 ≤ k && k < 267) || (272 ≤ k && k < 323) || (328 ≤ k && k < 338)

theorem tcBuf_sh {m1 m2 : SvmState} {b1 b2 tp src mint dst auth amt : UInt64} {dec : UInt8}
    (hb1 : b1.toNat + 344 ≤ inputStart.toNat) (hb2 : b2.toNat + 344 ≤ inputStart.toNat)
    (hag : ∀ a : UInt64, inputStart.toNat ≤ a.toNat → m1.mem a = m2.mem a)
    (hs : InInput src) (hm : InInput mint) (hd : InInput dst) (ha : InInput auth) :
    Sh tcRead b1 b2 (tcBuf m1 b1 tp src mint dst auth amt dec) (tcBuf m2 b2 tp src mint dst auth amt dec) := by
  unfold tcBuf; dsimp only
  have z1 : b1 = b1 + 0 := (UInt64.add_zero _).symm
  have z2 : b2 = b2 + 0 := (UInt64.add_zero _).symm
  refine (((((((((((((((((((((((((Sh.init (b1 := b1) (b2 := b2) hag).w8 hb1 hb2 rfl rfl (c := 328) (by decide) _
    ).w64 hb1 hb2 rfl rfl (c := 329) (by decide) _).w8 hb1 hb2 rfl rfl (c := 337) (by decide) _
    ).w64 hb1 hb2 rfl rfl (c := 40) (by decide) _).w8 hb1 hb2 rfl rfl (c := 48) (by decide) _
    ).w8 hb1 hb2 rfl rfl (c := 49) (by decide) _
    ).w64 hb1 hb2 rfl rfl (c := 56) (by decide) _).w8 hb1 hb2 rfl rfl (c := 64) (by decide) _
    ).w8 hb1 hb2 rfl rfl (c := 65) (by decide) _
    ).w64 hb1 hb2 rfl rfl (c := 72) (by decide) _).w8 hb1 hb2 rfl rfl (c := 80) (by decide) _
    ).w8 hb1 hb2 rfl rfl (c := 81) (by decide) _
    ).w64 hb1 hb2 rfl rfl (c := 88) (by decide) _).w8 hb1 hb2 rfl rfl (c := 96) (by decide) _
    ).w8 hb1 hb2 rfl rfl (c := 97) (by decide) _
    ).wInfo hb1 hb2 rfl rfl (c := 104) (by decide) hs.1 hs.2
    ).wInfo hb1 hb2 rfl rfl (c := 160) (by decide) hm.1 hm.2
    ).wInfo hb1 hb2 rfl rfl (c := 216) (by decide) hd.1 hd.2
    ).wInfo hb1 hb2 rfl rfl (c := 272) (by decide) ha.1 ha.2
    ).w64x hb1 hb2 z1 z2 (by decide) _ _
    ).w64x hb1 hb2 rfl rfl (c := 8) (by decide) _ _
    ).w64x hb1 hb2 rfl rfl (c := 16) (by decide) _ _
    ).w64x hb1 hb2 rfl rfl (c := 24) (by decide) _ _
    ).w64x hb1 hb2 rfl rfl (c := 32) (by decide) _ _).congrP ?_
  intro k hk
  simp only [tcRead, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt64.reduceToNat, Bool.false_eq_true, false_or]
  omega

section frame
open Kit

/-- `tcBuf` writes nothing outside its 344 bytes. -/
theorem tcBuf_frame (m : SvmState) {b : UInt64} (tp src mint dst auth amt : UInt64) (dec : UInt8)
    (hb : b.toNat + 4096 < 2 ^ 64) (x : UInt64) (hx : x.toNat < b.toNat ∨ b.toNat + 344 ≤ x.toNat) :
    (tcBuf m b tp src mint dst auth amt dec).mem x = m.mem x := by
  unfold tcBuf writeInfo; dsimp only
  rw [m_w64_out hx hb (c := 32) (by decide) (by decide), m_w64_out hx hb (c := 24) (by decide) (by decide),
    m_w64_out hx hb (c := 16) (by decide) (by decide), m_w64_out hx hb (c := 8) (by decide) (by decide),
    mem_writeU64_outside _ _ _ _ (by region_omega) (by region_omega)]
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  simp (disch := frame_disch) only [m_w64_out, m_w8_out]

/-- The instruction's header, read back. -/
theorem tcBuf_hdr (m : SvmState) {b : UInt64} (tp src mint dst auth amt : UInt64) (dec : UInt8)
    (hb : b.toNat + 4096 < 2 ^ 64) :
    (tcBuf m b tp src mint dst auth amt dec).readU64 b = tp + 8 ∧
    (tcBuf m b tp src mint dst auth amt dec).readU64 (b + 8) = b + 40 ∧
    (tcBuf m b tp src mint dst auth amt dec).readU64 (b + 16) = 4 ∧
    (tcBuf m b tp src mint dst auth amt dec).readU64 (b + 24) = b + 328 ∧
    (tcBuf m b tp src mint dst auth amt dec).readU64 (b + 32) = 10 := by
  have z : ∀ s : SvmState, s.readU64 b = s.readU64 (b + 0) := fun _ => by rw [UInt64.add_zero]
  unfold tcBuf; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [z, rd_w64_off hb (c := 32) (by decide) (by decide) (by decide),
      rd_w64_off hb (c := 24) (by decide) (by decide) (by decide),
      rd_w64_off hb (c := 16) (by decide) (by decide) (by decide),
      rd_w64_off hb (c := 8) (by decide) (by decide) (by decide), UInt64.add_zero, readU64_writeU64_same]
  · rw [rd_w64_off hb (c := 32) (by decide) (by decide) (by decide),
      rd_w64_off hb (c := 24) (by decide) (by decide) (by decide),
      rd_w64_off hb (c := 16) (by decide) (by decide) (by decide), readU64_writeU64_same]
  · rw [rd_w64_off hb (c := 32) (by decide) (by decide) (by decide),
      rd_w64_off hb (c := 24) (by decide) (by decide) (by decide), readU64_writeU64_same]
  · rw [rd_w64_off hb (c := 32) (by decide) (by decide) (by decide), readU64_writeU64_same]
  · rw [readU64_writeU64_same]

/-- The four metas' keys, read back. -/
theorem tcBuf_keys (m : SvmState) {b : UInt64} (tp src mint dst auth amt : UInt64) (dec : UInt8)
    (hb : b.toNat + 4096 < 2 ^ 64) :
    (tcBuf m b tp src mint dst auth amt dec).readU64 (b + 40) = src + 8 ∧
    (tcBuf m b tp src mint dst auth amt dec).readU64 (b + 56) = mint + 8 ∧
    (tcBuf m b tp src mint dst auth amt dec).readU64 (b + 72) = dst + 8 ∧
    (tcBuf m b tp src mint dst auth amt dec).readU64 (b + 88) = auth + 8 := by
  have hdr : ∀ (s : SvmState) (d : UInt64) (v0 v1 v2 v3 v4 : UInt64), 40 ≤ d.toNat → d.toNat < 4000 →
      (((((s.writeU64 b v0).writeU64 (b + 8) v1).writeU64 (b + 16) v2).writeU64 (b + 24) v3).writeU64
        (b + 32) v4).readU64 (b + d) = s.readU64 (b + d) := by
    intro s d v0 v1 v2 v3 v4 h1 h2
    rw [rd_w64_off hb (c := 32) (by decide) h2 (by simp; omega),
      rd_w64_off hb (c := 24) (by decide) h2 (by simp; omega),
      rd_w64_off hb (c := 16) (by decide) h2 (by simp; omega),
      rd_w64_off hb (c := 8) (by decide) h2 (by simp; omega),
      readU64_writeU64_disjoint _ _ _ _ (by region_omega) (by region_omega) (by region_omega)]
  unfold tcBuf writeInfo; dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hdr _ _ _ _ _ _ _ (by decide) (by decide)] <;>
    simp only [UInt64.add_assoc, UInt64.reduceAdd] <;>
    simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off]

/-- Where the four account infos point, read back: the info of `acc` at `b + c` has its lamports at `acc + 72`,
its owner at `acc + 40`, its data at `acc + 88` and the data length `acc` had. -/
def InfoAt (M : SvmState) (m : SvmState) (p acc : UInt64) : Prop :=
  M.readU64 (p + 8) = acc + 72 ∧ M.readU64 (p + 16) = m.readU64 (acc + 80) ∧ M.readU64 (p + 24) = acc + 88 ∧
    M.readU64 (p + 32) = acc + 40

/-- An account info built from the address `acc` of an account in the input region, in a stack frame below it,
points where Agave serializes that account (`SerialInfo`). -/
theorem serial_of {i : CpiAccountInfo} {acc : UInt64} (ha : InInput acc) (hk : i.keyPtr = acc + 8)
    (hl : i.lamportsPtr = acc + 72) (ho : i.ownerPtr = acc + 40) (hd : i.dataPtr = acc + 88)
    (hip : i.infoPtr.toNat + 24 ≤ inputStart.toNat) : SerialInfo i := by
  obtain ⟨h1, h2⟩ := ha
  unfold SerialInfo
  rw [hk, hl, ho, hd]
  refine ⟨by rw [UInt64.add_assoc]; rfl, by rw [UInt64.add_assoc]; rfl, by rw [UInt64.add_assoc]; rfl, ?_, ?_, hip⟩ <;>
    rw [UInt64.toNat_add] <;> simp <;> omega

theorem tcBuf_infos (m : SvmState) {b : UInt64} (tp src mint dst auth amt : UInt64) (dec : UInt8)
    (hb : b.toNat + 4096 < 2 ^ 64)
    (hs : b.toNat + 344 ≤ (src + 80).toNat) (hs' : (src + 80).toNat + 8 < 2 ^ 64)
    (hm : b.toNat + 344 ≤ (mint + 80).toNat) (hm' : (mint + 80).toNat + 8 < 2 ^ 64)
    (hd : b.toNat + 344 ≤ (dst + 80).toNat) (hd' : (dst + 80).toNat + 8 < 2 ^ 64)
    (ha : b.toNat + 344 ≤ (auth + 80).toNat) (ha' : (auth + 80).toNat + 8 < 2 ^ 64) :
    InfoAt (tcBuf m b tp src mint dst auth amt dec) m (b + 104) src ∧
    InfoAt (tcBuf m b tp src mint dst auth amt dec) m (b + 160) mint ∧
    InfoAt (tcBuf m b tp src mint dst auth amt dec) m (b + 216) dst ∧
    InfoAt (tcBuf m b tp src mint dst auth amt dec) m (b + 272) auth := by
  have hdr : ∀ (s : SvmState) (d : UInt64) (v0 v1 v2 v3 v4 : UInt64), 40 ≤ d.toNat → d.toNat < 4000 →
      (((((s.writeU64 b v0).writeU64 (b + 8) v1).writeU64 (b + 16) v2).writeU64 (b + 24) v3).writeU64
        (b + 32) v4).readU64 (b + d) = s.readU64 (b + d) := by
    intro s d v0 v1 v2 v3 v4 h1 h2
    rw [rd_w64_off hb (c := 32) (by decide) h2 (by simp; omega),
      rd_w64_off hb (c := 24) (by decide) h2 (by simp; omega),
      rd_w64_off hb (c := 16) (by decide) h2 (by simp; omega),
      rd_w64_off hb (c := 8) (by decide) h2 (by simp; omega),
      Kit.readU64_writeU64_disjoint _ _ _ _ (by region_omega) (by region_omega) (by region_omega)]
  unfold InfoAt tcBuf writeInfo; dsimp only
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    rw [hdr _ _ _ _ _ _ _ (by decide) (by decide)] <;>
    simp (disch := frame_disch) only [Kit.readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w64_above, rd_w8_above]

/-- The four account infos' key pointers, read back. -/
theorem tcBuf_ikeys (m : SvmState) {b : UInt64} (tp src mint dst auth amt : UInt64) (dec : UInt8)
    (hb : b.toNat + 4096 < 2 ^ 64) :
    (tcBuf m b tp src mint dst auth amt dec).readU64 (b + 104) = src + 8 ∧
    (tcBuf m b tp src mint dst auth amt dec).readU64 (b + 160) = mint + 8 ∧
    (tcBuf m b tp src mint dst auth amt dec).readU64 (b + 216) = dst + 8 ∧
    (tcBuf m b tp src mint dst auth amt dec).readU64 (b + 272) = auth + 8 := by
  have hdr : ∀ (s : SvmState) (d : UInt64) (v0 v1 v2 v3 v4 : UInt64), 40 ≤ d.toNat → d.toNat < 4000 →
      (((((s.writeU64 b v0).writeU64 (b + 8) v1).writeU64 (b + 16) v2).writeU64 (b + 24) v3).writeU64
        (b + 32) v4).readU64 (b + d) = s.readU64 (b + d) := by
    intro s d v0 v1 v2 v3 v4 h1 h2
    rw [rd_w64_off hb (c := 32) (by decide) h2 (by simp; omega),
      rd_w64_off hb (c := 24) (by decide) h2 (by simp; omega),
      rd_w64_off hb (c := 16) (by decide) h2 (by simp; omega),
      rd_w64_off hb (c := 8) (by decide) h2 (by simp; omega),
      Kit.readU64_writeU64_disjoint _ _ _ _ (by region_omega) (by region_omega) (by region_omega)]
  unfold tcBuf writeInfo; dsimp only
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [hdr _ _ _ _ _ _ _ (by decide) (by decide)] <;>
    simp (disch := frame_disch) only [Kit.readU64_writeU64_same, rd_w64_off, rd_w8_off]

end frame

namespace Sh
variable {P : Nat → Bool} {b1 b2 : UInt64} {s1 s2 : SvmState}

theorem mem' (h : Sh P b1 b2 s1 s2) (c : UInt64) (hk : P c.toNat = true) : s1.mem (b1 + c) = s2.mem (b2 + c) := by
  have := (h.1 _ hk).2; simpa using this

theorem read64 (h : Sh P b1 b2 s1 s2) (c : UInt64) (hk : ∀ i < 8, P (c.toNat + i) = true) :
    s1.readU64 (b1 + c) = s2.readU64 (b2 + c) := by
  have hc : c.toNat + 8 ≤ 344 := by have := (h.1 _ (hk 7 (by decide))).1; omega
  have e : ∀ i : UInt64, i < 8 → s1.mem (b1 + c + i) = s2.mem (b2 + c + i) := fun i hi => by
    have hi' := UInt64.lt_iff_toNat_lt.mp hi; simp at hi'
    have := h.mem' (c + i) (by rw [UInt64.toNat_add]; rw [Nat.mod_eq_of_lt (by omega)]; exact hk _ hi')
    simpa [UInt64.add_assoc] using this
  unfold SvmState.readU64 SvmState.readU32
  have e0 := e 0 (by decide); rw [UInt64.add_zero, UInt64.add_zero] at e0
  have e1 := e 1 (by decide); have e2 := e 2 (by decide); have e3 := e 3 (by decide)
  have e4 := e 4 (by decide); have e5 := e 5 (by decide); have e6 := e 6 (by decide)
  have e7 := e 7 (by decide)
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at e1 e2 e3 e4 e5 e6 e7 ⊢
  simp only [e0, e1, e2, e3, e4, e5, e6, e7]

theorem bytes (h : Sh P b1 b2 s1 s2) {a : UInt64} {n : Nat} (ha : inputStart.toNat ≤ a.toNat)
    (hn : a.toNat + n ≤ 2 ^ 64) : bytesAt s1.mem a n = bytesAt s2.mem a n := by
  unfold bytesAt
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  exact h.2 _ (by rw [UInt64.toNat_add]; simp; omega)

end Sh

theorem memReadU64_eq (s : SvmState) (a : UInt64) : memReadU64 s.mem a = s.readU64 a := rfl

/-- Two frames written by `tcBuf` over memories agreeing from `inputStart` up, with the same accounts and
signer seeds of the same bytes: the called program sees the same invocation. -/
theorem view_tcBuf {m1 m2 : SvmState} {b1 b2 tp src mint dst auth amt sp1 sl1 sp2 sl2 : UInt64} {dec : UInt8}
    (hb1 : b1.toNat + 344 ≤ inputStart.toNat) (hb2 : b2.toNat + 344 ≤ inputStart.toNat)
    (hag : ∀ a : UInt64, inputStart.toNat ≤ a.toNat → m1.mem a = m2.mem a)
    (ht : InInput tp) (hs : InInput src) (hm : InInput mint) (hd : InInput dst) (ha : InInput auth)
    (hseed : seedView (tcBuf m1 b1 tp src mint dst auth amt dec).mem sp1 sl1 =
      seedView (tcBuf m2 b2 tp src mint dst auth amt dec).mem sp2 sl2) :
    cpiView (tcBuf m1 b1 tp src mint dst auth amt dec).mem
        (decodeCpiInvocation (tcBuf m1 b1 tp src mint dst auth amt dec).mem b1 (b1 + 104) 4 sp1 sl1) =
      cpiView (tcBuf m2 b2 tp src mint dst auth amt dec).mem
        (decodeCpiInvocation (tcBuf m2 b2 tp src mint dst auth amt dec).mem b2 (b2 + 104) 4 sp2 sl2) := by
  have hin := inputStart.toNat_lt
  have hS := tcBuf_sh (tp := tp) (amt := amt) (dec := dec) hb1 hb2 hag hs hm hd ha
  have hr1 : b1.toNat + 4096 < 2 ^ 64 := by simp [inputStart] at hb1 ⊢; omega
  have hr2 : b2.toNat + 4096 < 2 ^ 64 := by simp [inputStart] at hb2 ⊢; omega
  obtain ⟨h10, h11, h12, h13, h14⟩ := tcBuf_hdr m1 tp src mint dst auth amt dec hr1
  obtain ⟨h20, h21, h22, h23, h24⟩ := tcBuf_hdr m2 tp src mint dst auth amt dec hr2
  obtain ⟨k10, k11, k12, k13⟩ := tcBuf_keys m1 tp src mint dst auth amt dec hr1
  obtain ⟨k20, k21, k22, k23⟩ := tcBuf_keys m2 tp src mint dst auth amt dec hr2
  generalize tcBuf m1 b1 tp src mint dst auth amt dec = M1 at *
  generalize tcBuf m2 b2 tp src mint dst auth amt dec = M2 at *
  have kb : ∀ x : UInt64, InInput x → bytesAt M1.mem (x + 8) 32 = bytesAt M2.mem (x + 8) 32 := fun x hx =>
    hS.bytes (by rw [UInt64.toNat_add]; have := hx.1; have := hx.2; simp; omega)
      (by rw [UInt64.toNat_add]; have := hx.1; have := hx.2; simp; omega)
  have r4 : List.range 4 = [0, 1, 2, 3] := rfl
  have r10 : List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
  have u10 : UInt64.toNat 10 = 10 := rfl
  have u4 : UInt64.toNat 4 = 4 := rfl
  have n0 : Nat.toUInt64 0 = 0 := rfl
  have n1 : Nat.toUInt64 1 = 1 := rfl
  have n2 : Nat.toUInt64 2 = 2 := rfl
  have n3 : Nat.toUInt64 3 = 3 := rfl
  have n4 : Nat.toUInt64 4 = 4 := rfl
  have n5 : Nat.toUInt64 5 = 5 := rfl
  have n6 : Nat.toUInt64 6 = 6 := rfl
  have n7 : Nat.toUInt64 7 = 7 := rfl
  have n8 : Nat.toUInt64 8 = 8 := rfl
  have n9 : Nat.toUInt64 9 = 9 := rfl
  unfold cpiView decodeCpiInvocation metaView
  simp only [memReadU64_eq, h10, h11, h12, h13, h14, h20, h21, h22, h23, h24, hseed, kb tp ht, u4, u10, r4,
    List.map_cons, List.map_nil, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, UInt64.reduceMul, UInt64.reduceAdd,
    UInt64.add_zero, UInt64.add_assoc]
  simp only [k10, k11, k12, k13, k20, k21, k22, k23, kb src hs, kb mint hm, kb dst hd, kb auth ha]
  unfold bytesAt
  simp only [r10, List.map_cons, List.map_nil, decodeCpiInfos, infoView, UInt64.add_assoc, UInt64.reduceAdd,
    n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, UInt64.add_zero, memReadU64_eq]
  simp (disch := decide) only [hS.mem', hS.read64]

set_option maxRecDepth 20000 in
theorem tcBuf_eta (m : SvmState) (b tp src mint dst auth amt : UInt64) (dec : UInt8) :
    { m with mem := (tcBuf m b tp src mint dst auth amt dec).mem } = tcBuf m b tp src mint dst auth amt dec := rfl

/-- The instruction's first data byte: 12, `TransferChecked`. -/
theorem tcBuf_tag (m : SvmState) {b : UInt64} (tp src mint dst auth amt : UInt64) (dec : UInt8)
    (hb : b.toNat + 4096 < 2 ^ 64) : (tcBuf m b tp src mint dst auth amt dec).mem (b + 328) = 12 := by
  have z : ∀ (s : SvmState) (v : UInt64), (s.writeU64 b v).mem (b + 328) = s.mem (b + 328) := fun s v => by
    have e := Kit.m_w64_off (s := s) (v := v) hb (c := 0) (d := 328) (by decide) (by decide) (by decide)
    rwa [UInt64.add_zero] at e
  unfold tcBuf writeInfo; dsimp only
  rw [Kit.m_w64_off hb (c := 32) (by decide) (by decide) (by decide), Kit.m_w64_off hb (c := 24) (by decide) (by decide) (by decide),
    Kit.m_w64_off hb (c := 16) (by decide) (by decide) (by decide), Kit.m_w64_off hb (c := 8) (by decide) (by decide) (by decide), z]
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  simp (disch := frame_disch) only [Kit.m_w64_off, Kit.m_w8_off, Kit.mem_writeU8_self]

set_option maxRecDepth 20000 in
theorem tcBuf_cpiHandler (m : SvmState) (b tp src mint dst auth amt : UInt64) (dec : UInt8) :
    (tcBuf m b tp src mint dst auth amt dec).cpiHandler = m.cpiHandler := rfl

/-- The invocations of two `tcBuf` frames over memories agreeing from `inputStart` up: the same code, and
memories still agreeing from `inputStart` up. -/
theorem invoke_tcBuf {m1 m2 : SvmState} {b1 b2 tp src mint dst auth amt sp1 sl1 sp2 sl2 : UInt64} {dec : UInt8}
    (hH : CpiSeesContents m1.cpiHandler) (hh : m1.cpiHandler = m2.cpiHandler)
    (hb1 : b1.toNat + 344 ≤ inputStart.toNat) (hb2 : b2.toNat + 344 ≤ inputStart.toNat)
    (hb1' : 1 ≤ b1.toNat) (hb2' : 1 ≤ b2.toNat)
    (hag : ∀ a : UInt64, inputStart.toNat ≤ a.toNat → m1.mem a = m2.mem a)
    (ht : InInput tp) (hs : InInput src) (hm : InInput mint) (hd : InInput dst) (ha : InInput auth)
    (hseed : seedView (tcBuf m1 b1 tp src mint dst auth amt dec).mem sp1 sl1 =
      seedView (tcBuf m2 b2 tp src mint dst auth amt dec).mem sp2 sl2) :
    ∃ rc t1 t2, sysInvokeSignedC b1 (b1 + 104) 4 sp1 sl1 (tcBuf m1 b1 tp src mint dst auth amt dec) = .ok rc t1 ∧
      sysInvokeSignedC b2 (b2 + 104) 4 sp2 sl2 (tcBuf m2 b2 tp src mint dst auth amt dec) = .ok rc t2 ∧
      AgreeFrom inputStart t1 t2 ∧ { m1 with mem := t1.mem } = t1 ∧ { m2 with mem := t2.mem } = t2 := by
  have hin := inputStart.toNat_lt
  have pre : ∀ b : UInt64, 1 ≤ b.toNat → b.toNat + 344 ≤ inputStart.toNat →
      (b == 0 || ((4 : UInt64) != 0 && b + 104 == 0) || (4 : UInt64) > 255) = false := by
    intro b h1 h2
    have n0 : b ≠ 0 := fun e => by subst e; simp at h1
    have n1 : b + 104 ≠ 0 := fun e => by
      have := congrArg UInt64.toNat e; rw [UInt64.toNat_add] at this; simp at this; omega
    simp [n0, n1]
  have stk : ∀ (M : SvmState) (b : UInt64) (sp sl : UInt64), b.toNat + 344 ≤ inputStart.toNat →
      ∀ i ∈ (decodeCpiInvocation M.mem b (b + 104) 4 sp sl).infos, i.infoPtr.toNat + 24 ≤ inputStart.toNat := by
    intro M b sp sl hb i hi
    have u4 : UInt64.toNat 4 = 4 := rfl
    simp only [decodeCpiInvocation, u4, decodeCpiInfos, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.toNat_add] <;>
      simp <;> omega
  have ser : ∀ i ∈ (decodeCpiInvocation (tcBuf m1 b1 tp src mint dst auth amt dec).mem b1 (b1 + 104) 4 sp1 sl1).infos,
      SerialInfo i := by
    have hr : b1.toNat + 4096 < 2 ^ 64 := by simp [inputStart] at hb1 ⊢; omega
    have f80 : ∀ c : UInt64, InInput c → b1.toNat + 344 ≤ (c + 80).toNat ∧ (c + 80).toNat + 8 < 2 ^ 64 :=
      fun c hc => by have := hc.1; have := hc.2; rw [UInt64.toNat_add]; simp; omega
    obtain ⟨⟨i0l, -, i0p, i0o⟩, ⟨i1l, -, i1p, i1o⟩, ⟨i2l, -, i2p, i2o⟩, ⟨i3l, -, i3p, i3o⟩⟩ :=
      tcBuf_infos m1 tp src mint dst auth amt dec hr
        (f80 _ hs).1 (f80 _ hs).2 (f80 _ hm).1 (f80 _ hm).2 (f80 _ hd).1 (f80 _ hd).2 (f80 _ ha).1 (f80 _ ha).2
    obtain ⟨k0, k1, k2, k3⟩ := tcBuf_ikeys m1 tp src mint dst auth amt dec hr
    simp only [UInt64.add_assoc, UInt64.reduceAdd] at i0l i0p i0o i1l i1p i1o i2l i2p i2o i3l i3p i3o
    intro i hi
    have hst := stk _ _ _ _ hb1 i hi
    have u4 : UInt64.toNat 4 = 4 := rfl
    simp only [decodeCpiInvocation, u4, decodeCpiInfos, List.mem_cons, List.not_mem_nil, or_false, memReadU64_eq,
      UInt64.add_assoc, UInt64.reduceAdd] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact serial_of hs k0 i0l i0o i0p hst
    · exact serial_of hm k1 i1l i1o i1p hst
    · exact serial_of hd k2 i2l i2o i2p hst
    · exact serial_of ha k3 i3l i3o i3p hst
  obtain ⟨rc, t1, t2, e1, e2, hagt, ht1, ht2⟩ := invoke_agree (s1 := tcBuf m1 b1 tp src mint dst auth amt dec)
    (s2 := tcBuf m2 b2 tp src mint dst auth amt dec) (by rw [tcBuf_cpiHandler]; exact hH)
    (by rw [tcBuf_cpiHandler, tcBuf_cpiHandler]; exact hh)
    (tcBuf_sh (tp := tp) (amt := amt) (dec := dec) hb1 hb2 hag hs hm hd ha).2
    (by rw [pre b1 hb1' hb1, pre b2 hb2' hb2])
    (view_tcBuf hb1 hb2 hag ht hs hm hd ha hseed) ser (stk _ _ _ _ hb1) (stk _ _ _ _ hb2)
  refine ⟨rc, t1, t2, e1, e2, hagt, ?_, ?_⟩
  · rw [← ht1, ← tcBuf_eta m1]
  · rw [← ht2, ← tcBuf_eta m2]

theorem wrap_ge {x L : UInt64} {m : Nat} (hx : x.toNat < L.toNat) (hL : L.toNat + m ≤ 2 ^ 64) :
    ¬ (x - L).toNat < m := by
  rw [UInt64.toNat_sub]; omega

/-- A called program writes back nothing below an account info whose fields point into an account of the input
region with at most 10 MiB of data. -/
theorem accountWritable_below {p : UInt64 → UInt8} {i : CpiAccountInfo} {acc x : UInt64} (hacc : InInput acc)
    (hl : i.lamportsPtr = acc + 72) (ho : i.ownerPtr = acc + 40) (hdp : i.dataPtr = acc + 88)
    (hdl : i.dataLen.toNat ≤ 10485760) (hx : x.toNat < inputStart.toNat) (hxi : x.toNat < i.infoPtr.toNat + 16)
    (hi : i.infoPtr.toNat + 24 ≤ 2 ^ 64) :
    cpiAccountWritable p i x = false := by
  obtain ⟨h1, h2⟩ := hacc
  have t : ∀ c : UInt64, c.toNat ≤ 88 → (acc + c).toNat = acc.toNat + c.toNat := fun c hc => by
    rw [UInt64.toNat_add]; omega
  have hi16 : (i.infoPtr + 16).toNat = i.infoPtr.toNat + 16 := by rw [UInt64.toNat_add]; simp; omega
  unfold cpiAccountWritable
  split
  · rfl
  · rw [hl, ho, hdp]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]
    have q72 := t 72 (by decide); have q40 := t 40 (by decide); have q88 := t 88 (by decide)
    have q80 : (acc + 72 + 8).toNat = acc.toNat + 80 := by rw [UInt64.toNat_add, q72]; simp; omega
    simp only [UInt64.reduceToNat] at q72 q40 q88
    refine ⟨⟨⟨⟨wrap_ge (by omega) (by simp; omega), wrap_ge (by omega) (by simp; omega)⟩,
      wrap_ge (by omega) (by simp; omega)⟩, wrap_ge (by omega) (by simp; omega)⟩, ?_⟩
    apply wrap_ge (by omega)
    split
    · split
      · rename_i h3 h4
        have := UInt64.le_iff_toNat_le.mp h4; rw [UInt64.toNat_add] at this; simp at this; omega
      · rw [UInt64.toNat_add]; simp; omega
    · omega

end Spec.Amm
