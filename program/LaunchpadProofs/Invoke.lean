import LaunchpadProofs.Cpi

/-!
# What a call returns, and the System program's `Allocate` and `Assign`

`invoke_ok`: a successful `sol_invoke_signed_c` kept, of the memory its handler proposed, the bytes in the writable
accounts' regions (`merge_eq`: all of it, when every change is in one). Memory lemmas for lean-svm's raw writes
(`memWriteU64`, `memZeroBytes`, `memCopyBytes`), and `keyCopy_ok` for the program's own key copy.

`AllocateSpec` and `AssignSpec` are what InitConfig assumes of the System program, in property form: what a
successful `Allocate` or `Assign` changed and what it did not. `defaultCpiHandler_allocate` and
`defaultCpiHandler_assign` show that lean-svm's model of the System program (`defaultCpiHandler`) meets both, so
neither is vacuous.
-/

namespace LaunchpadProofs

set_option linter.unusedSimpArgs false

open LeanSVM LeanSVM.CPI Kit Launchpad LeanAmm

/-- A successful call: its handler returned 0 and a proposed memory `P`, of which the runtime kept the bytes in
the writable accounts' regions. -/
theorem invoke_ok {ix inf n sd sl : UInt64} {t s' : SvmState}
    (h : sysInvokeSignedC ix inf n sd sl t = .ok 0 s') :
    ∃ P, t.cpiHandler t.mem (decodeCpiInvocation t.mem ix inf n sd sl) = (0, P) ∧
      s' = { t with mem := fun a =>
        if cpiAddrWritable P (decodeCpiInvocation t.mem ix inf n sd sl).infos a then P a else t.mem a } := by
  unfold sysInvokeSignedC at h
  split at h
  · simp only [SvmStep.ok.injEq] at h; exact absurd h.1 (by decide)
  · dsimp only at h
    split at h
    · rename_i hrc; simp only [SvmStep.ok.injEq] at h; rw [h.1] at hrc; simp at hrc
    · rename_i hrc
      simp only [SvmStep.ok.injEq] at h
      refine ⟨_, ?_, h.2.symm⟩
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hrc
      exact Prod.ext hrc rfl

/-- `invoke_ok`, with the decoded call named. -/
theorem invoke_ok' {ix inf n sd sl : UInt64} {t s' : SvmState}
    (h : sysInvokeSignedC ix inf n sd sl t = .ok 0 s') :
    ∃ P inv, inv = decodeCpiInvocation t.mem ix inf n sd sl ∧ t.cpiHandler t.mem inv = (0, P) ∧
      s' = { t with mem := fun a => if cpiAddrWritable P inv.infos a then P a else t.mem a } := by
  obtain ⟨P, h1, h2⟩ := invoke_ok h
  exact ⟨P, _, rfl, h1, h2⟩

/-- If every byte a call's proposed memory changes is in a writable account's region, the runtime keeps it all. -/
theorem merge_eq {P m : Mem} {infos : List CpiAccountInfo}
    (hw : ∀ a, P a ≠ m a → cpiAddrWritable P infos a = true) :
    (fun a => if cpiAddrWritable P infos a then P a else m a) = P := by
  funext a
  by_cases hc : cpiAddrWritable P infos a = true
  · simp [hc]
  · simp only [hc, Bool.false_eq_true, ite_false]
    exact Classical.byContradiction fun hne => hc (hw a (Ne.symm hne))

theorem memWriteU8_ne {m : Mem} {p a : UInt64} {v : UInt8} (h : memWriteU8 m p v a ≠ m a) : a = p := by
  unfold memWriteU8 at h
  by_cases e : a = p
  · exact e
  · simp [e] at h

theorem memWriteU64_ne {m : Mem} {p a v : UInt64} (h : memWriteU64 m p v a ≠ m a) : a - p < 8 := by
  unfold memWriteU64 at h
  simp only [memWriteU8] at h
  by_cases hc : a - p < 8
  · exact hc
  exfalso
  have e : ∀ k : UInt64, k < 8 → a ≠ p + k := fun k hk e => hc (by rw [e, show p + k - p = k by apply UInt64.eq_of_toBitVec_eq; simp; bv_omega]; exact hk)
  have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide); have e3 := e 3 (by decide)
  have e4 := e 4 (by decide); have e5 := e 5 (by decide); have e6 := e 6 (by decide); have e7 := e 7 (by decide)
  simp only [UInt64.add_zero] at e0
  simp [e0, e1, e2, e3, e4, e5, e6, e7] at h

theorem memZeroBytes_ne : ∀ (n : Nat) (m : Mem) (p a : UInt64), n < 2 ^ 64 → memZeroBytes m p n a ≠ m a →
    (a - p).toNat < n := by
  intro n
  induction n with
  | zero => intro m p a _ h; exact absurd rfl h
  | succ k ih =>
    intro m p a hn h
    simp only [memZeroBytes] at h
    by_cases h1 : memZeroBytes (memWriteU8 m p 0) (p + 1) k a = memWriteU8 m p 0 a
    · rw [h1] at h; have := memWriteU8_ne h; subst this; simp
    · have := ih _ _ _ (by omega) h1
      have e : a - p = a - (p + 1) + 1 := by
        apply UInt64.eq_of_toBitVec_eq; simp; bv_omega
      rw [e, UInt64.toNat_add]; simp; omega

theorem memCopyBytes_ne : ∀ (n : Nat) (m : Mem) (p q a : UInt64), n < 2 ^ 64 → memCopyBytes m p q n a ≠ m a →
    (a - p).toNat < n := by
  intro n
  induction n with
  | zero => intro m p q a _ h; exact absurd rfl h
  | succ k ih =>
    intro m p q a hn h
    simp only [memCopyBytes] at h
    by_cases h1 : memCopyBytes (memWriteU8 m p (m q)) (p + 1) (q + 1) k a = memWriteU8 m p (m q) a
    · rw [h1] at h; have := memWriteU8_ne h; subst this; simp
    · have := ih _ _ _ _ (by omega) h1
      have e : a - p = a - (p + 1) + 1 := by
        apply UInt64.eq_of_toBitVec_eq; simp; bv_omega
      rw [e, UInt64.toNat_add]; simp; omega

theorem sub_succ_toNat {x p : UInt64} (h : x ≠ p) : (x - (p + 1)).toNat = (x - p).toNat - 1 := by
  have : x.toBitVec ≠ p.toBitVec := fun e => h (UInt64.eq_of_toBitVec_eq e)
  have h1 : (1 : UInt64).toBitVec.toNat = 1 := rfl
  simp only [UInt64.toNat, UInt64.toBitVec_sub, UInt64.toBitVec_add]
  bv_omega
theorem sub_zero_iff {x p : UInt64} : (x - p).toNat = 0 ↔ x = p := by
  constructor
  · intro h; apply UInt64.eq_of_toBitVec_eq; simp only [UInt64.toNat, UInt64.toBitVec_sub] at h; bv_omega
  · rintro rfl; simp
theorem memZeroBytes_apply : ∀ (n : Nat) (m : UInt64 → UInt8) (p x : UInt64), n < 2 ^ 64 →
    memZeroBytes m p n x = if (x - p).toNat < n then 0 else m x := by
  intro n
  induction n with
  | zero => intro m p x _; simp [memZeroBytes]
  | succ k ih =>
    intro m p x hn
    simp only [memZeroBytes]
    rw [ih _ _ _ (by omega)]
    by_cases e : x = p
    · subst e
      have : (x - (x + 1)).toNat = 2 ^ 64 - 1 := by
        have h1 : (1 : UInt64).toBitVec.toNat = 1 := rfl
        simp only [UInt64.toNat, UInt64.toBitVec_sub, UInt64.toBitVec_add]; bv_omega
      simp [this, memWriteU8, show ¬ (2 ^ 64 - 1 < k) by omega]
    · rw [sub_succ_toNat e]
      have h0 : (x - p).toNat ≠ 0 := fun h => e (sub_zero_iff.mp h)
      simp only [memWriteU8, beq_iff_eq, e, ite_false]
      by_cases c : (x - p).toNat - 1 < k
      · simp [c, show (x - p).toNat < k + 1 by omega]
      · simp [c, show ¬ (x - p).toNat < k + 1 by omega]

theorem memCopyBytes_apply : ∀ (n : Nat) (m : UInt64 → UInt8) (p q x : UInt64),
    p.toNat + n < 2 ^ 64 → q.toNat + n < 2 ^ 64 → (q.toNat + n ≤ p.toNat ∨ p.toNat + n ≤ q.toNat) →
    memCopyBytes m p q n x = if (x - p).toNat < n then m (q + (x - p)) else m x := by
  intro n
  induction n with
  | zero => intro m p q x _ _ _; simp [memCopyBytes]
  | succ k ih =>
    intro m p q x hp hq hd
    have h1 : (1 : UInt64).toBitVec.toNat = 1 := rfl
    have ep : (p + 1).toNat = p.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have eq' : (q + 1).toNat = q.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    simp only [memCopyBytes]
    rw [ih _ _ _ _ (by omega) (by omega) (by omega)]
    by_cases e : x = p
    · subst e
      have : (x - (x + 1)).toNat = 2 ^ 64 - 1 := by
        simp only [UInt64.toNat, UInt64.toBitVec_sub, UInt64.toBitVec_add]; bv_omega
      simp [this, memWriteU8, show ¬ (2 ^ 64 - 1 < k) by omega]
    · rw [sub_succ_toNat e]
      have h0 : (x - p).toNat ≠ 0 := fun h => e (sub_zero_iff.mp h)
      by_cases c : (x - p).toNat - 1 < k
      · have ea : q + 1 + (x - (p + 1)) = q + (x - p) := by
          apply UInt64.eq_of_toBitVec_eq; simp; bv_omega
        have ne : q + (x - p) ≠ p := by
          intro h
          have : (q + (x - p)).toNat = q.toNat + (x - p).toNat := by rw [UInt64.toNat_add]; omega
          rw [h] at this; omega
        simp [c, show (x - p).toNat < k + 1 by omega, ea, memWriteU8, ne]
      · simp [c, show ¬ (x - p).toNat < k + 1 by omega, memWriteU8, e]

theorem toNat_sub_out {x p : UInt64} {n : Nat} (h : x.toNat < p.toNat ∨ p.toNat + n ≤ x.toNat)
    (hp : p.toNat + n ≤ 2 ^ 64) : ¬ (x - p).toNat < n := by
  have := x.toNat_lt; have := p.toNat_lt
  rw [UInt64.toNat_sub]; omega
theorem lt_out {x p k : UInt64} (h : x.toNat < p.toNat ∨ p.toNat + k.toNat ≤ x.toNat)
    (hp : p.toNat + k.toNat ≤ 2 ^ 64) : ¬ x - p < k := fun c => toNat_sub_out h hp (UInt64.lt_iff_toNat_lt.mp c)

/-- `pubkeyCopy`'s result, when source and destination are apart: the key at `dst` is the one at `src`, and no byte
outside the 32 at `dst` changes. -/
theorem keyCopy_ok {s : SvmState} {dst src : Ptr} (hb : dst ≤ 0xFFFFFFFFFFFFFFDF) (hs : src ≤ 0xFFFFFFFFFFFFFFDF)
    (hd : src + 32 ≤ dst ∨ dst + 32 ≤ src) :
    key (keyCopy s dst src) dst = key s src ∧ ∀ x, Outside32 x dst → (keyCopy s dst src).mem x = s.mem x := by
  have e : keyCopy s dst src =
      (((s.writeU64 dst (s.readU64 src)).writeU64 (dst + 8) (s.readU64 (src + 8))).writeU64
        (dst + 16) (s.readU64 (src + 16))).writeU64 (dst + 24) (s.readU64 (src + 24)) := by
    unfold keyCopy
    dsimp only
    have c1 : (s.writeU64 dst (s.readU64 src)).readU64 (src + 8) = s.readU64 (src + 8) :=
      Kit.readU64_writeU64_disjoint _ _ _ _ (by addr_omega) (by addr_omega) (by addr_omega)
    rw [c1]
    have c2 : ((s.writeU64 dst (s.readU64 src)).writeU64 (dst + 8) (s.readU64 (src + 8))).readU64 (src + 16) =
        s.readU64 (src + 16) := by
      rw [Kit.readU64_writeU64_disjoint _ _ _ _ (by addr_omega) (by addr_omega) (by addr_omega),
        Kit.readU64_writeU64_disjoint _ _ _ _ (by addr_omega) (by addr_omega) (by addr_omega)]
    rw [c2]
    have c3 : (((s.writeU64 dst (s.readU64 src)).writeU64 (dst + 8) (s.readU64 (src + 8))).writeU64
        (dst + 16) (s.readU64 (src + 16))).readU64 (src + 24) = s.readU64 (src + 24) := by
      rw [Kit.readU64_writeU64_disjoint _ _ _ _ (by addr_omega) (by addr_omega) (by addr_omega),
        Kit.readU64_writeU64_disjoint _ _ _ _ (by addr_omega) (by addr_omega) (by addr_omega),
        Kit.readU64_writeU64_disjoint _ _ _ _ (by addr_omega) (by addr_omega) (by addr_omega)]
    rw [c3]
  have h := Kit.copyKey_ok (s := s) (dst := dst) (src := src) (u := ()) hb (by rw [copyKey_eq, ← e])
  exact ⟨h.1, h.2.1⟩

/-! ## The System program's `Allocate` and `Assign` -/

/-- The System program's `Allocate(space)` (instruction 8), as Agave runs it, when it succeeds on an account whose
call info lies below its record and whose length field lies below its data (as the runtime lays them out): the
account is writable and had no data, the space is at most 10 KiB; the account's length (both copies: the call's
info and the account's record) becomes the space, that much data is zeroed, and nothing else changes. -/
def AllocateSpec (h : Mem → CpiInvocation → UInt64 × Mem) : Prop :=
  ∀ mem inv acc rest, key { mem := mem } inv.progKeyPtr = (0, 0, 0, 0) → 12 ≤ inv.dataLen →
    memReadU32 mem inv.dataPtr = 8 → inv.infos = acc :: rest →
    (acc.infoPtr + 16).toNat + 8 ≤ (acc.lamportsPtr + 8).toNat → (acc.lamportsPtr + 8).toNat + 8 ≤ acc.dataPtr.toNat →
    acc.dataPtr.toNat + 10240 < 2 ^ 64 → (h mem inv).1 = 0 →
    acc.isWritable = true ∧ acc.dataLen = 0 ∧ memReadU64 mem (inv.dataPtr + 4) ≤ 10240 ∧
    memReadU64 (h mem inv).2 (acc.infoPtr + 16) = memReadU64 mem (inv.dataPtr + 4) ∧
    memReadU64 (h mem inv).2 (acc.lamportsPtr + 8) = memReadU64 mem (inv.dataPtr + 4) ∧
    (∀ i : UInt64, i.toNat < (memReadU64 mem (inv.dataPtr + 4)).toNat → (h mem inv).2 (acc.dataPtr + i) = 0) ∧
    (∀ x : UInt64, ¬ x - (acc.infoPtr + 16) < 8 → ¬ x - (acc.lamportsPtr + 8) < 8 →
      ¬ (x - acc.dataPtr).toNat < (memReadU64 mem (inv.dataPtr + 4)).toNat → (h mem inv).2 x = mem x)

/-- The System program's `Assign(owner)` (instruction 1), when it succeeds, the 32 bytes after the instruction
number lying below the account's owner field: the account is writable, its owner becomes those 32 bytes, and
nothing else changes. -/
def AssignSpec (h : Mem → CpiInvocation → UInt64 × Mem) : Prop :=
  ∀ mem inv acc rest, key { mem := mem } inv.progKeyPtr = (0, 0, 0, 0) → 36 ≤ inv.dataLen →
    memReadU32 mem inv.dataPtr = 1 → inv.infos = acc :: rest →
    (inv.dataPtr + 4).toNat + 32 ≤ acc.ownerPtr.toNat → acc.ownerPtr.toNat + 32 < 2 ^ 64 → (h mem inv).1 = 0 →
    acc.isWritable = true ∧ key { mem := (h mem inv).2 } acc.ownerPtr = key { mem := mem } (inv.dataPtr + 4) ∧
    (∀ x : UInt64, ¬ x - acc.ownerPtr < 32 → (h mem inv).2 x = mem x)

/-! ## lean-svm's model of the System program meets both -/

theorem memWriteU64_at (m : Mem) (p v k : UInt64) (hk : k < 8) :
    memWriteU64 m p v (p + k) = (v >>> (8 * k)).toUInt8 := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
    have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
    rcases (show k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨
        k.toNat = 6 ∨ k.toNat = 7 by omega) with h | h | h | h | h | h | h | h <;>
      simp [← UInt64.toNat_inj, h]
  unfold memWriteU64 memWriteU8
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem memReadU64_memWriteU64 (m : Mem) (p v : UInt64) : memReadU64 (memWriteU64 m p v) p = v := by
  have h0 := memWriteU64_at m p v 0 (by decide)
  have h1 := memWriteU64_at m p v 1 (by decide)
  have h2 := memWriteU64_at m p v 2 (by decide)
  have h3 := memWriteU64_at m p v 3 (by decide)
  have h4 := memWriteU64_at m p v 4 (by decide)
  have h5 := memWriteU64_at m p v 5 (by decide)
  have h6 := memWriteU64_at m p v 6 (by decide)
  have h7 := memWriteU64_at m p v 7 (by decide)
  simp only [UInt64.add_zero] at h0
  show ({ mem := memWriteU64 m p v } : SvmState).readU64 p = v
  apply UInt64.toNat_inj.mp
  rw [readU64_toNat, readU32_toNat, readU32_toNat]
  simp only [UInt64.add_assoc, UInt64.reduceAdd, h0, h1, h2, h3, h4, h5, h6, h7]
  simp [UInt64.toNat_shiftRight, UInt64.toNat_toUInt8, Nat.shiftRight_eq_div_pow]
  have := v.toNat_lt
  omega

/-- A write of 8 bytes leaves a byte outside them. -/
theorem memWriteU64_out {m : Mem} {p v x : UInt64} (hx : ¬ x - p < 8) : memWriteU64 m p v x = m x :=
  Classical.byContradiction fun hne => hx (memWriteU64_ne hne)

theorem memReadU64_congr {m m' : Mem} {a : UInt64} (ha : a.toNat + 8 < 2 ^ 64)
    (h : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 → m' x = m x) : memReadU64 m' a = memReadU64 m a :=
  rd_of (s := { mem := m }) (t := { mem := m' }) ha h

/-- Two 8-byte reads agree when their bytes do, byte for byte. -/
theorem memReadU64_shift {m m' : Mem} {a b : UInt64} (h : ∀ j : UInt64, j < 8 → m (a + j) = m' (b + j)) :
    memReadU64 m a = memReadU64 m' b := by
  unfold memReadU64 memReadU32
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide); have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  simp only [UInt64.add_zero] at h0
  simp only [UInt64.add_assoc, UInt64.reduceAdd, h0, h1, h2, h3, h4, h5, h6, h7]

theorem defaultCpiHandler_allocate : AllocateSpec defaultCpiHandler := by
  intro mem inv acc rest hk hl hop hi hIL hLD hD hrc
  simp only [key, Prod.mk.injEq] at hk
  obtain ⟨k0, k1, k2, k3⟩ := hk
  have e0 : memReadU64 mem inv.progKeyPtr = 0 := k0
  have e1 : memReadU64 mem (inv.progKeyPtr + 8) = 0 := k1
  have e2 : memReadU64 mem (inv.progKeyPtr + 16) = 0 := k2
  have e3 : memReadU64 mem (inv.progKeyPtr + 24) = 0 := k3
  have hl' := UInt64.le_iff_toNat_le.mp hl
  have hl4 : ¬ inv.dataLen < 4 := by rw [UInt64.lt_iff_toNat_lt]; simp at hl' ⊢; omega
  have hl12 : ¬ inv.dataLen < 12 := by rw [UInt64.lt_iff_toNat_lt]; simp at hl' ⊢; omega
  unfold defaultCpiHandler at hrc ⊢
  simp only [e0, e1, e2, e3, hop, hi, hl4, hl12, UInt64.or_self, beq_self_eq_true, ite_true, ite_false,
    Bool.false_eq_true, show ((8 : UInt32) == 2) = false by decide] at hrc ⊢
  split at hrc
  · simp at hrc
  · rename_i hc
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, decide_eq_true_eq, not_or,
      Bool.not_eq_false, Decidable.not_not] at hc
    obtain ⟨⟨hw, hz⟩, hs⟩ := hc
    simp only [hw, hz, hs, Bool.not_true, Bool.false_or, bne_self_eq_false, Bool.or_false, ite_false,
      Bool.false_eq_true, decide_false]
    generalize memReadU64 mem (inv.dataPtr + 4) = sp at *
    have hs' : sp.toNat ≤ 10240 := by simpa [UInt64.lt_iff_toNat_lt] using hs
    have hsp : sp ≤ 10240 := UInt64.le_iff_toNat_le.mpr (by simpa using hs')
    have Z := memZeroBytes_apply sp.toNat
      (memWriteU64 (memWriteU64 mem (acc.infoPtr + 16) sp) (acc.lamportsPtr + 8) sp) acc.dataPtr
    have zI : ∀ x : UInt64, x.toNat < acc.dataPtr.toNat → ¬ (x - acc.dataPtr).toNat < sp.toNat := fun x hx =>
      toNat_sub_out (Or.inl hx) (by omega)
    have hsN : sp.toNat < 2 ^ 64 := sp.toNat_lt
    refine ⟨by first | trivial | exact hw, by first | trivial | exact hz, hsp, ?_, ?_, ?_, ?_⟩
    · rw [memReadU64_congr (m := memWriteU64 mem (acc.infoPtr + 16) sp) (by omega) fun x h1 h2 => by
        have hx1 : x.toNat < acc.dataPtr.toNat := by omega
        have hx2 : x.toNat < (acc.lamportsPtr + 8).toNat := by omega
        have hl8 : (acc.lamportsPtr + 8).toNat + (8 : UInt64).toNat ≤ 2 ^ 64 := by
          rw [show (8 : UInt64).toNat = 8 from rfl]; omega
        rw [Z x hsN, ite_eq_right_iff.mpr (fun c => absurd c (zI x hx1)), memWriteU64_out (lt_out (Or.inl hx2) hl8)]]
      exact memReadU64_memWriteU64 _ _ _
    · rw [memReadU64_congr (m := memWriteU64 (memWriteU64 mem (acc.infoPtr + 16) sp) (acc.lamportsPtr + 8) sp)
        (by omega) fun x h1 h2 => by
          have hx1 : x.toNat < acc.dataPtr.toNat := by omega
          rw [Z x hsN, ite_eq_right_iff.mpr (fun c => absurd c (zI x hx1))]]
      exact memReadU64_memWriteU64 _ _ _
    · intro i hi
      rw [Z _ hsN, show acc.dataPtr + i - acc.dataPtr = i by
        apply UInt64.eq_of_toBitVec_eq; simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]; bv_omega]; simp [hi]
    · intro x h1 h2 h3
      rw [Z x hsN, ite_eq_right_iff.mpr (fun c => absurd c h3), memWriteU64_out h2, memWriteU64_out h1]

theorem defaultCpiHandler_assign : AssignSpec defaultCpiHandler := by
  intro mem inv acc rest hk hl hop hi hDO hO hrc
  simp only [key, Prod.mk.injEq] at hk
  obtain ⟨k0, k1, k2, k3⟩ := hk
  have e0 : memReadU64 mem inv.progKeyPtr = 0 := k0
  have e1 : memReadU64 mem (inv.progKeyPtr + 8) = 0 := k1
  have e2 : memReadU64 mem (inv.progKeyPtr + 16) = 0 := k2
  have e3 : memReadU64 mem (inv.progKeyPtr + 24) = 0 := k3
  have hl' := UInt64.le_iff_toNat_le.mp hl
  have hl4 : ¬ inv.dataLen < 4 := by rw [UInt64.lt_iff_toNat_lt]; simp at hl' ⊢; omega
  have hl36 : ¬ inv.dataLen < 36 := by rw [UInt64.lt_iff_toNat_lt]; simp at hl' ⊢; omega
  unfold defaultCpiHandler at hrc ⊢
  simp only [e0, e1, e2, e3, hop, hi, hl4, hl36, UInt64.or_self, beq_self_eq_true, ite_true, ite_false,
    Bool.false_eq_true, show ((1 : UInt32) == 2) = false by decide, show ((1 : UInt32) == 8) = false by decide]
    at hrc ⊢
  split at hrc
  · simp at hrc
  · rename_i hc
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hc
    simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false, true_and]
    have C : ∀ x, memCopyBytes mem acc.ownerPtr (inv.dataPtr + 4) 32 x =
        if (x - acc.ownerPtr).toNat < 32 then mem (inv.dataPtr + 4 + (x - acc.ownerPtr)) else mem x :=
      fun x => memCopyBytes_apply 32 mem acc.ownerPtr (inv.dataPtr + 4) x (by omega) (by omega) (Or.inl hDO)
    have G : ∀ t : UInt64, t.toNat < 32 →
        memCopyBytes mem acc.ownerPtr (inv.dataPtr + 4) 32 (acc.ownerPtr + t) = mem (inv.dataPtr + 4 + t) := by
      intro t ht
      have e : acc.ownerPtr + t - acc.ownerPtr = t := by
        apply UInt64.eq_of_toBitVec_eq; simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]; bv_omega
      rw [C, e]; simp [ht]
    have W : ∀ k : UInt64, k.toNat ≤ 24 → memReadU64 (memCopyBytes mem acc.ownerPtr (inv.dataPtr + 4) 32)
        (acc.ownerPtr + k) = memReadU64 mem (inv.dataPtr + 4 + k) := fun k hk =>
      memReadU64_shift fun j hj => by
        have hj' := UInt64.lt_iff_toNat_lt.mp hj; simp at hj'
        rw [UInt64.add_assoc, UInt64.add_assoc, G _ (by rw [UInt64.toNat_add]; omega)]
    refine ⟨?_, ?_⟩
    · have w0 := W 0 (by decide); simp only [UInt64.add_zero] at w0
      simp only [key, ← memRead64]
      rw [w0, W 8 (by decide), W 16 (by decide), W 24 (by decide)]
    · intro x hx
      rw [C x, ite_eq_right_iff.mpr (fun c => absurd (UInt64.lt_iff_toNat_lt.mpr (by simpa using c)) hx)]

end LaunchpadProofs
