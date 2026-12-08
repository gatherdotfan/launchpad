import LaunchpadProofs.Buyback

/-!
# Launch's token metadata

The two Token-2022 token-metadata calls Launch makes, `Initialize` and `UpdateAuthority(none)`, and what each leaves
in the mint, byte for byte. Their contracts (`MetadataInitSpec`, `MetadataUpdateSpec`) state the entry `Initialize`
installs (`metaEntry`: the update authority, the mint, the strings from the instruction, no additional fields) and the
32 bytes `UpdateAuthority` changes; both keep the mint's lamports and everything outside the call's own account infos.
`UpdateAuthority` is assumed only of a mint whose data ends with its metadata entry (`MetadataLast`), what
`Initialize` leaves.
-/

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
  | 0, _, _ => rfl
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

/-! ## Bytes -/

/-- What `memcpy`'s loop leaves at each destination byte: after `n` of its steps (the last `n` offsets), a byte it
copied holds the source's, any other the destination's; the two ranges apart. -/
theorem cp_val {dst src len : UInt64} (hd : dst.toNat + len.toNat < 2 ^ 64) (hs : src.toNat + len.toNat < 2 ^ 64)
    (hsep : dst.toNat + len.toNat ≤ src.toNat ∨ src.toNat + len.toNat ≤ dst.toNat) :
    ∀ (n : Nat) (st : SvmState), n ≤ len.toNat → ∀ i : Nat, i < len.toNat →
      (sysMemcpy.loop dst src len n st).mem (dst + i.toUInt64) =
        if len.toNat - n ≤ i then st.mem (src + i.toUInt64) else st.mem (dst + i.toUInt64)
  | 0, st, _, i, hi => by simp only [sysMemcpy.loop, Nat.sub_zero]; simp [Nat.not_le.mpr hi]
  | n + 1, st, hn, i, hi => by
    have ho : ((len.toNat - (n + 1)).toUInt64).toNat = len.toNat - (n + 1) :=
      UInt64.toNat_ofNat_of_lt' (by have := len.toNat_lt; simp only [UInt64.size]; omega)
    have hi' : (i.toUInt64).toNat = i := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
    show (sysMemcpy.loop dst src len n _).mem _ = _
    rw [cp_val hd hs hsep n _ (by omega) i hi]
    have hne : ∀ j : Nat, j < len.toNat → j ≠ len.toNat - (n + 1) →
        dst + j.toUInt64 ≠ dst + (len.toNat - (n + 1)).toUInt64 := by
      intro j hj hjo e
      have e' := congrArg UInt64.toNat e
      have hj' : (j.toUInt64).toNat = j := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
      rw [UInt64.toNat_add, UInt64.toNat_add, hj', ho] at e'
      simp only [UInt64.size, Nat.reducePow] at e'
      omega
    have hsd : src + i.toUInt64 ≠ dst + (len.toNat - (n + 1)).toUInt64 := by
      intro e
      have e' := congrArg UInt64.toNat e
      rw [UInt64.toNat_add, UInt64.toNat_add, hi', ho] at e'
      simp only [UInt64.size, Nat.reducePow] at e'
      omega
    by_cases c1 : len.toNat - n ≤ i
    · rw [if_pos c1, if_pos (by omega)]
      exact mem_writeU8_ne _ _ _ _ hsd
    · rw [if_neg c1]
      by_cases c2 : i = len.toNat - (n + 1)
      · rw [if_pos (by omega)]
        subst c2
        exact mem_writeU8_self _ _ _
      · rw [if_neg (by omega)]
        exact mem_writeU8_ne _ _ _ _ (hne i hi c2)

/-- A whole `memcpy`: each destination byte holds the source's. -/
theorem memcpy_val {dst src len : UInt64} {st : SvmState} (hd : dst.toNat + len.toNat < 2 ^ 64)
    (hs : src.toNat + len.toNat < 2 ^ 64)
    (hsep : dst.toNat + len.toNat ≤ src.toNat ∨ src.toNat + len.toNat ≤ dst.toNat) :
    bytesAt (sysMemcpy.loop dst src len len.toNat st).mem dst len.toNat = bytesAt st.mem src len.toNat := by
  unfold bytesAt
  congr 2
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [cp_val hd hs hsep _ _ (Nat.le_refl _) i hi, if_pos (by omega)]


/-- A number's two bytes, least significant first. -/
def le16 (v : Nat) : ByteArray := ⟨#[v.toUInt8, (v / 256).toUInt8]⟩

/-- A number's four bytes, least significant first. -/
def le32 (v : Nat) : ByteArray := ⟨#[v.toUInt8, (v / 256).toUInt8, (v / 65536).toUInt8, (v / 16777216).toUInt8]⟩

/-- `n` zero bytes. -/
def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

@[simp] theorem le16_size (v : Nat) : (le16 v).size = 2 := rfl
@[simp] theorem le32_size (v : Nat) : (le32 v).size = 4 := rfl
@[simp] theorem zeros_size (n : Nat) : (zeros n).size = n := by simp [zeros, ByteArray.size]
@[simp] theorem bytesAt_size (m : Mem) (a : UInt64) (n : Nat) : (bytesAt m a n).size = n := by
  simp [bytesAt, ByteArray.size]

/-- Bytes at consecutive addresses, split in two. -/
theorem bytesAt_add (m : Mem) (a : UInt64) (n k : Nat) :
    bytesAt m a (n + k) = bytesAt m a n ++ bytesAt m (a + n.toUInt64) k := by
  unfold bytesAt
  apply ByteArray.ext
  rw [ByteArray.data_append]
  apply Array.toList_inj.mp
  simp only [Array.toList_append, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, UInt64.add_assoc]
  congr 2
  exact UInt64.ofNat_add n i

/-- Bytes at consecutive addresses, split in two, the second part's address given. -/
theorem bytesAt_split {m : Mem} {a a' : UInt64} {n k : Nat} (h : a'.toNat = a.toNat + n) :
    bytesAt m a (n + k) = bytesAt m a n ++ bytesAt m a' k := by
  rw [bytesAt_add]
  congr 2
  apply UInt64.toNat_inj.mp
  have := a'.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_ofNat']
  try simp only [UInt64.size, Nat.reducePow] at *
  omega

/-- Bytes equal pointwise. -/
theorem bytesAt_ext {m m' : Mem} {a a' : UInt64} {n : Nat}
    (h : ∀ i : Nat, i < n → m' (a' + i.toUInt64) = m (a + i.toUInt64)) : bytesAt m' a' n = bytesAt m a n := by
  unfold bytesAt
  congr 2
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

/-- Bytes where two memories agree. -/
theorem bytesAt_frame {m m' : Mem} {p : UInt64} {n : Nat} (hp : p.toNat + n < 2 ^ 64)
    (h : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + n → m' x = m x) : bytesAt m' p n = bytesAt m p n :=
  bytesAt_ext fun i hi => by
    have e : (p + i.toUInt64).toNat = p.toNat + i := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat']; try simp only [UInt64.size, Nat.reducePow]; omega
    exact h _ (by omega) (by omega)

/-- Two splits of the same bytes, the first parts of equal length: the parts are equal. -/
theorem append_inj {x y x' y' : ByteArray} (h : x ++ y = x' ++ y') (hs : x.size = x'.size) : x = x' ∧ y = y' := by
  have h' := congrArg ByteArray.data h
  simp only [ByteArray.data_append] at h'
  have := Array.append_inj h' hs
  exact ⟨ByteArray.ext this.1, ByteArray.ext this.2⟩

theorem bytesAt_get {m : Mem} {a : UInt64} {n i : Nat} (hi : i < n) :
    (bytesAt m a n).data[i]'(by simp [bytesAt]; exact hi) = m (a + i.toUInt64) := by
  simp [bytesAt]

/-- Bytes read from memory equal to `n` zero bytes: each is zero. -/
theorem bytesAt_zeros {m : Mem} {a : UInt64} {n : Nat} (h : bytesAt m a n = zeros n) :
    ∀ i : Nat, i < n → m (a + i.toUInt64) = 0 := by
  intro i hi
  rw [← bytesAt_get (m := m) (a := a) hi]
  have := congrArg ByteArray.data h
  simp only [this, zeros, Array.getElem_replicate]

theorem bytesAt_two (m : Mem) (a : UInt64) : bytesAt m a 2 = ⟨#[m a, m (a + 1)]⟩ := by
  simp [bytesAt, List.range_succ]

theorem bytes_four (m : Mem) (a : UInt64) :
    bytesAt m a 4 = ⟨#[m a, m (a + 1), m (a + 2), m (a + 3)]⟩ := by
  simp [bytesAt, List.range_succ]

theorem readU16_toNat (m : Mem) (a : UInt64) :
    (({ mem := m } : SvmState).readU16 a).toNat = (m a).toNat + (m (a + 1)).toNat * 256 := by
  unfold SvmState.readU16
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, UInt16.reduceToNat, Nat.reduceMod]
  have b0 := (m a).toNat_lt; have b1 := (m (a + 1)).toNat_lt
  have e : (m (a + 1)).toNat <<< 8 % 65536 = (m (a + 1)).toNat <<< 8 := by
    simp only [Nat.shiftLeft_eq, Nat.reducePow]; omega
  rw [e, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
  simp only [Nat.shiftLeft_eq, Nat.reducePow]
  omega

/-- A 16-bit read, as its two bytes. -/
theorem readU16_bytes {m : Mem} {a : UInt64} {v : UInt16} (h : ({ mem := m } : SvmState).readU16 a = v) :
    bytesAt m a 2 = le16 v.toNat := by
  have e := readU16_toNat m a
  rw [h] at e
  rw [bytesAt_two]
  unfold le16
  have b0 := (m a).toNat_lt; have b1 := (m (a + 1)).toNat_lt
  have h0 : m a = v.toNat.toUInt8 := by
    apply UInt8.toNat_inj.mp; simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.reducePow]; omega
  have h1 : m (a + 1) = (v.toNat / 256).toUInt8 := by
    apply UInt8.toNat_inj.mp; simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.reducePow]; omega
  rw [h0, h1]

/-- A 32-bit write, read back as its four bytes. -/
theorem bytesAt_w32_le (s : SvmState) (a : UInt64) (v : UInt32) :
    bytesAt (s.writeU32 a v).mem a 4 = le32 v.toNat := by
  rw [bytes_four]
  obtain ⟨h0, h1, h2, h3⟩ := Kit.mem_writeU32_bytes s a v
  rw [h0, h1, h2, h3]
  unfold le32
  have hv := v.toNat_lt
  have g0 : v.toUInt8 = v.toNat.toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp only [UInt32.toNat_toUInt8, Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.reducePow]
  have g1 : (v >>> 8).toUInt8 = (v.toNat / 256).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.toUInt8_eq,
      UInt8.toNat_ofNat', Nat.reducePow, UInt32.reduceToNat, Nat.reduceMod]
  have g2 : (v >>> 16).toUInt8 = (v.toNat / 65536).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.toUInt8_eq,
      UInt8.toNat_ofNat', Nat.reducePow, UInt32.reduceToNat, Nat.reduceMod]
  have g3 : (v >>> 24).toUInt8 = (v.toNat / 16777216).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.toUInt8_eq,
      UInt8.toNat_ofNat', Nat.reducePow, UInt32.reduceToNat, Nat.reduceMod]
  rw [g0, g1, g2, g3]

/-- A 64-bit write of zero, read back as eight zero bytes. -/
theorem bytesAt_w64_zero (s : SvmState) (a : UInt64) (ha : a.toNat + 8 < 2 ^ 64) :
    bytesAt (s.writeU64 a 0).mem a 8 = zeros 8 := by
  have e : (s.writeU64 a 0) = (s.writeU32 a 0).writeU32 (a + 4) 0 := rfl
  rw [e, bytesAt_split (k := 4) (n := 4) (a' := a + 4) (by rw [UInt64.toNat_add]; simp; omega),
    bytesAt_w32_le, bytesAt_frame (m := (s.writeU32 a 0).mem) (by omega) fun x h1 h2 =>
      mw32 (by rw [UInt64.toNat_add]; simp; omega) (by rw [UInt64.toNat_add]; simp; omega),
    bytesAt_w32_le]
  rfl

/-! Bytes past a write or copy elsewhere: the bytes before it. -/

theorem bytesAt_mcp {st : SvmState} {dst src len p : UInt64} {n : Nat} (hd : dst.toNat + len.toNat < 2 ^ 64)
    (hp : p.toNat + n < 2 ^ 64) (h : p.toNat + n ≤ dst.toNat ∨ dst.toNat + len.toNat ≤ p.toNat) :
    bytesAt (sysMemcpy.loop dst src len len.toNat st).mem p n = bytesAt st.mem p n :=
  bytesAt_frame hp fun x h1 h2 => mcp hd (by omega)

theorem bytesAt_w8 {st : SvmState} {a p : UInt64} {v : UInt8} {n : Nat}
    (hp : p.toNat + n < 2 ^ 64) (h : p.toNat + n ≤ a.toNat ∨ a.toNat + 1 ≤ p.toNat) :
    bytesAt (st.writeU8 a v).mem p n = bytesAt st.mem p n :=
  bytesAt_frame hp fun x h1 h2 => mw8 (by omega)

theorem bytesAt_w32 {st : SvmState} {a p : UInt64} {v : UInt32} {n : Nat} (ha : a.toNat + 4 < 2 ^ 64)
    (hp : p.toNat + n < 2 ^ 64) (h : p.toNat + n ≤ a.toNat ∨ a.toNat + 4 ≤ p.toNat) :
    bytesAt (st.writeU32 a v).mem p n = bytesAt st.mem p n :=
  bytesAt_frame hp fun x h1 h2 => mw32 (by omega) ha

theorem bytesAt_w64 {st : SvmState} {a p : UInt64} {v : UInt64} {n : Nat} (ha : a.toNat + 8 < 2 ^ 64)
    (hp : p.toNat + n < 2 ^ 64) (h : p.toNat + n ≤ a.toNat ∨ a.toNat + 8 ≤ p.toNat) :
    bytesAt (st.writeU64 a v).mem p n = bytesAt st.mem p n :=
  bytesAt_frame hp fun x h1 h2 => mw64 (by omega) ha

/-! ## Token-2022's token-metadata calls -/

/-- An account length Token-2022 reaches for `n` bytes of mint: a mint's length is kept off a multisig's (355) by 2
bytes more. -/
def acctLen (n : Nat) : Nat := if n = 355 then 357 else n

/-- The token-metadata entry `Initialize` installs after the mint's first 234 bytes: its type (19) and the length of
what follows; the update authority; the mint; the name, symbol and URI as the instruction gave them (`strs`: each a
4-byte length and its bytes); and no additional fields (a 4-byte count, 0). -/
def metaEntry (upd mnt strs : ByteArray) : ByteArray :=
  le16 19 ++ le16 (strs.size + 68) ++ upd ++ mnt ++ strs ++ le32 0

/-- The data at `data` of length `len` ends with its token-metadata entry, as `Initialize` leaves a mint whose only
extension was the metadata pointer: the pointer (type 18, 64 bytes) at 166, the entry (`metaEntry`) at 234, and after
it only the zero bytes `acctLen` adds. -/
def MetadataLast (mem : Mem) (data : UInt64) (len : Nat) : Prop :=
  bytesAt mem (data + 166) 4 = le16 18 ++ le16 64 ∧
  ∃ upd mnt strs : ByteArray, upd.size = 32 ∧ mnt.size = 32 ∧ len = acctLen (306 + strs.size) ∧
    bytesAt mem (data + 234) (len - 234) = metaEntry upd mnt strs ++ zeros (len - (306 + strs.size))

/-- Token metadata `Initialize`'s discriminator. -/
abbrev discInit : UInt64 := 0x8d4db858a21ee1d2
/-- Token metadata `UpdateAuthority`'s discriminator. -/
abbrev discFreeze : UInt64 := 0x7b566454e4a6e4d7

/-- Token-2022's token-metadata `Initialize` (its first 8 bytes of data `discInit`; its accounts the metadata's
account, the update authority, the mint, its minting authority), when it succeeds on a metadata account that is a
mint of 234 bytes whose only extension is the metadata pointer, laid out as the runtime lays it out: the account was
writable; it grows by the entry (`metaEntry`: the update authority's and the mint's addresses, and the instruction's
strings after the discriminator), to its length (`acctLen`), at most 10 KiB more (the runtime's limit on growth in a
call); both copies of its length (the account's record and the call's info) become that; and nothing else changes
outside the call's account infos (4 × 56 bytes): not its lamports, not its first 234 bytes. -/
def MetadataInitSpec (h : Mem → CpiInvocation → UInt64 × Mem) (tokenProgram : UInt64 × UInt64 × UInt64 × UInt64) :
    Prop :=
  ∀ mem inv md upd mnt rest,
    key { mem := mem } inv.progKeyPtr = tokenProgram → 8 ≤ inv.dataLen → rd mem inv.dataPtr = discInit →
    inv.infos = md :: upd :: mnt :: rest → md.dataLen = 234 →
    bytesAt mem (md.dataPtr + 166) 4 = le16 18 ++ le16 64 →
    md.lamportsPtr.toNat + 16 ≤ md.dataPtr.toNat → md.dataPtr.toNat + 10474 < 2 ^ 64 → (h mem inv).1 = 0 →
    md.isWritable = true ∧ acctLen (298 + inv.dataLen.toNat) ≤ 234 + 10240 ∧
    (rd (h mem inv).2 (md.lamportsPtr + 8)).toNat = acctLen (298 + inv.dataLen.toNat) ∧
    (rd (h mem inv).2 (md.infoPtr + 16)).toNat = acctLen (298 + inv.dataLen.toNat) ∧
    bytesAt (h mem inv).2 (md.dataPtr + 234) (acctLen (298 + inv.dataLen.toNat) - 234) =
      metaEntry (bytesAt mem upd.keyPtr 32) (bytesAt mem mnt.keyPtr 32)
        (bytesAt mem (inv.dataPtr + 8) (inv.dataLen.toNat - 8)) ++
      zeros (acctLen (298 + inv.dataLen.toNat) - (298 + inv.dataLen.toNat)) ∧
    ∀ x : UInt64, (x.toNat < md.lamportsPtr.toNat + 8 ∨
      (md.lamportsPtr.toNat + 16 ≤ x.toNat ∧ x.toNat < md.dataPtr.toNat + 234) ∨
      md.dataPtr.toNat + acctLen (298 + inv.dataLen.toNat) ≤ x.toNat) →
      (x.toNat < md.infoPtr.toNat ∨ md.infoPtr.toNat + 224 ≤ x.toNat) → (h mem inv).2 x = mem x

/-- Token-2022's token-metadata `UpdateAuthority` (its first 8 bytes of data `discFreeze`, its first account the
metadata's account), when it succeeds on an account whose data ends with its metadata entry (`MetadataLast`): the
account was writable; the entry's update authority (its 32 bytes at 238) becomes the 32 bytes after the
discriminator; nothing else changes outside the call's account infos (2 × 56 bytes): not its lamports, not its
length (the entry keeps its size). -/
def MetadataUpdateSpec (h : Mem → CpiInvocation → UInt64 × Mem) (tokenProgram : UInt64 × UInt64 × UInt64 × UInt64) :
    Prop :=
  ∀ mem inv md rest,
    key { mem := mem } inv.progKeyPtr = tokenProgram → 40 ≤ inv.dataLen → rd mem inv.dataPtr = discFreeze →
    inv.infos = md :: rest → MetadataLast mem md.dataPtr md.dataLen.toNat → md.dataPtr.toNat + 10474 < 2 ^ 64 →
    (h mem inv).1 = 0 →
    md.isWritable = true ∧ bytesAt (h mem inv).2 (md.dataPtr + 238) 32 = bytesAt mem (inv.dataPtr + 8) 32 ∧
    ∀ x : UInt64, (x.toNat < md.dataPtr.toNat + 238 ∨ md.dataPtr.toNat + 270 ≤ x.toNat) →
      (x.toNat < md.infoPtr.toNat ∨ md.infoPtr.toNat + 112 ≤ x.toNat) → (h mem inv).2 x = mem x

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

/-- A writable account's data is written back: up to its length, and up to a new length the callee gives (in the
call's info) within the runtime's 10 KiB. -/
theorem writable_data {m' : Mem} {info : CpiAccountInfo} {infos : List CpiAccountInfo} {x : UInt64} {n : Nat}
    (hin : info ∈ infos) (hw : info.isWritable = true) (hd : info.dataLen.toNat + 10240 < 2 ^ 64)
    (hx1 : info.dataPtr.toNat ≤ x.toNat) (hx2 : x.toNat < info.dataPtr.toNat + n)
    (hn : n ≤ info.dataLen.toNat ∨ (n ≤ (rd m' (info.infoPtr + 16)).toNat ∧ n ≤ info.dataLen.toNat + 10240)) :
    cpiAddrWritable m' infos x = true := by
  unfold cpiAddrWritable
  rw [List.any_eq_true]
  refine ⟨info, hin, ?_⟩
  unfold cpiAccountWritable
  have hx : (x - info.dataPtr).toNat = x.toNat - info.dataPtr.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hx1)
  have r : memReadU64 m' (info.infoPtr + 16) = rd m' (info.infoPtr + 16) := rfl
  have hl : (info.dataLen + 10240).toNat = info.dataLen.toNat + 10240 := by
    rw [UInt64.toNat_add]; simp; omega
  simp only [hw, Bool.not_true, Bool.false_eq_true, ite_false, r, Bool.or_eq_true, decide_eq_true_eq]
  right
  rw [UInt64.lt_iff_toNat_lt, hx]
  split
  · rename_i c1
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at c1
    split
    · omega
    · rename_i c2; rw [UInt64.le_iff_toNat_le, hl] at c2; rw [hl]; omega
  · rename_i c1; rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at c1; omega

set_option maxHeartbeats 16000000 in
/-- Token-2022's `Initialize`, as Launch calls it, when it succeeds on a mint of 234 bytes whose only extension is the
metadata pointer: the mint's length becomes `acctLen` of its 318 bytes and the strings'; the entry after its first
234 bytes is `metaEntry` of the authority's address, the mint's, and the name, symbol and URI (each a 4-byte length
and its bytes from where Launch points), padded with zeros; nothing else above the stack changes. -/
theorem metadataInit_ok {tp mint auth ks : Ptr} {bump : UInt8} {name nl sym sl uri ul : UInt64}
    {s s' : SvmState} {u : Unit} {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hsp : 1000 ≤ s.stackSp.toNat) (htp : AboveStack s.stackSp tp) (hmint : AboveStack s.stackSp mint)
    (hauth : AboveStack s.stackSp auth) (hname : s.stackSp.toNat ≤ name.toNat ∧ name.toNat + 256 < 2 ^ 64)
    (hsym : s.stackSp.toNat ≤ sym.toNat ∧ sym.toNat + 256 < 2 ^ 64)
    (huri : s.stackSp.toNat ≤ uri.toNat ∧ uri.toNat + 256 < 2 ^ 64)
    (hT : MetadataInitSpec s.cpiHandler K) (hprog : key s (tp + 8) = K)
    (hn : nl.toNat + sl.toNat + ul.toNat ≤ 242)
    (hlen : s.readU64 (mint + 80) = 234) (hext : bytesAt s.mem (mint + 88 + 166) 4 = le16 18 ++ le16 64)
    (h : metadataInit tp mint auth ks bump name nl sym sl uri ul s = .ok u s') :
    s'.stackSp = s.stackSp - 768 ∧ s'.cpiHandler = s.cpiHandler ∧
    (s'.readU64 (mint + 80)).toNat = acctLen (318 + nl.toNat + sl.toNat + ul.toNat) ∧
    bytesAt s'.mem (mint + 88 + 234) (acctLen (318 + nl.toNat + sl.toNat + ul.toNat) - 234) =
      metaEntry (bytesAt s.mem (auth + 8) 32) (bytesAt s.mem (mint + 8) 32)
        (le32 nl.toNat ++ bytesAt s.mem name nl.toNat ++ le32 sl.toNat ++ bytesAt s.mem sym sl.toNat ++
          le32 ul.toNat ++ bytesAt s.mem uri ul.toNat) ++
      zeros (acctLen (318 + nl.toNat + sl.toNat + ul.toNat) - (318 + nl.toNat + sl.toNat + ul.toNat)) ∧
    MetadataLast s'.mem (mint + 88) (s'.readU64 (mint + 80)).toNat ∧
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (x.toNat < mint.toNat + 80 ∨
      (mint.toNat + 88 ≤ x.toNat ∧ x.toNat < mint.toNat + 88 + 234) ∨
      mint.toNat + 88 + acctLen (318 + nl.toNat + sl.toNat + ul.toNat) ≤ x.toNat) → s'.mem x = s.mem x := by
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
  obtain ⟨p1, p2⟩ := htp; obtain ⟨c1, c2⟩ := hmint; obtain ⟨a1', a2'⟩ := hauth
  obtain ⟨n1, n2⟩ := hname; obtain ⟨y1, y2⟩ := hsym; obtain ⟨r1, r2⟩ := huri
  obtain ⟨t0, ht0, h⟩ : ∃ t0, t0 = _ ∧ cpiExec tp b 4 (b + 136) L (b + 120) t0 = .ok u s' := ⟨_, rfl, h⟩
  -- the instruction's strings, as Launch built them on the stack
  have P1 : bytesAt t0.mem (b + 144) 4 = le32 nl.toNat := by
    rw [ht0]
    simp (disch := adisch) only [bytesAt_mcp, bytesAt_w8, bytesAt_w32, bytesAt_w64, bytesAt_w32_le,
      UInt64.toNat_toUInt32]
    rw [Nat.mod_eq_of_lt (by omega)]
  have P2 : bytesAt t0.mem (b + 148) nl.toNat = bytesAt s.mem name nl.toNat := by
    rw [ht0]
    simp (disch := adisch) only [bytesAt_mcp, bytesAt_w8, bytesAt_w32, bytesAt_w64, memcpy_val]
  have P3 : bytesAt t0.mem A1 4 = le32 sl.toNat := by
    rw [ht0]
    simp (disch := adisch) only [bytesAt_mcp, bytesAt_w8, bytesAt_w32, bytesAt_w64, bytesAt_w32_le,
      UInt64.toNat_toUInt32]
    rw [Nat.mod_eq_of_lt (by omega)]
  have P4 : bytesAt t0.mem A2 sl.toNat = bytesAt s.mem sym sl.toNat := by
    rw [ht0]
    simp (disch := adisch) only [bytesAt_mcp, bytesAt_w8, bytesAt_w32, bytesAt_w64, memcpy_val]
  have P5 : bytesAt t0.mem A3 4 = le32 ul.toNat := by
    rw [ht0]
    simp (disch := adisch) only [bytesAt_mcp, bytesAt_w8, bytesAt_w32, bytesAt_w64, bytesAt_w32_le,
      UInt64.toNat_toUInt32]
    rw [Nat.mod_eq_of_lt (by omega)]
  have P6 : bytesAt t0.mem A4 ul.toNat = bytesAt s.mem uri ul.toNat := by
    rw [ht0]
    simp (disch := adisch) only [bytesAt_mcp, bytesAt_w8, bytesAt_w32, bytesAt_w64, memcpy_val]
  have PS : bytesAt t0.mem (b + 144) (L.toNat - 8) =
      le32 nl.toNat ++ bytesAt s.mem name nl.toNat ++ le32 sl.toNat ++ bytesAt s.mem sym sl.toNat ++
        le32 ul.toNat ++ bytesAt s.mem uri ul.toNat := by
    rw [show L.toNat - 8 = 4 + (nl.toNat + (4 + (sl.toNat + (4 + ul.toNat)))) by omega,
      bytesAt_split (a' := b + 148) (by adisch), bytesAt_split (a' := A1) (by adisch),
      bytesAt_split (a' := A2) (by adisch), bytesAt_split (a' := A3) (by adisch),
      bytesAt_split (a' := A4) (by adisch), P1, P2, P3, P4, P5, P6]
    simp only [ByteArray.append_assoc]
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
  clear ht0 P1 P2 P3 P4 P5 P6
  simp only [UInt64.add_zero] at T0a0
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
  have e88 : (mint + 88).toNat = mint.toNat + 88 := by lin
  have e166 : (mint + 88 + 166).toNat = mint.toNat + 254 := by lin
  rw [H1, T0h] at hQ
  obtain ⟨hw, hlim, hlen', hinfo, hbytes, hfr⟩ := hT t1.mem inv _ _ _ _
    (by rw [D1]; show key t1 (tp + 8) = K; rw [← hprog]
        exact key_of (p := tp + 8) (by omega) fun x a _ => TS x (by omega))
    (by rw [D1]; show 8 ≤ L; exact UInt64.le_iff_toNat_le.mpr (by simp; omega))
    (by rw [D1]; show t1.readU64 (b + 136) = _
        rw [rd_of (by omega) fun x a _ => F1 x (Or.inr (by omega))]; exact T0d)
    (by rw [D1])
    (by simp only [infoAt]; rw [r80, hlen])
    (by simp only [infoAt]; rw [← hext]; exact bytesAt_frame (by omega) fun x h1 h2 => TS x (by omega))
    (by simp only [infoAt]; lin) (by simp only [infoAt]; lin) (by rw [hQ])
  rw [hQ] at hfr hlen' hinfo hbytes
  have dl : inv.dataLen = L := by rw [D1]
  have dp : inv.dataPtr = b + 136 := by rw [D1]
  rw [dl, aL, show 298 + (20 + nl.toNat + sl.toNat + ul.toNat) = 318 + nl.toNat + sl.toNat + ul.toNat by omega]
    at hlim hlen' hinfo hbytes hfr
  rw [dp, show b + 136 + 8 = b + 144 by rw [UInt64.add_assoc]; rfl] at hbytes
  simp only [infoAt] at hfr hlen' hinfo hbytes hw
  generalize hN : acctLen (318 + nl.toNat + sl.toNat + ul.toNat) = N at *
  have hN1 : 318 + nl.toNat + sl.toNat + ul.toNat ≤ N := by rw [← hN]; unfold acctLen; split <;> omega
  have hN2 : N ≤ 562 := by rw [← hN]; unfold acctLen; split <;> omega
  have e234 : (mint + 88 + 234).toNat = mint.toNat + 322 := by lin
  have ea8 : (auth + 8).toNat = auth.toNat + 8 := by lin
  have em8 : (mint + 8).toNat = mint.toNat + 8 := by lin
  have e144 : (b + 144).toNat = b.toNat + 144 := by lin
  have K1 : bytesAt t1.mem (auth + 8) 32 = bytesAt s.mem (auth + 8) 32 :=
    bytesAt_frame (by omega) fun x h1 h2 => TS x (by omega)
  have K2 : bytesAt t1.mem (mint + 8) 32 = bytesAt s.mem (mint + 8) 32 :=
    bytesAt_frame (by omega) fun x h1 h2 => TS x (by omega)
  have K3 : bytesAt t1.mem (b + 144) (L.toNat - 8) = bytesAt t0.mem (b + 144) (L.toNat - 8) :=
    bytesAt_frame (by omega) fun x h1 h2 => F1 x (Or.inr (by omega))
  rw [K1, K2, show 20 + nl.toNat + sl.toNat + ul.toNat - 8 = L.toNat - 8 by omega, K3, PS] at hbytes
  have hin : infoAt t0 mint (b - 328 + 104) ∈ inv.infos := by rw [D1]; simp
  -- what the runtime writes back: the call's memory, where the account is writable
  have WB : ∀ x : UInt64, cpiAddrWritable Q inv.infos x = true → s'.mem x = Q x := fun x hx => by
    rw [hs']; show (if _ then Q x else t1.mem x) = Q x; rw [hx]; rfl
  have C3 : (s'.readU64 (mint + 80)).toNat = N := by
    have e72 : (mint + 72 + 8).toNat = mint.toNat + 80 := by lin
    have : s'.readU64 (mint + 80) = rd Q (mint + 72 + 8) := by
      rw [show mint + 72 + 8 = mint + 80 by rw [UInt64.add_assoc]; rfl]
      apply rd_of (by omega)
      intro x h1 h2
      apply WB
      have hk : x - (mint + 72 + 8) < 8 := UInt64.lt_iff_toNat_lt.mpr (by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e72]; simp; omega)
      have := writable_len (m' := Q) (info := infoAt t0 mint (b - 328 + 104)) (infos := inv.infos)
        (k := x - (mint + 72 + 8)) hin (by simp only [infoAt]; exact hw) hk
      simp only [infoAt] at this
      rwa [show mint + 72 + 8 + (x - (mint + 72 + 8)) = x by
        rw [UInt64.add_comm, UInt64.sub_add_cancel]] at this
    rw [this]; exact hlen'
  have C4 : bytesAt s'.mem (mint + 88 + 234) (N - 234) = bytesAt Q (mint + 88 + 234) (N - 234) := by
    apply bytesAt_frame (by lin)
    intro x h1 h2
    apply WB
    apply writable_data (n := N) hin (by simp only [infoAt]; exact hw) (by simp only [infoAt]; rw [r80, hlen]; simp)
      (by simp only [infoAt]; lin) (by simp only [infoAt]; lin)
    right; simp only [infoAt]; rw [r80, hlen, hinfo]; exact ⟨Nat.le_refl _, by simp; omega⟩
  have C5 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (x.toNat < mint.toNat + 80 ∨
      (mint.toNat + 88 ≤ x.toNat ∧ x.toNat < mint.toNat + 88 + 234) ∨ mint.toNat + 88 + N ≤ x.toNat) →
      s'.mem x = s.mem x := fun x hx hm => by
    rw [hs']; show (if _ then Q x else t1.mem x) = _
    rw [hfr x (by lin) (by lin)]
    split <;> exact TS x hx
  have hsz : (le32 nl.toNat ++ bytesAt s.mem name nl.toNat ++ le32 sl.toNat ++ bytesAt s.mem sym sl.toNat ++
      le32 ul.toNat ++ bytesAt s.mem uri ul.toNat).size = 12 + nl.toNat + sl.toNat + ul.toNat := by
    simp only [ByteArray.size_append, le32_size, bytesAt_size]; omega
  rw [C4]
  refine ⟨?_, ?_, C3, hbytes, ?_, C5⟩
  · rw [hs']; show t1.stackSp = _; rw [Sp1, ← hb]; apply UInt64.eq_of_toBitVec_eq; simp; bv_omega
  · rw [hs']; show t1.cpiHandler = _; rw [H1, T0h]
  · refine ⟨?_, bytesAt s.mem (auth + 8) 32, bytesAt s.mem (mint + 8) 32,
      le32 nl.toNat ++ bytesAt s.mem name nl.toNat ++ le32 sl.toNat ++ bytesAt s.mem sym sl.toNat ++
        le32 ul.toNat ++ bytesAt s.mem uri ul.toNat, by simp, by simp, ?_, ?_⟩
    · have e254 : (mint + 88 + 166).toNat = mint.toNat + 254 := by lin
      rw [← hext]
      exact bytesAt_frame (by omega) fun x h1 h2 => C5 x (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · rw [C3, ← hN, hsz, show 306 + (12 + nl.toNat + sl.toNat + ul.toNat) = 318 + nl.toNat + sl.toNat + ul.toNat by
        omega]
    · rw [C3, C4, hbytes, hsz, show 306 + (12 + nl.toNat + sl.toNat + ul.toNat) = 318 + nl.toNat + sl.toNat +
        ul.toNat by omega]

/-- `MetadataLast` depends only on the data's bytes from 166 on. -/
theorem MetadataLast_congr {m m' : Mem} {data : UInt64} {len : Nat} (hd : data.toNat + len < 2 ^ 64)
    (h : ∀ x : UInt64, data.toNat + 166 ≤ x.toNat → x.toNat < data.toNat + len → m' x = m x)
    (H : MetadataLast m data len) : MetadataLast m' data len := by
  obtain ⟨e, upd, mnt, strs, hu, hm, hl, hb⟩ := H
  have h306 : 306 ≤ len := by rw [hl]; unfold acctLen; split <;> omega
  have e166 : (data + 166).toNat = data.toNat + 166 := by rw [UInt64.toNat_add]; simp; omega
  have e234 : (data + 234).toNat = data.toNat + 234 := by rw [UInt64.toNat_add]; simp; omega
  refine ⟨?_, upd, mnt, strs, hu, hm, hl, ?_⟩
  · rw [← e]; exact bytesAt_frame (by omega) fun x h1 h2 => h x (by omega) (by omega)
  · rw [← hb]; exact bytesAt_frame (by omega) fun x h1 h2 => h x (by omega) (by omega)

/-- Bytes `A ++ B ++ C` at `p` of which only the middle `B` (at `q`, before `r`) changed, to `B'`. -/
theorem bytes_replace {m m' : Mem} {p q r : UInt64} {n : Nat} {A B C B' : ByteArray}
    (hq : q.toNat = p.toNat + A.size) (hr : r.toNat = q.toNat + B.size) (hn : A.size + B.size ≤ n)
    (hp : p.toNat + n < 2 ^ 64) (h : bytesAt m p n = A ++ B ++ C) (h' : bytesAt m' q B.size = B')
    (hfr : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + n →
      (x.toNat < q.toNat ∨ r.toNat ≤ x.toNat) → m' x = m x) :
    bytesAt m' p n = A ++ B' ++ C := by
  have sp : ∀ mm : Mem, bytesAt mm p n =
      bytesAt mm p A.size ++ bytesAt mm q B.size ++ bytesAt mm r (n - A.size - B.size) := fun mm => by
    have e : n = A.size + (B.size + (n - A.size - B.size)) := by omega
    have := congrArg (bytesAt mm p) e
    rw [bytesAt_split hq, bytesAt_split hr, ← ByteArray.append_assoc] at this
    exact this
  rw [sp m] at h
  rw [sp m']
  obtain ⟨h1, h2⟩ := append_inj h (by simp [ByteArray.size_append])
  obtain ⟨h3, -⟩ := append_inj h1 (by simp)
  rw [h', bytesAt_frame (m := m) (by omega) fun x a b => hfr x a (by omega) (Or.inl (by omega)), h3,
    bytesAt_frame (m := m) (by omega) fun x a b => hfr x (by omega) (by omega) (Or.inr (by omega)), h2]

/-- The metadata entry at `p`, its update authority (at `q`) replaced by 32 zero bytes, nothing else changed. -/
theorem metaEntry_freeze {m m' : Mem} {p q : UInt64} {n : Nat} {upd mnt strs Z : ByteArray}
    (hu : upd.size = 32) (hq : q.toNat = p.toNat + 4) (hn : 36 ≤ n) (hp : p.toNat + n < 2 ^ 64)
    (h : bytesAt m p n = metaEntry upd mnt strs ++ Z) (h' : bytesAt m' q 32 = zeros 32)
    (hfr : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + n →
      (x.toNat < q.toNat ∨ q.toNat + 32 ≤ x.toNat) → m' x = m x) :
    bytesAt m' p n = metaEntry (zeros 32) mnt strs ++ Z := by
  have h0 : bytesAt m p n = (le16 19 ++ le16 (strs.size + 68)) ++ upd ++ (mnt ++ strs ++ le32 0 ++ Z) := by
    rw [h]; simp only [metaEntry, ByteArray.append_assoc]
  obtain ⟨r, hr⟩ : ∃ r : UInt64, r.toNat = q.toNat + 32 :=
    ⟨q + 32, by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega⟩
  have := bytes_replace (m' := m') (q := q) (r := r) (B' := zeros 32) (by simp [hq]) (by rw [hr, hu])
    (by simp [ByteArray.size_append, hu]; omega) hp h0 (by rw [hu]; exact h') (fun x a b c => hfr x a b (by omega))
  rw [this]; simp only [metaEntry, ByteArray.append_assoc]

set_option maxHeartbeats 16000000 in
/-- Token-2022's `UpdateAuthority(none)`, as Launch calls it, when it succeeds on a mint whose data ends with its
metadata entry: the entry's update authority (its 32 bytes at 238) is zero, none; nothing else above the stack
changes. -/
theorem metadataFreeze_ok {tp mint auth ks : Ptr} {bump : UInt8}
    {s s' : SvmState} {u : Unit} {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hsp : 1000 ≤ s.stackSp.toNat) (htp : AboveStack s.stackSp tp) (hmint : AboveStack s.stackSp mint)
    (hauth : AboveStack s.stackSp auth)
    (hT : MetadataUpdateSpec s.cpiHandler K) (hprog : key s (tp + 8) = K)
    (hmax : s.readU64 (mint + 80) ≤ 10485760)
    (hlast : MetadataLast s.mem (mint + 88) (s.readU64 (mint + 80)).toNat)
    (h : metadataFreeze tp mint auth ks bump s = .ok u s') :
    s'.stackSp = s.stackSp - 488 ∧ s'.cpiHandler = s.cpiHandler ∧
    bytesAt s'.mem (mint + 88 + 238) 32 = zeros 32 ∧
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (x.toNat < mint.toNat + 88 + 238 ∨ mint.toNat + 88 + 270 ≤ x.toNat) →
      s'.mem x = s.mem x := by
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
  -- the new authority: 32 zero bytes
  have Z : bytesAt t0.mem (b + 112) 32 = zeros 32 := by
    rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, bytesAt_split (a' := b + 120) (by adisch),
      bytesAt_split (a' := b + 128) (by adisch), bytesAt_split (a' := b + 136) (by adisch)]
    rw [ht0]
    simp (disch := adisch) only [bytesAt_w8, bytesAt_w32, bytesAt_w64, bytesAt_w64_zero]
    rfl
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
  have e112 : (b + 112).toNat = b.toNat + 112 := by lin
  have e88 : (mint + 88).toNat = mint.toNat + 88 := by lin
  have e238 : (mint + 88 + 238).toNat = mint.toNat + 326 := by lin
  have hmx := UInt64.le_iff_toNat_le.mp hmax
  simp only [UInt64.reduceToNat] at hmx
  have h306 : 306 ≤ (s.readU64 (mint + 80)).toNat := by
    obtain ⟨-, _, _, _, -, -, hl, -⟩ := hlast; rw [hl]; unfold acctLen; split <;> omega
  rw [H1, T0h] at hQ
  obtain ⟨hw, hnew, hfr⟩ := hT t1.mem inv (infoAt t0 mint (b - 328 + 104)) _
    (by rw [D1]; show key t1 (tp + 8) = K; rw [← hprog]
        exact key_of (p := tp + 8) (by omega) fun x a _ => TS x (by omega))
    (by rw [D1]; show (40 : UInt64) ≤ 40; decide)
    (by rw [D1]; show t1.readU64 (b + 104) = _
        rw [rd_of (by omega) fun x a _ => F1 x (Or.inr (by omega))]; exact T0d)
    (by rw [D1])
    (by simp only [infoAt]; rw [r80]
        exact MetadataLast_congr (by omega) (fun x h1 h2 => TS x (by omega)) hlast)
    (by simp only [infoAt]; lin) (by rw [hQ])
  rw [hQ] at hfr hnew
  have dp : inv.dataPtr = b + 104 := by rw [D1]
  rw [dp, show b + 104 + 8 = b + 112 by rw [UInt64.add_assoc]; rfl,
    bytesAt_frame (m := t0.mem) (by omega) fun x h1 h2 => F1 x (Or.inr (by omega)), Z] at hnew
  simp only [infoAt] at hfr hnew hw
  have hin : infoAt t0 mint (b - 328 + 104) ∈ inv.infos := by rw [D1]; simp
  have WB : ∀ x : UInt64, cpiAddrWritable Q inv.infos x = true → s'.mem x = Q x := fun x hx => by
    rw [hs']; show (if _ then Q x else t1.mem x) = Q x; rw [hx]; rfl
  refine ⟨?_, ?_, ?_, fun x hx hm => ?_⟩
  · rw [hs']; show t1.stackSp = _; rw [Sp1, ← hb]; apply UInt64.eq_of_toBitVec_eq; simp; bv_omega
  · rw [hs']; show t1.cpiHandler = _; rw [H1, T0h]
  · rw [← hnew]
    apply bytesAt_frame (by omega)
    intro x h1 h2
    apply WB
    apply writable_data (n := 270) hin (by simp only [infoAt]; exact hw) (by simp only [infoAt]; rw [r80]; omega)
      (by simp only [infoAt]; omega) (by simp only [infoAt]; omega)
    left; simp only [infoAt]; rw [r80]; omega
  · rw [hs']; show (if _ then Q x else t1.mem x) = _
    rw [hfr x (by omega) (by lin)]
    split <;> exact TS x hx

end LaunchpadProofs
