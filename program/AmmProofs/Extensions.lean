import AmmProofs.Checks

/-!
# What `checkMint` guarantees of a Token-2022 mint's extensions

`LeanAmm.extensionsHarmless` walks a mint's TLV extension area (entries of a 2-byte type, a 2-byte length and
that many bytes, from data offset 166). `tlvOk` is the same walk as a function of memory, and
`extensionsHarmless_eq` says the program's walk computes exactly it, changing nothing.

`tlvOk m data 166 len 64 = true` means: walking the entries from offset 166, each entry met before the first one
of type 0 (`Uninitialized`) or the end of the data, at most 64 of them, has a type `LeanAmm.harmless` accepts
(mint close authority, confidential transfers, interest-bearing and scaled amounts, metadata, groups and their
pointers). `MintHarmless` is that, or a plain 82-byte mint; `checkMint_harmless` says every mint `checkMint`
accepts satisfies it. `MintHarmless_congr` says it depends only on the mint's data.
-/

namespace AmmProofs

open LeanSVM LeanSVM.CPI Kit LeanAmm

/-- The walk of `extensionsHarmless`, as a function of memory. -/
def tlvOk (m : Mem) (data off stop fuel : UInt64) : Bool :=
  if h : fuel = 0 then false
  else if off + 4 > stop then true
  else
    let t := ({ mem := m } : SvmState).readU16 (data + off)
    if t == 0 then true
    else if !(harmless t) then false
    else tlvOk m data (off + 4 + (({ mem := m } : SvmState).readU16 (data + (off + 2))).toUInt64) stop (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

theorem extensionsHarmless_eq : ∀ (n : Nat) (fuel data off stop : UInt64) (s : SvmState),
    fuel.toNat = n → extensionsHarmless data off stop fuel s = .ok (tlvOk s.mem data off stop fuel) s := by
  intro n
  induction n with
  | zero =>
    intro fuel data off stop s hf
    have : fuel = 0 := UInt64.toNat_inj.mp (by simpa using hf)
    subst this
    rw [extensionsHarmless, tlvOk]; simp only [dite_true]; rfl
  | succ n ih =>
    intro fuel data off stop s hf
    have hne : fuel ≠ 0 := fun e => by subst e; simp at hf
    have mk : ∀ p, ({ mem := s.mem } : SvmState).readU16 p = s.readU16 p := fun _ => rfl
    rw [extensionsHarmless, tlvOk]
    simp only [hne, dite_false, mk]
    by_cases c1 : off + 4 > stop
    · simp only [c1, ite_true]; rfl
    · simp only [c1, ite_false, bind_apply, loadU16, rawLoadU16_apply]
      by_cases c2 : (s.readU16 (data + off) == 0) = true
      · simp only [c2, ite_true]; rfl
      · by_cases c3 : (!harmless (s.readU16 (data + off))) = true
        · simp only [c2, c3, ite_true, ite_false, Bool.false_eq_true]; rfl
        · simp only [c2, c3, ite_false, Bool.false_eq_true, bind_apply, rawLoadU16_apply]
          rw [ih (fuel - 1) data _ stop s (by
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega)]

/-- A mint the pool can hold: a plain 82-byte mint, or a Token-2022 mint whose account type is `Mint` and whose
extensions are all harmless (`tlvOk`). -/
def MintHarmless (m : Mem) (dataPtr dataLen : UInt64) : Prop :=
  dataLen = 82 ∨ (166 ≤ dataLen ∧ m (dataPtr + 165) = 1 ∧ tlvOk m dataPtr 166 dataLen 64 = true)

/-- Every mint `checkMint` accepts is harmless. -/
theorem checkMint_harmless {mint tp : AccountView} {s s' : SvmState} {d : UInt8}
    (h : checkMint mint tp s = .ok d s') : MintHarmless s.mem (mint + 88) (s.readU64 (mint + 80)) := by
  unfold checkMint AccountView.ownerPtr AccountView.keyPtr AccountView.dataLen AccountView.readDataU8
    AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  rw [pubkeyEq_eq] at h1; simp only [SvmStep.ok.injEq] at h1; obtain ⟨-, hs⟩ := h1; rw [← hs] at h2
  obtain ⟨_, s1, h1, h3⟩ := bind_ok h2; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h3
  have h4 := load64_ok h3
  obtain ⟨_, s1, h1, h5⟩ := bind_ok h4; obtain ⟨h82, hs⟩ := require_ok h1; rw [hs] at h5
  have h6 := load8_ok h5
  obtain ⟨_, s1, h1, h7⟩ := bind_ok h6; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h7
  dsimp only at h7
  simp only [decide_eq_true_eq] at h82
  split at h7
  · rename_i hgt
    obtain ⟨_, s1, h1, h8⟩ := bind_ok h7; obtain ⟨h166, hs⟩ := require_ok h1; rw [hs] at h8
    have h9 := load8_ok h8
    obtain ⟨_, s1, h1, h10⟩ := bind_ok h9; obtain ⟨hty, hs⟩ := require_ok h1; rw [hs] at h10
    obtain ⟨r, s1, h1, h11⟩ := bind_ok h10
    rw [extensionsHarmless_eq _ _ _ _ _ _ rfl] at h1
    simp only [SvmStep.ok.injEq] at h1; obtain ⟨hr, hs⟩ := h1; rw [← hs] at h11
    obtain ⟨_, s1, h1, h12⟩ := bind_ok h11; obtain ⟨hok, -⟩ := require_ok h1
    simp only [decide_eq_true_eq, beq_iff_eq] at h166 hty
    right
    refine ⟨h166, ?_, ?_⟩
    · have e : mint + (ABI.accDataOffset + 165) = mint + 88 + 165 := by rw [UInt64.add_assoc]
      rw [← e]; first | exact hty | rfl
    · rw [← hr] at hok; exact hok
  · rename_i hle
    left
    apply UInt64.toNat_inj.mp
    have a := UInt64.le_iff_toNat_le.mp h82
    have b : ¬ (s.readU64 (mint + ABI.accDataLenOffset)).toNat > 82 := fun c =>
      hle (UInt64.lt_iff_toNat_lt.mpr (by simpa using c))
    simp [ABI.accDataLenOffset] at a b ⊢; omega

theorem readU16_congr {m m' : Mem} {a : UInt64} (h0 : m' a = m a) (h1 : m' (a + 1) = m (a + 1)) :
    ({ mem := m' } : SvmState).readU16 a = ({ mem := m } : SvmState).readU16 a := by
  unfold SvmState.readU16; simp only [h0, h1]

/-- The walk reads only the `stop` bytes from `data`. -/
theorem tlvOk_congr {m m' : Mem} {data stop : UInt64}
    (hm : ∀ x : UInt64, data.toNat ≤ x.toNat → x.toNat < data.toNat + stop.toNat → m' x = m x)
    (hd : data.toNat + stop.toNat < 2 ^ 64) :
    ∀ (n : Nat) (fuel off : UInt64), fuel.toNat = n → off.toNat + 65539 * n ≤ 4194662 →
      tlvOk m' data off stop fuel = tlvOk m data off stop fuel := by
  intro n
  induction n with
  | zero =>
    intro fuel off hf _
    have : fuel = 0 := UInt64.toNat_inj.mp (by simpa using hf)
    subst this
    unfold tlvOk; simp
  | succ n ih =>
    intro fuel off hf ho
    have hne : fuel ≠ 0 := fun e => by subst e; simp at hf
    conv => lhs; rw [tlvOk]
    conv => rhs; rw [tlvOk]
    simp only [hne, dite_false]
    by_cases c1 : off + 4 > stop
    · simp only [c1, ite_true]
    · have c1' : off.toNat + 4 ≤ stop.toNat := by
        have := mt UInt64.lt_iff_toNat_lt.mpr c1
        rw [UInt64.toNat_add] at this; simp at this; omega
      have r1 : ({ mem := m' } : SvmState).readU16 (data + off) = ({ mem := m } : SvmState).readU16 (data + off) :=
        readU16_congr (hm _ (by rw [UInt64.toNat_add]; omega) (by rw [UInt64.toNat_add]; omega))
          (hm _ (by rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega)
            (by rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega))
      have r2 : ({ mem := m' } : SvmState).readU16 (data + (off + 2)) =
          ({ mem := m } : SvmState).readU16 (data + (off + 2)) :=
        readU16_congr (hm _ (by rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega)
            (by rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega))
          (hm _ (by rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add]; simp; omega)
            (by rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add]; simp; omega))
      simp only [c1, ite_false, r1, r2]
      by_cases c2 : (({ mem := m } : SvmState).readU16 (data + off) == 0) = true
      · simp only [c2, ite_true]
      · by_cases c3 : (!harmless (({ mem := m } : SvmState).readU16 (data + off))) = true
        · simp only [c2, c3, ite_true, ite_false, Bool.false_eq_true]
        · simp only [c2, c3, ite_false, Bool.false_eq_true]
          apply ih (fuel - 1) _
          · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
          · have hl := (({ mem := m } : SvmState).readU16 (data + (off + 2))).toNat_lt
            rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega

/-- A mint the pool holds, as the pool requires of it: harmless (as `checkMint` checks when the pool opens and at
its first deposit), with its data before the next account `next`. -/
def MintOk (s : SvmState) (mint : AccountView) (next : UInt64) : Prop :=
  MintHarmless s.mem (mint + 88) (s.readU64 (mint + 80)) ∧
  (mint + 88).toNat + (s.readU64 (mint + 80)).toNat ≤ next.toNat

/-- Whether a mint is harmless depends only on its data. -/
theorem MintHarmless_congr {m m' : Mem} {p l : UInt64}
    (hm : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + l.toNat → m' x = m x)
    (hpl : p.toNat + l.toNat < 2 ^ 64) (h : MintHarmless m p l) : MintHarmless m' p l := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · have h1' := UInt64.le_iff_toNat_le.mp h1
    simp at h1'
    refine Or.inr ⟨h1, ?_, ?_⟩
    · rw [hm _ (by rw [UInt64.toNat_add]; simp; omega) (by rw [UInt64.toNat_add]; simp; omega)]; exact h2
    · rw [tlvOk_congr (m := m) hm hpl 64 64 166 rfl (by decide)]; exact h3

/-- A harmless mint, whose header length word and data lie before `next`, stays harmless in a later state `t`
that leaves those bytes alone, in the form the token-call theorems ask: for every memory agreeing with `t` above
`t`'s stack pointer. -/
theorem harmless_at {s t : SvmState} {mint : AccountView} {next : UInt64}
    (hM : MintHarmless s.mem (mint + 88) (s.readU64 (mint + 80)))
    (hfit : (mint + 88).toNat + (s.readU64 (mint + 80)).toNat ≤ next.toNat) (hn : next.toNat < 2 ^ 64)
    (hm80 : mint.toNat + 88 < 2 ^ 64) (hab : t.stackSp.toNat ≤ mint.toNat)
    (G : ∀ x : UInt64, mint.toNat + 80 ≤ x.toNat → x.toNat < next.toNat → t.mem x = s.mem x) :
    ∀ m : Mem, (∀ x : UInt64, t.stackSp.toNat ≤ x.toNat → m x = t.mem x) →
      MintHarmless m (mint + 88) (t.readU64 (mint + 80)) := by
  intro m hm
  have e88 : (mint + 88).toNat = mint.toNat + 88 := by rw [UInt64.toNat_add]; simp; omega
  have hl : t.readU64 (mint + 80) = s.readU64 (mint + 80) := readU64_congr fun k hk => G _
    (by have := UInt64.lt_iff_toNat_lt.mp hk; simp at this; rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega)
    (by have := UInt64.lt_iff_toNat_lt.mp hk; simp at this; rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega)
  rw [hl]
  exact MintHarmless_congr (fun x h1 h2 => (hm x (by omega)).trans (G x (by omega) (by omega))) (by omega) hM

end AmmProofs
