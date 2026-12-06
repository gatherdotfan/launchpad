import AmmSpec.Amm.SwapLemmas

/-!
# The AMM build's `checkMint`

`LeanAmm.checkMint` is the build's function at 354 (the mint in r1, the token program in r2, where to put the
decimals in r3); its walk over a Token-2022 mint's extensions, `extensionsHarmless`, is the loop at 314. `extOK` is
that walk as a function of the memory; `mintCode` is `checkMint`'s answer.
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

/-- `extensionsHarmless`, as a function of the memory, `n` rounds of fuel. -/
def extOK (s : SvmState) (data off stop : UInt64) : Nat → Bool
  | 0 => false
  | n + 1 => if off + 4 > stop then true else
      if s.readU16 (data + off) = 0 then true else
      if !(LeanAmm.harmless (s.readU16 (data + off))) then false else
      extOK s data (off + 4 + (s.readU16 (data + (off + 2))).toUInt64) stop n

theorem ext_src (s : SvmState) (data stop : UInt64) :
    ∀ (n : Nat) (off fuel : UInt64), fuel.toNat = n →
      LeanAmm.extensionsHarmless data off stop fuel s = .ok (extOK s data off stop n) s := by
  intro n
  induction n with
  | zero =>
    intro off fuel hf
    have : fuel = 0 := UInt64.toNat_inj.mp (by simpa using hf)
    subst this
    rw [LeanAmm.extensionsHarmless]; simp [extOK, Pure.pure]; rfl
  | succ k ih =>
    intro off fuel hf
    have hz : fuel ≠ 0 := by intro e; subst e; simp at hf
    rw [LeanAmm.extensionsHarmless]
    simp only [hz, dite_false, extOK]
    simp only [↓bind_apply, loadU16, rawLoadU16, andThen_ok, Pure.pure]
    by_cases h1 : off + 4 > stop
    · simp only [h1, ite_true, spure_apply]
    simp only [h1, ite_false, ↓bind_apply, andThen_ok, rawLoadU16]
    by_cases h2 : s.readU16 (data + off) = 0
    · simp only [h2, ite_true, beq_self_eq_true, spure_apply]
    simp only [h2, beq_iff_eq, ite_false, ↓bind_apply, andThen_ok]
    by_cases h3 : LeanAmm.harmless (s.readU16 (data + off)) = true
    · simp only [h3, Bool.not_true, Bool.false_eq_true, ite_false, ↓bind_apply, andThen_ok, rawLoadU16]
      exact ih _ _ (by
        have hlt := fuel.toNat_lt
        rw [UInt64.toNat_sub_of_le _ _ ((one_le_iff_ne_zero _).mpr hz)]; simp; omega)
    · have : LeanAmm.harmless (s.readU16 (data + off)) = false := by simpa using h3
      simp only [this, Bool.not_false, ite_true, spure_apply, beq_iff_eq, h2, ite_false]

theorem u16_eq_lit (t : UInt16) (k : Nat) (hk : k < 65536) : t.toUInt64 = UInt64.ofNat k ↔ t = UInt16.ofNat k := by
  constructor
  · intro h; apply UInt16.toNat_inj.mp; have := congrArg UInt64.toNat h; simp at this ⊢; omega
  · intro h; subst h; apply UInt64.toNat_inj.mp; simp; omega

theorem u16_le_lit (t : UInt16) (k : Nat) (hk : k < 65536) : t.toUInt64 ≤ UInt64.ofNat k ↔ t ≤ UInt16.ofNat k := by
  simp [UInt64.le_iff_toNat_le, UInt16.le_iff_toNat_le]; omega

theorem u16_ge_lit (t : UInt16) (k : Nat) (hk : k < 65536) : UInt64.ofNat k ≤ t.toUInt64 ↔ UInt16.ofNat k ≤ t := by
  simp [UInt64.le_iff_toNat_le, UInt16.le_iff_toNat_le]; omega

theorem u16e0 (t : UInt16) : t.toUInt64 = 0 ↔ t = 0 := u16_eq_lit t 0 (by decide)
theorem u16e3 (t : UInt16) : t.toUInt64 = 3 ↔ t = 3 := u16_eq_lit t 3 (by decide)
theorem u16e4 (t : UInt16) : t.toUInt64 = 4 ↔ t = 4 := u16_eq_lit t 4 (by decide)
theorem u16e10 (t : UInt16) : t.toUInt64 = 10 ↔ t = 10 := u16_eq_lit t 10 (by decide)
theorem u16e25 (t : UInt16) : t.toUInt64 = 25 ↔ t = 25 := u16_eq_lit t 25 (by decide)
theorem u16g18 (t : UInt16) : 18 ≤ t.toUInt64 ↔ 18 ≤ t := u16_ge_lit t 18 (by decide)
theorem u16l23 (t : UInt16) : t.toUInt64 ≤ 23 ↔ t ≤ 23 := u16_le_lit t 23 (by decide)
theorem u16lt18 (t : UInt16) : t.toUInt64 < 18 ↔ t < 18 := by
  simp [UInt64.lt_iff_toNat_lt, UInt16.lt_iff_toNat_lt]
theorem u16gt23 (t : UInt16) : 23 < t.toUInt64 ↔ 23 < t := by
  simp [UInt64.lt_iff_toNat_lt, UInt16.lt_iff_toNat_lt]

/-- The loop (314..353): the walk over the extensions at r1 from offset r2 to r3, r4 rounds of fuel. -/
theorem ext_loop (o : Out) (f : Frame) (fs : List Frame) : ∀ (n : Nat) (reg : Nat → UInt64) (env : SvmState),
    (reg 4).toNat = n → Halts is ⟨reg, 314, f :: fs, env⟩ o →
    Returns is f fs (if extOK env (reg 1) (reg 2) (reg 3) n then 1 else 0) env o := by
  intro n
  induction n with
  | zero =>
    intro reg env hr h
    have hz : reg 4 = 0 := UInt64.toNat_inj.mp (by simpa using hr)
    iterate 2 (rw [halts_iff] at h; simp [step, Src.get, jumpTaken, set_apply, alu64, hz] at h)
    simpa [extOK, set_apply] using exit_returns (by simp) h
  | succ k ih =>
    intro reg env hr h
    have hz : reg 4 ≠ 0 := by intro e; rw [e] at hr; simp at hr
    simp only [extOK]
    rw [halts_iff] at h; simp [step, Src.get, jumpTaken, set_apply, hz] at h
    have hlt := (reg 4).toNat_lt
    callee_sym 314
    all_goals first
      | (have key := ih _ env (by simp only [set_apply]; simp; omega) h
         refine Returns.congr_v ?_ key
         clear ih key h
         simp only [set_apply]; simp
         simp_all [← UInt64.not_lt, UInt64.add_comm (reg 2 + 2) (reg 1), LeanAmm.harmless, u16e0, u16e3, u16e4, u16e10, u16e25,
           u16g18, u16l23, u16lt18, u16gt23, ← UInt16.not_lt])
      | (clear ih
         refine Returns.congr_v ?_ h
         clear h
         simp only [set_apply]; simp
         simp_all [← UInt64.not_lt, LeanAmm.harmless, u16e0, u16e3, u16e4, u16e10, u16e25, u16g18, u16l23, u16lt18, u16gt23, ← UInt16.not_lt])

/-- The extension walk (314..353), as a function. -/
theorem ext_does :
    CallDoes is 314 0 (fun _ _ => True) (fun reg env v env' =>
      v = (if extOK env (reg 1) (reg 2) (reg 3) (reg 4).toNat then 1 else 0) ∧ env' = env) := by
  intro reg f fs env o _ _ h
  exact ⟨_, _, ⟨rfl, rfl⟩, ext_loop o f fs _ reg env rfl h⟩

/-- What `checkMint` answers: 0, or the error it fails with. -/
def mintCode (s : SvmState) (mint tp : UInt64) : UInt64 :=
  if !keyEq s (mint + 40) (tp + 8) then Err.illegalOwner
  else if s.readU64 (mint + 80) < 82 then Err.invalidAccountData
  else if s.readU8 (mint + 133) ≠ 1 then Err.uninitializedAccount
  else if 82 < s.readU64 (mint + 80) then
    (if s.readU64 (mint + 80) < 166 then Err.invalidAccountData
     else if s.readU8 (mint + 253) ≠ 1 then Err.invalidAccountData
     else if !extOK s (mint + 88) 166 (s.readU64 (mint + 80)) 64 then Err.invalidAccountData else 0)
  else 0

theorem checkMint_src (s : SvmState) (mint tp : UInt64) :
    LeanAmm.checkMint mint tp s =
      if mintCode s mint tp = 0 then .ok (s.readU8 (mint + 132)) s else .err (mintCode s mint tp) s := by
  unfold LeanAmm.checkMint mintCode
  have g1 : (82 ≤ s.readU64 (mint + 80)) ↔ ¬ s.readU64 (mint + 80) < 82 := UInt64.not_lt.symm
  have g2 : (166 ≤ s.readU64 (mint + 80)) ↔ ¬ s.readU64 (mint + 80) < 166 := UInt64.not_lt.symm
  by_cases h0 : keyEq s (mint + 40) (tp + 8) = true <;>
  by_cases h1 : s.readU64 (mint + 80) < 82 <;>
  by_cases h2 : s.readU8 (mint + 133) = 1 <;>
  by_cases h3 : 82 < s.readU64 (mint + 80) <;>
  by_cases h4 : s.readU64 (mint + 80) < 166 <;>
  by_cases h5 : s.readU8 (mint + 253) = 1 <;>
  by_cases h6 : extOK s (mint + 88) 166 (s.readU64 (mint + 80)) 64 = true <;>
  simp (config := { implicitDefEqProofs := false }) only [↓bind_apply, AccountView.ownerPtr, AccountView.keyPtr,
    AccountView.dataLen, AccountView.readDataU8, AccountView.dataPtr, rawLoadU8, rawLoadU64, pubkeyEq_src,
    andThen_ok, andThen_err, SolanaM.require, fail_apply, spure_apply, ABI.accOwnerOffset, ABI.accKeyOffset,
    ABI.accDataLenOffset, ABI.accDataOffset, UInt64.reduceAdd, ext_src s (mint + 88) (s.readU64 (mint + 80)) 64 166 64 rfl, h0, h1, h2, h3, h4, h5,
    h6, g1, g2, GE.ge, GT.gt, decide_eq_true_eq, beq_iff_eq, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ite_true, ite_false, not_true_eq_false, not_false_eq_true, ne_eq, Pure.pure, Err.illegalOwner,
    Err.invalidAccountData, Err.uninitializedAccount] <;> first | rfl | simp

/-- `checkMint` (354..400): the mint at r1, the token program at r2; on success it stores the mint's decimals, as a
word, at r3. -/
theorem checkMint_does :
    CallDoes is 354 2 (fun _ _ => True) (fun reg env v env' => v = mintCode env (reg 1) (reg 2) ∧
      env' = if mintCode env (reg 1) (reg 2) = 0 then env.writeU64 (reg 3) (env.readU8 (reg 1 + 132)).toUInt64
        else env) := by
  intro reg f fs env o hd _ h
  have hd' : ¬ 62 ≤ fs.length := by omega
  callee_sym 169
  obtain ⟨v, env', ⟨hv, rfl⟩, reg', e0, e6, e7, e8, e9, e10, h⟩ := pubkeyEq_does _ _ (f :: fs) env o (by simp; omega) trivial h
  simp [set_apply] at hv e6 e7
  callee_sym 314
  all_goals try (obtain ⟨w, env'', ⟨hw, rfl⟩, reg'', g0, g6, g7, g8, g9, g10, h⟩ := ext_does _ _ (f :: fs) env' o (by simp; omega) trivial h; simp [set_apply] at hw g6 g7; callee_sym 100000)
  all_goals (refine ⟨_, _, ⟨?_, ?_⟩, h⟩ <;> simp only [set_apply] at * <;> simp_all [mintCode, store, Err.illegalOwner,
    Err.invalidAccountData, Err.uninitializedAccount, ← UInt64.not_lt])

end Spec.Amm
