import AmmSpec.Amm.TransferProof
import AmmSpec.Amm.MulDiv

/-!
# What the swap reads, on two memories agreeing from the input region up

The build and the source keep their stacks at different addresses; every account field, pool word and instruction
byte the swap reads lies in the input region, where the two memories agree, so the two read the same.
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

section agree
variable {e s : SvmState}

theorem readU8_agree (h : AgreeFrom inputStart e s) {x : UInt64} (hx : inputStart.toNat ≤ x.toNat) :
    e.readU8 x = s.readU8 x := h x hx

theorem readU16_agree (h : AgreeFrom inputStart e s) {x : UInt64} (hx : inputStart.toNat ≤ x.toNat)
    (hx' : x.toNat + 2 ≤ 2 ^ 64) : e.readU16 x = s.readU16 x := by
  unfold SvmState.readU16
  rw [h x hx, h (x + 1) (by rw [UInt64.toNat_add]; simp; omega)]

theorem readU64_agree (h : AgreeFrom inputStart e s) {x : UInt64} (hx : inputStart.toNat ≤ x.toNat)
    (hx' : x.toNat + 8 ≤ 2 ^ 64) : e.readU64 x = s.readU64 x := h.read64 hx hx'

/-- An address `c` bytes into an account or region in the input region. -/
theorem inIn_add {a : UInt64} (ha : InInput a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
    inputStart.toNat ≤ (a + c).toNat ∧ (a + c).toNat + 2 ^ 20 ≤ 2 ^ 64 := by
  obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add]; omega

theorem nextAcc_agree (h : AgreeFrom inputStart e s) {c : UInt64} (hc : InInput c) : nextAcc e c = nextAcc s c := by
  unfold nextAcc
  have h0 := inIn_add hc 0 (by decide); simp only [UInt64.add_zero] at h0
  have h80 := inIn_add hc 80 (by decide)
  rw [readU8_agree h h0.1, readU64_agree h h80.1 (by omega)]

theorem keyEq_agree (h : AgreeFrom inputStart e s) {p q : UInt64}
    (hp : inputStart.toNat ≤ p.toNat ∧ p.toNat + 2 ^ 20 ≤ 2 ^ 64)
    (hq : inputStart.toNat ≤ q.toNat ∧ q.toNat + 2 ^ 20 ≤ 2 ^ 64) : keyEq e p q = keyEq s p q := by
  have t : ∀ (a : UInt64), inputStart.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 20 ≤ 2 ^ 64 → ∀ c : UInt64, c.toNat ≤ 24 →
      e.readU64 (a + c) = s.readU64 (a + c) := fun a ha c hc =>
    readU64_agree h (by rw [UInt64.toNat_add]; omega) (by rw [UInt64.toNat_add]; omega)
  have t0 : ∀ (a : UInt64), inputStart.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 20 ≤ 2 ^ 64 →
      e.readU64 a = s.readU64 a := fun a ha => by have := t a ha 0 (by decide); simpa using this
  unfold keyEq
  rw [t0 p hp, t0 q hq, t p hp 8 (by decide), t q hq 8 (by decide), t p hp 16 (by decide), t q hq 16 (by decide),
    t p hp 24 (by decide), t q hq 24 (by decide)]

theorem recorded_agree (h : AgreeFrom inputStart e s) {pool acc off : UInt64} (hp : InInput pool) (ha : InInput acc)
    (ho : off.toNat ≤ 256) : recorded e pool acc off = recorded s pool acc off := by
  unfold recorded
  apply keyEq_agree h
  · have := hp.1; have := hp.2; rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
  · exact inIn_add ha 8 (by decide)

theorem poolCheck_agree (h : AgreeFrom inputStart e s) {pool prog : UInt64} (hp : InInput pool)
    (hq : InInput prog) : poolCheck e pool prog = poolCheck s pool prog := by
  unfold poolCheck
  have h2 := inIn_add hp 2 (by decide); have h40 := inIn_add hp 40 (by decide)
  have h80 := inIn_add hp 80 (by decide); have h88 := inIn_add hp 88 (by decide)
  rw [readU8_agree h h2.1, keyEq_agree h h40 (inIn_add hq 0 (by decide) |>.imp (by simp) (by simp)),
    readU64_agree h h80.1 (by omega), readU64_agree h h88.1 (by omega)]

theorem tokenProg_agree (h : AgreeFrom inputStart e s) {acc : UInt64} (ha : InInput acc) :
    tokenProg e acc = tokenProg s acc := by
  unfold tokenProg
  have h8 := inIn_add ha 8 (by decide); have h16 := inIn_add ha 16 (by decide)
  have h24 := inIn_add ha 24 (by decide); have h32 := inIn_add ha 32 (by decide)
  rw [readU64_agree h h8.1 (by omega), readU64_agree h h16.1 (by omega), readU64_agree h h24.1 (by omega),
    readU64_agree h h32.1 (by omega)]

end agree

/-- The source's `mulDiv64`: the exact quotient, or the overflow error exactly when the divisor is 0 or the quotient
does not fit; either way only its 8 bytes of scratch below the stack pointer change. -/
theorem mulDiv64_src (a b d : UInt64) (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat)
    (hin : s.stackSp.toNat ≤ inputStart.toNat) :
    (∃ q s', Math.mulDiv64 a b d s = .ok q s' ∧ 0 < d.toNat ∧ q.toNat = a.toNat * b.toNat / d.toNat ∧
      AgreeFrom inputStart s' s ∧ s'.cpiHandler = s.cpiHandler ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 8 ∧
      s'.stackSp.toNat ≤ s.stackSp.toNat) ∨
    (∃ s', Math.mulDiv64 a b d s = .err Err.arithmeticOverflow s' ∧ (d = 0 ∨ 2 ^ 64 ≤ a.toNat * b.toNat / d.toNat) ∧
      AgreeFrom inputStart s' s ∧ s'.cpiHandler = s.cpiHandler) := by
  rw [Kit.MD.slow_eq]
  have hsp8 : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp
  unfold Kit.MD.mulDiv64
  simp only [bind_apply, SolanaM.require, stackAlloc, rawStackAlloc, rawLoadU64, UInt64.reduceAdd, UInt64.reduceAnd]
  by_cases hd : d = 0
  · right; refine ⟨s, ?_, Or.inl hd, AgreeFrom.refl _ _, rfl⟩; simp [hd, SolanaM.fail, andThen_err]
  have hd' : 0 < d.toNat := by
    have : d.toNat ≠ 0 := fun e => hd (UInt64.toNat_inj.mp (by simpa using e)); omega
  have hdne : (d != 0) = true := by simpa using hd
  simp only [hdne, ite_true, SolanaM.pure, andThen_ok]
  by_cases hab : (a == 0 || b == 0) = true
  · left
    refine ⟨0, s, by simp [hab, Pure.pure, SolanaM.pure], hd', ?_, AgreeFrom.refl _ _, rfl, by omega, Nat.le_refl _⟩
    simp at hab; rcases hab with rfl | rfl <;> simp
  simp only [hab, Bool.false_eq_true, ite_false]
  by_cases hf : a ||| b ≤ 0xFFFFFFFF
  · left
    refine ⟨a * b / d, s, by simp [hf, Pure.pure, SolanaM.pure], hd', ?_, AgreeFrom.refl _ _, rfl, by omega,
      Nat.le_refl _⟩
    have ha : a.toNat < 2 ^ 32 := by
      have := UInt64.le_iff_toNat_le.mp hf; rw [UInt64.toNat_or] at this
      have := Nat.left_le_or (n := a.toNat) (m := b.toNat); simp at *; omega
    have hb : b.toNat < 2 ^ 32 := by
      have := UInt64.le_iff_toNat_le.mp hf; rw [UInt64.toNat_or] at this
      have := Nat.right_le_or (n := a.toNat) (m := b.toNat); simp at *; omega
    have hm : a.toNat * b.toNat < 2 ^ 64 := by
      have := Nat.mul_le_mul (show a.toNat ≤ 2 ^ 32 - 1 by omega) (show b.toNat ≤ 2 ^ 32 - 1 by omega)
      simp at this; omega
    simp [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt hm]
  simp only [hf, Bool.false_eq_true, ite_false, bind_apply, rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd,
    andThen_ok, rawLoadU64]
  have fr : ∀ (t : SvmState), AgreeFrom inputStart t { s with stackSp := s.stackSp - 8 } →
      AgreeFrom inputStart t s := fun t h => h
  cases hm : Kit.MD.mulDiv128Slow a b d (s.stackSp - 8) { s with stackSp := s.stackSp - 8 } with
  | ok u s1 =>
    obtain ⟨v, rfl, hv⟩ := Kit.MD.mulDiv128Slow_ok _ _ _ _ u _ _ hd hm
    left
    refine ⟨v, ({ s with stackSp := s.stackSp - 8 } : SvmState).writeU64 (s.stackSp - 8) v,
      by simp only [hm, andThen_ok, rawLoadU64, Kit.readU64_writeU64_same], hd', hv, ?_, rfl, ?_, ?_⟩
    · exact fr _ ((AgreeFrom.refl _ _).write64_left _ (by omega))
    · simp; omega
    · simp; omega
  | err c s1 =>
    obtain ⟨hbig, rfl⟩ := Kit.MD.mulDiv128Slow_err _ _ _ _ _ _ _ hd hm
    have hc := Spec.Proofs.slow_err hm
    subst hc
    right
    exact ⟨{ s with stackSp := s.stackSp - 8 }, by simp only [hm, andThen_err], Or.inr hbig, fr _ (AgreeFrom.refl _ _),
      rfl⟩

local notation "is" => Built.lean_amm.insns

/-- A run of the swap's function ends as the source's run `r` does: the same code, returned to the caller, and a
memory agreeing with the source's from `inputStart` up. -/
def Fin (f : Frame) (o : Out) (r : SvmStep Unit) : Prop :=
  ∃ e', Returns is f [] (code r) e' o ∧ AgreeFrom inputStart e' (after r)

theorem fin_exit {pc : Nat} (hx : Built.lean_amm.insns.getD pc .bad = .exit) {rg : Nat → UInt64} {f : Frame} {o : Out} {e' : SvmState}
    {r : SvmStep Unit} (h : Halts is ⟨rg, pc, [f], e'⟩ o) (h0 : rg 0 = code r)
    (hag : AgreeFrom inputStart e' (after r)) : Fin f o r :=
  ⟨e', Returns.congr_v h0.symm (exit_returns hx h), hag⟩

theorem _root_.Spec.AgreeFrom.write8_left {lo : UInt64} {a b : SvmState} (h : AgreeFrom lo a b) {p : UInt64} (v : UInt8)
    (hp : p.toNat < lo.toNat) : AgreeFrom lo (a.writeU8 p v) b := by
  intro x hx
  simp only [SvmState.writeU8]
  have : (x == p) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; intro e; subst e; omega
  simp only [this]; exact h x hx

theorem _root_.Spec.AgreeFrom.write32_left {lo : UInt64} {a b : SvmState} (h : AgreeFrom lo a b) {p : UInt64} (v : UInt32)
    (hp : p.toNat + 4 ≤ lo.toNat) : AgreeFrom lo (a.writeU32 p v) b := by
  have := lo.toNat_lt
  unfold SvmState.writeU32 SvmState.writeU16
  have t : ∀ k : UInt64, k.toNat < 4 → (p + k).toNat = p.toNat + k.toNat := fun k hk => by
    rw [UInt64.toNat_add]; omega
  refine (((h.write8_left _ (by omega)).write8_left _ ?_).write8_left _ ?_).write8_left _ ?_
  · rw [t 1 (by decide)]; simp; omega
  · rw [t 2 (by decide)]; simp; omega
  · have := t 3 (by decide); simp only [UInt64.add_assoc]; rw [show (2 : UInt64) + 1 = 3 from rfl, this]; simp; omega

/-- A chain of stack writes below the input region, over a memory agreeing with `t`. -/
macro "agree_tac " hag:term : tactic => `(tactic| ((repeat (first
  | ((with_reducible refine AgreeFrom.write64_left ?_ _ ?_); rotate_left; decide)
  | ((with_reducible refine AgreeFrom.write32_left ?_ _ ?_); rotate_left; decide)
  | ((with_reducible refine AgreeFrom.write8_left ?_ _ ?_); rotate_left; decide))); exact $hag))

@[simp] theorem toU64_eq_nine (x : UInt8) : x.toUInt64 = 9 ↔ x = 9 := by
  have := u8_toUInt64_eq x 9 (by decide); simpa using this

/-! Reads of the input region pass through the build's stack writes. -/
section push
variable {e : SvmState} {p : UInt64}

theorem ag64 (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) : AgreeFrom inputStart (e.writeU64 p v) e :=
  (AgreeFrom.refl _ e).write64_left v hp
theorem ag32 (hp : p.toNat + 4 ≤ inputStart.toNat) (v : UInt32) : AgreeFrom inputStart (e.writeU32 p v) e :=
  (AgreeFrom.refl _ e).write32_left v hp
theorem ag8 (hp : p.toNat + 1 ≤ inputStart.toNat) (v : UInt8) : AgreeFrom inputStart (e.writeU8 p v) e :=
  (AgreeFrom.refl _ e).write8_left v (by omega)

theorem rd8_w64 {c : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) (hc : InInput c) (k : UInt64)
    (hk : k.toNat ≤ 2 ^ 20) : (e.writeU64 p v).readU8 (c + k) = e.readU8 (c + k) :=
  readU8_agree (ag64 hp v) (inIn_add hc k hk).1
theorem rd8_w8 {c : UInt64} (hp : p.toNat + 1 ≤ inputStart.toNat) (v : UInt8) (hc : InInput c) (k : UInt64)
    (hk : k.toNat ≤ 2 ^ 20) : (e.writeU8 p v).readU8 (c + k) = e.readU8 (c + k) :=
  readU8_agree (ag8 hp v) (inIn_add hc k hk).1
theorem rd8_w32 {c : UInt64} (hp : p.toNat + 4 ≤ inputStart.toNat) (v : UInt32) (hc : InInput c) (k : UInt64)
    (hk : k.toNat ≤ 2 ^ 20) : (e.writeU32 p v).readU8 (c + k) = e.readU8 (c + k) :=
  readU8_agree (ag32 hp v) (inIn_add hc k hk).1
theorem rd8_w64' {c : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) (hc : InInput c) :
    (e.writeU64 p v).readU8 c = e.readU8 c := readU8_agree (ag64 hp v) hc.1
theorem rd16_w64 {c : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) (hc : InInput c) (k : UInt64)
    (hk : k.toNat ≤ 2 ^ 20) : (e.writeU64 p v).readU16 (c + k) = e.readU16 (c + k) :=
  readU16_agree (ag64 hp v) (inIn_add hc k hk).1 (by have := inIn_add hc k hk; omega)
theorem rd64_w64 {c : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) (hc : InInput c) (k : UInt64)
    (hk : k.toNat ≤ 2 ^ 20) : (e.writeU64 p v).readU64 (c + k) = e.readU64 (c + k) :=
  readU64_agree (ag64 hp v) (inIn_add hc k hk).1 (by have := inIn_add hc k hk; omega)
theorem nextAcc_w64 {c : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) (hc : InInput c) :
    nextAcc (e.writeU64 p v) c = nextAcc e c := nextAcc_agree (ag64 hp v) hc
theorem recorded_w64 {pool acc off : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) (hpl : InInput pool)
    (ha : InInput acc) (ho : off.toNat ≤ 256) :
    recorded (e.writeU64 p v) pool acc off = recorded e pool acc off := recorded_agree (ag64 hp v) hpl ha ho
theorem poolCheck_w64 {pool prog : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) (hpl : InInput pool)
    (hq : InInput prog) : poolCheck (e.writeU64 p v) pool prog = poolCheck e pool prog :=
  poolCheck_agree (ag64 hp v) hpl hq
theorem tokenProg_w64 {acc : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) (ha : InInput acc) :
    tokenProg (e.writeU64 p v) acc = tokenProg e acc := tokenProg_agree (ag64 hp v) ha

theorem inIn_add2 {a : UInt64} (ha : InInput a) (c d : UInt64) (hc : c.toNat ≤ 2 ^ 19) (hd : d.toNat ≤ 2 ^ 19) :
    inputStart.toNat ≤ (a + c + d).toNat ∧ (a + c + d).toNat + 2 ^ 20 ≤ 2 ^ 64 := by
  obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add, UInt64.toNat_add]; omega
theorem rd8_w64x {c : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) (hc : InInput c) (k j : UInt64)
    (hk : k.toNat ≤ 2 ^ 19) (hj : j.toNat ≤ 2 ^ 19) : (e.writeU64 p v).readU8 (c + k + j) = e.readU8 (c + k + j) :=
  readU8_agree (ag64 hp v) (inIn_add2 hc k j hk hj).1
theorem rd16_w64x {c : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) (hc : InInput c) (k j : UInt64)
    (hk : k.toNat ≤ 2 ^ 19) (hj : j.toNat ≤ 2 ^ 19) : (e.writeU64 p v).readU16 (c + k + j) = e.readU16 (c + k + j) :=
  readU16_agree (ag64 hp v) (inIn_add2 hc k j hk hj).1 (by have := inIn_add2 hc k j hk hj; omega)
theorem rd64_w64x {c : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) (hc : InInput c) (k j : UInt64)
    (hk : k.toNat ≤ 2 ^ 19) (hj : j.toNat ≤ 2 ^ 19) : (e.writeU64 p v).readU64 (c + k + j) = e.readU64 (c + k + j) :=
  readU64_agree (ag64 hp v) (inIn_add2 hc k j hk hj).1 (by have := inIn_add2 hc k j hk hj; omega)

end push

theorem ite_toNat_le {c : Prop} [Decidable c] {a b : UInt64} {n : Nat} (ha : a.toNat ≤ n) (hb : b.toNat ≤ n) :
    (if c then a else b).toNat ≤ n := by split <;> assumption

theorem u64_le_zero (x : UInt64) : x ≤ 0 ↔ x = 0 := by
  constructor
  · intro h; apply UInt64.toNat_inj.mp; have := UInt64.le_iff_toNat_le.mp h; simp at this ⊢; omega
  · intro h; subst h; exact UInt64.le_refl _

/-- Slots of the build's frame, read back through later writes (literal addresses). -/
theorem rdlit64 (s : SvmState) (a b v : UInt64) (h : a + 8 ≤ b ∨ b + 8 ≤ a) (ha : a ≤ 0xFFFFFFFFFFFFFFF7)
    (hb : b ≤ 0xFFFFFFFFFFFFFFF7) : (s.writeU64 a v).readU64 b = s.readU64 b := Kit.readU64_writeU64_disjoint s a b v h ha hb
theorem rdlit8 (s : SvmState) (a b : UInt64) (v : UInt8) (h : a < b ∨ b + 8 ≤ a) (hb : b ≤ 0xFFFFFFFFFFFFFFF7) :
    (s.writeU8 a v).readU64 b = s.readU64 b := Kit.readU64_writeU8_outside s a b v h hb
theorem rdlit32 (s : SvmState) (a b : UInt64) (v : UInt32) (h : a + 4 ≤ b ∨ b + 8 ≤ a) (ha : a ≤ 0xFFFFFFFFFFFFFFFB)
    (hb : b ≤ 0xFFFFFFFFFFFFFFF7) : (s.writeU32 a v).readU64 b = s.readU64 b :=
  Kit.readU64_writeU32_outside s a b v h ha hb

set_option hygiene false in
/-- One instruction of the build, its memory reads simplified. -/
macro "bstep" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (rw [halts_iff] at h; simp (disch := first | decide | assumption | (apply ite_toNat_le <;> decide))
  [step, set_apply, Src.get, alu64, load, store, jumpTaken, set_set_same, Kit.readU64_writeU64_same, rdlit64, rdlit8,
    rdlit32, rd8_w64, rd8_w64', rd8_w8, rd8_w32, rd16_w64, rd64_w64, rd8_w64x, rd16_w64x, rd64_w64x, u64_le_zero,
    u8_gt_one, u16_le_1000, ite_one_zero_ne, Err.invalidArgument, Err.invalidInstructionData,
    Err.invalidAccountData, Err.insufficientFunds, Err.incorrectProgramId, Err.missingRequiredSignature,
    Err.uninitializedAccount, Err.illegalOwner, Err.arithmeticOverflow, $ts,*] at h))

theorem u8_bne (a b : UInt8) : (a != b) = !decide (a = b) := by
  by_cases h : a = b <;> simp [h, bne]

theorem fail_apply {α : Type} (c : UInt64) (s : SvmState) : (SolanaM.fail c : SolanaM α) s = .err c s := rfl
theorem spure_apply {α : Type} (a : α) (s : SvmState) : SolanaM.pure a s = .ok a s := rfl

/-- The source, run to its next step. -/
macro "sstep" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp (config := { implicitDefEqProofs := false }) only
  [↓bind_apply, andThen_ok, andThen_err, SolanaM.require, SolanaM.pure, SolanaM.fail, Pure.pure, ite_true, ite_false,
    Bool.false_eq_true, decide_eq_true_eq, rawLoadU8, rawLoadU16, rawLoadU64, beq_iff_eq, ABI.nonDupMarker, fail_apply,
    spure_apply, u8_bne, Bool.not_eq_true', decide_eq_false_iff_not, not_true_eq_false, not_false_eq_true, decide_false, decide_true, Bool.and_false, Bool.and_true,
    Bool.false_and, Bool.true_and,
    loadU8, loadU16, loadU64, AccountView.dataPtr, ABI.accDataOffset, LeanAmm.offMintA, LeanAmm.offMintB,
    LeanAmm.offVaultA, LeanAmm.offVaultB, LeanAmm.offResA, LeanAmm.offResB, LeanAmm.offDecA, LeanAmm.offDecB, LeanAmm.offFee,
    LeanAmm.offBump, LeanAmm.offVirtA, LeanAmm.offVirtB, LeanAmm.offAuth, $ts,*])

/-- `sstep`, at a hypothesis. -/
macro "sstep_at " x:ident : tactic => `(tactic| simp (config := { implicitDefEqProofs := false }) only
  [↓bind_apply, andThen_ok, andThen_err, SolanaM.require, SolanaM.pure, SolanaM.fail, Pure.pure, ite_true, ite_false,
    Bool.false_eq_true, decide_eq_true_eq, rawLoadU8, rawLoadU16, rawLoadU64, beq_iff_eq, ABI.nonDupMarker, fail_apply,
    spure_apply, u8_bne, Bool.not_eq_true', decide_eq_false_iff_not, not_true_eq_false, not_false_eq_true, decide_false, decide_true, Bool.and_false, Bool.and_true,
    Bool.false_and, Bool.true_and,
    loadU8, loadU16, loadU64, AccountView.dataPtr, ABI.accDataOffset, LeanAmm.offMintA, LeanAmm.offMintB,
    LeanAmm.offVaultA, LeanAmm.offVaultB, LeanAmm.offResA, LeanAmm.offResB, LeanAmm.offDecA, LeanAmm.offDecB, LeanAmm.offFee,
    LeanAmm.offBump, LeanAmm.offVirtA, LeanAmm.offVirtB, LeanAmm.offAuth] at $x:ident)

/-- The build's two-way selection of a constant: `r := cond ? B : A` (a jump over one move, a jump past the other). -/
theorem sel2 {pc d r : Nat} {op A B : UInt64} {reg : Nat → UInt64} {fs : List Frame} {env : SvmState} {o : Out}
    (h0 : Built.lean_amm.insns.getD pc .bad = .jmp true op d (.imm 0) (pc + 3))
    (h1 : Built.lean_amm.insns.getD (pc + 1) .bad = .alu true 0xb0 r (.imm A))
    (h2 : Built.lean_amm.insns.getD (pc + 2) .bad = .ja (pc + 4))
    (h3 : Built.lean_amm.insns.getD (pc + 3) .bad = .alu true 0xb0 r (.imm B))
    (h : Halts is ⟨reg, pc, fs, env⟩ o) :
    Halts is ⟨set reg r (if jumpTaken op (reg d) 0 then B else A), pc + 4, fs, env⟩ o := by
  rw [halts_iff] at h; simp [step, h0, Src.get] at h
  by_cases hj : jumpTaken op (reg d) 0 = true
  · simp only [hj, ite_true] at h ⊢
    rw [halts_iff] at h; simp [step, h3, Src.get, alu64] at h
    exact h
  · simp only [hj, Bool.false_eq_true, ite_false] at h ⊢
    rw [halts_iff] at h; simp [step, h1, Src.get, alu64] at h
    rw [halts_iff] at h; simp [step, h2] at h
    exact h

/-- The swap's `aToB` flag in r7: 1 when r8 is 0, else 0. -/
theorem sel1 {pc : Nat} {reg : Nat → UInt64} {fs : List Frame} {env : SvmState} {o : Out}
    (h0 : Built.lean_amm.insns.getD pc .bad = .alu true 0xb0 5 (.imm 0))
    (h1 : Built.lean_amm.insns.getD (pc + 1) .bad = .alu true 0xb0 7 (.imm 1))
    (h2 : Built.lean_amm.insns.getD (pc + 2) .bad = .jmp true 0x10 8 (.reg 5) (pc + 4))
    (h3 : Built.lean_amm.insns.getD (pc + 3) .bad = .alu true 0xb0 7 (.imm 0))
    (h : Halts is ⟨reg, pc, fs, env⟩ o) :
    Halts is ⟨set (set reg 5 0) 7 (if reg 8 = 0 then 1 else 0), pc + 4, fs, env⟩ o := by
  rw [halts_iff] at h; simp [step, h0, Src.get, alu64] at h
  rw [halts_iff] at h; simp [step, h1, Src.get, alu64] at h
  rw [halts_iff] at h; simp [step, h2, Src.get, jumpTaken, set_apply] at h
  by_cases hj : reg 8 = 0
  · simp only [hj, ite_true] at h ⊢
    exact h
  · simp only [hj, ite_false] at h ⊢
    rw [halts_iff] at h; simp [step, h3, Src.get, alu64] at h
    have e : set (set (set reg 5 0) 7 1) 7 0 = set (set reg 5 0) 7 0 := set_set_same _ _ _ _
    rw [e] at h; exact h

theorem u8_gt_one (x : UInt8) : x.toUInt64 > 1 ↔ 1 < x := by
  simp [UInt64.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt]

theorem u16_le_1000 (x : UInt16) : x.toUInt64 ≤ 1000 ↔ x ≤ 1000 := by
  simp [UInt64.le_iff_toNat_le, UInt16.le_iff_toNat_le]

theorem ite_one_zero_ne (c : Prop) [Decidable c] : ((if c then (1 : UInt64) else 0) != 0) = decide c := by
  by_cases h : c <;> simp [h]

theorem below_rd {m env : SvmState} {p : UInt64} (hb : Below m env p) (A : UInt64) (hA : A.toNat + 8 ≤ p.toNat)
    (hp : p.toNat + 8 < 2 ^ 64) : m.readU64 A = env.readU64 A :=
  Kit.readU64_congr fun k hk => hb.2 _ (fun j hj e => by
    have hk' := UInt64.lt_iff_toNat_lt.mp hk; simp at hk'
    have := congrArg UInt64.toNat e
    rw [UInt64.toNat_add, UInt64.toNat_add] at this; omega)

theorem below_agree {m env : SvmState} {p : UInt64} (hb : Below m env p) (hp : p.toNat + 8 ≤ inputStart.toNat) :
    AgreeFrom inputStart m env := fun x hx => hb.2 x (fun j hj e => by
      have := congrArg UInt64.toNat e; rw [UInt64.toNat_add] at this
      have := inputStart.toNat_lt; omega)

theorem below_cpi {m env : SvmState} {p : UInt64} (hb : Below m env p) : m.cpiHandler = env.cpiHandler := by
  rw [← hb.1]

theorem len_agree {t s : SvmState} (h : AgreeFrom inputStart t s) {a : UInt64} (ha : InInput a) {M : Nat}
    (hl : (s.readU64 (a + 80)).toNat ≤ M) : (t.readU64 (a + 80)).toNat ≤ M := by
  rw [readU64_agree h (inIn_add ha 80 (by decide)).1 (by have := inIn_add ha 80 (by decide); omega)]; exact hl

theorem runEntry_fin (m : SolanaM Unit) (s : SvmState) (f : Frame) (o : Out) :
    (∃ e', Returns is f [] (m.runEntry s).1 e' o ∧ AgreeFrom inputStart e' (m.runEntry s).2) ↔ Fin f o (m s) := by
  unfold Fin SolanaM.runEntry; cases m s <;> rfl


/-! ## The signer seeds of the swap's signed transfer -/

/-- Signer seeds laid out as lean-svm's `tokenTransferCheckedSigned` lays them out from `b`: one signer at `b + 88`, its
three seeds at `b + 40` (a 4-byte tag at `b + 32`, a 32-byte key, a bump byte at `b + 36`). -/
theorem seedView_layout {M : UInt64 → UInt8} {b key : UInt64} {t0 t1 t2 t3 bp : UInt8}
    (h1 : memReadU64 M (b + 88) = b + 40) (h2 : memReadU64 M (b + 96) = 3)
    (h3 : memReadU64 M (b + 40) = b + 32) (h4 : memReadU64 M (b + 48) = 4)
    (h5 : memReadU64 M (b + 56) = key) (h6 : memReadU64 M (b + 64) = 32)
    (h7 : memReadU64 M (b + 72) = b + 36) (h8 : memReadU64 M (b + 80) = 1)
    (m0 : M (b + 32) = t0) (m1 : M (b + 33) = t1) (m2 : M (b + 34) = t2) (m3 : M (b + 35) = t3)
    (m4 : M (b + 36) = bp) :
    seedView M (b + 88) 1 = [[[t0, t1, t2, t3], bytesAt M key 32, [bp]]] := by
  have r1 : List.range (UInt64.toNat 1) = [0] := rfl
  have r3 : List.range (UInt64.toNat 3) = [0, 1, 2] := rfl
  have r4 : List.range (UInt64.toNat 4) = [0, 1, 2, 3] := rfl
  have r1' : List.range (UInt64.toNat 1) = [0] := rfl
  have u32 : UInt64.toNat 32 = 32 := rfl
  have n0 : Nat.toUInt64 0 = 0 := rfl
  have n1 : Nat.toUInt64 1 = 1 := rfl
  have n2 : Nat.toUInt64 2 = 2 := rfl
  have n3 : Nat.toUInt64 3 = 3 := rfl
  unfold seedView
  simp only [r1, List.map_cons, List.map_nil, n0, UInt64.reduceMul, UInt64.add_zero, UInt64.add_assoc,
    UInt64.reduceAdd, h1, h2, r3, n1, n2]
  simp only [h3, h4, h5, h6, h7, h8, u32]
  unfold bytesAt
  simp only [r4, r1', List.map_cons, List.map_nil, n0, n1, n2, n3, UInt64.add_zero, UInt64.add_assoc, UInt64.reduceAdd,
    m0, m1, m2, m3, m4]

theorem memReadU64_congr {m' M : UInt64 → UInt8} {a : UInt64} (h : ∀ k : UInt64, k < 8 → m' (a + k) = M (a + k)) :
    memReadU64 m' a = memReadU64 M a :=
  Kit.readU64_congr (s := { mem := M }) (s' := { mem := m' }) h

theorem seedsOutside_layout {M : UInt64 → UInt8} {b key lo hi : UInt64} {t0 t1 t2 t3 bp : UInt8}
    (h1 : memReadU64 M (b + 88) = b + 40) (h2 : memReadU64 M (b + 96) = 3)
    (h3 : memReadU64 M (b + 40) = b + 32) (h4 : memReadU64 M (b + 48) = 4)
    (h5 : memReadU64 M (b + 56) = key) (h6 : memReadU64 M (b + 64) = 32)
    (h7 : memReadU64 M (b + 72) = b + 36) (h8 : memReadU64 M (b + 80) = 1)
    (m0 : M (b + 32) = t0) (m1 : M (b + 33) = t1) (m2 : M (b + 34) = t2) (m3 : M (b + 35) = t3)
    (m4 : M (b + 36) = bp) (hb : b.toNat + 104 < 2 ^ 64) (hk : key.toNat + 32 < 2 ^ 64)
    (hbo : b.toNat + 104 ≤ lo.toNat ∨ hi.toNat ≤ b.toNat + 32)
    (hko : key.toNat + 32 ≤ lo.toNat ∨ hi.toNat ≤ key.toNat) :
    SeedsOutside M (b + 88) lo hi := by
  intro m' hm
  have hbk : ∀ c : UInt64, 32 ≤ c.toNat → c.toNat < 104 → m' (b + c) = M (b + c) := fun c h1 h2 =>
    hm _ (by rw [UInt64.toNat_add]; omega)
  have rd : ∀ c : UInt64, 32 ≤ c.toNat → c.toNat + 8 ≤ 104 → memReadU64 m' (b + c) = memReadU64 M (b + c) :=
    fun c h1 h2 => memReadU64_congr fun k hk => by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
      rw [UInt64.add_assoc]; exact hbk _ (by rw [UInt64.toNat_add]; omega) (by rw [UInt64.toNat_add]; omega)
  rw [seedView_layout h1 h2 h3 h4 h5 h6 h7 h8 m0 m1 m2 m3 m4,
    seedView_layout (M := m') (by rw [rd 88 (by decide) (by decide), h1]) (by rw [rd 96 (by decide) (by decide), h2])
      (by rw [rd 40 (by decide) (by decide), h3]) (by rw [rd 48 (by decide) (by decide), h4])
      (by rw [rd 56 (by decide) (by decide), h5]) (by rw [rd 64 (by decide) (by decide), h6])
      (by rw [rd 72 (by decide) (by decide), h7]) (by rw [rd 80 (by decide) (by decide), h8])
      (by rw [hbk 32 (by decide) (by decide), m0]) (by rw [hbk 33 (by decide) (by decide), m1])
      (by rw [hbk 34 (by decide) (by decide), m2]) (by rw [hbk 35 (by decide) (by decide), m3])
      (by rw [hbk 36 (by decide) (by decide), m4])]
  congr 3
  unfold bytesAt
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  exact hm _ (by rw [UInt64.toNat_add]; simp; omega)

/-! ## The source's transfers -/

theorem ttc_src (tp src mint dst auth amt : UInt64) (dec : UInt8) (t : SvmState) :
    CPI.tokenTransferChecked tp src mint dst auth amt dec t =
      Kit.cpiExecTC tp (t.stackSp - 32) amt dec 0
        ((((({ t with stackSp := t.stackSp - 32 } : SvmState).writeU64 (t.stackSp - 32 + 0) src).writeU64
          (t.stackSp - 32 + 8) mint).writeU64 (t.stackSp - 32 + 16) dst).writeU64 (t.stackSp - 32 + 24) auth) := by
  rw [Kit.tokenTransferChecked_eq]
  simp (config := { implicitDefEqProofs := false }) only [↓bind_apply, stackAlloc, rawStackAlloc, storeU64,
    rawStoreU64, andThen_ok, UInt64.reduceAdd, UInt64.reduceAnd]

theorem ttcs_src (tp src mint dst pda amt : UInt64) (dec : UInt8) (tag : UInt32) (key : UInt64) (bump : UInt8)
    (t : SvmState) :
    CPI.tokenTransferCheckedSigned tp src mint dst pda amt dec tag key bump t =
      Kit.cpiExecTC tp (t.stackSp - 104) amt dec (t.stackSp - 104 + 88)
        ((((((((((((((({ t with stackSp := t.stackSp - 104 } : SvmState).writeU64 (t.stackSp - 104 + 0) src).writeU64
          (t.stackSp - 104 + 8) mint).writeU64 (t.stackSp - 104 + 16) dst).writeU64 (t.stackSp - 104 + 24) pda).writeU32
          (t.stackSp - 104 + 32 + 0) tag).writeU8 (t.stackSp - 104 + 32 + 4) bump).writeU64
          (t.stackSp - 104 + 40 + 0) (t.stackSp - 104 + 32)).writeU64 (t.stackSp - 104 + 40 + 8) 4).writeU64
          (t.stackSp - 104 + 40 + 16) key).writeU64 (t.stackSp - 104 + 40 + 24) 32).writeU64 (t.stackSp - 104 + 40 + 32)
          (t.stackSp - 104 + 32 + 4)).writeU64 (t.stackSp - 104 + 40 + 40) 1).writeU64 (t.stackSp - 104 + 88 + 0)
          (t.stackSp - 104 + 40)).writeU64 (t.stackSp - 104 + 88 + 8) 3) := by
  rw [Kit.tokenTransferCheckedSigned_eq]
  simp (config := { implicitDefEqProofs := false }) only [↓bind_apply, stackAlloc, rawStackAlloc, storeU64, storeU32,
    storeU8, rawStoreU64, rawStoreU32, rawStoreU8, andThen_ok, UInt64.reduceAdd, UInt64.reduceAnd]

set_option maxRecDepth 20000 in
theorem tcBuf_stackSp (m : SvmState) (b tp src mint dst auth amt : UInt64) (dec : UInt8) :
    (tcBuf m b tp src mint dst auth amt dec).stackSp = m.stackSp := rfl

theorem sysInvoke_ok (a b c d e : UInt64) (s : SvmState) : ∃ rc t, sysInvokeSignedC a b c d e s = .ok rc t := by
  unfold sysInvokeSignedC
  split
  · exact ⟨_, _, rfl⟩
  · dsimp only; split <;> exact ⟨_, _, rfl⟩

/-- The source's `cpiExecTC` ends in success, or in its invocation's nonzero code; either way its handler is the
state's own and its stack pointer 344 below. -/
theorem cpiExecTC_cases (tp accs amt : UInt64) (dec : UInt8) (sig : UInt64) (s : SvmState) :
    ((Kit.cpiExecTC tp accs amt dec sig s = .ok () (after (Kit.cpiExecTC tp accs amt dec sig s)) ∧
        code (Kit.cpiExecTC tp accs amt dec sig s) = 0) ∨
      (Kit.cpiExecTC tp accs amt dec sig s =
          .err (code (Kit.cpiExecTC tp accs amt dec sig s)) (after (Kit.cpiExecTC tp accs amt dec sig s)) ∧
        code (Kit.cpiExecTC tp accs amt dec sig s) ≠ 0)) ∧
    (after (Kit.cpiExecTC tp accs amt dec sig s)).cpiHandler = s.cpiHandler ∧
    (after (Kit.cpiExecTC tp accs amt dec sig s)).stackSp = s.stackSp - 344 := by
  rw [cpiExecTC_eq]
  obtain ⟨rc, t, hI⟩ := sysInvoke_ok (s.stackSp - 344) (s.stackSp - 344 + 104) 4 sig (if (sig == 0) = true then 0 else 1)
    (tcBuf { s with stackSp := s.stackSp - 344 } (s.stackSp - 344) tp (s.readU64 accs) (s.readU64 (accs + 8))
      (s.readU64 (accs + 16)) (s.readU64 (accs + 24)) amt dec)
  obtain ⟨e1, e2⟩ := Kit.sysInvokeSignedC_fields hI
  rw [tcBuf_cpiHandler] at e2
  have e1' : t.stackSp = s.stackSp - 344 := by rw [e1, tcBuf_stackSp]
  rw [hI]
  simp only [andThen_ok, SolanaM.require]
  by_cases h0 : rc = 0
  · subst h0; simp only [beq_self_eq_true, ite_true, SolanaM.pure, after, code, true_and, e2, e1']; simp
  · have : (rc == 0) = false := by simpa using h0
    simp only [this, Bool.false_eq_true, ite_false, SolanaM.fail, after, code, e2, e1', and_true]
    simp [h0]

theorem lt4_cases {x : UInt64} (h : x < 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have := UInt64.lt_iff_toNat_lt.mp h; simp at this
  rcases (by omega : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3) with h | h | h | h <;>
  simp [← UInt64.toNat_inj, h]

/-- A slot below a callee's frame, read after the call (the callee keeps the caller's stack). -/
theorem fr_rd {m' m : SvmState} {T : Nat} (hfr : ∀ x : UInt64, x.toNat + 384 < T → m'.mem x = m.mem x)
    (A : UInt64) (hA : A.toNat + 8 + 384 ≤ T) : m'.readU64 A = m.readU64 A :=
  Kit.readU64_congr fun k hk => hfr _ (by
    have := UInt64.lt_iff_toNat_lt.mp hk; simp at this; rw [UInt64.toNat_add]; omega)

/-- A slot read after a store into the pool's data. -/
theorem rd_w64_in {e : SvmState} {c v : UInt64} (hc : InInput c) (k j : UInt64) (hk : k.toNat ≤ 2 ^ 19)
    (hj : j.toNat ≤ 2 ^ 19) (A : UInt64) (hA : A.toNat + 8 ≤ inputStart.toNat) :
    (e.writeU64 (c + k + j) v).readU64 A = e.readU64 A := by
  have := inIn_add2 hc k j hk hj
  have hin := inputStart.toNat_lt
  exact Kit.readU64_writeU64_disjoint _ _ _ _
    (Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega)))
    (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))
    (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))

/-! ## Accounts apart

The accounts lie one after another: each starts at least its data and 10336 bytes after the one before it, so a
called program writing back into one (its fields from `+ 40`, its data up to 10240 bytes beyond its length) does not
touch another's length. -/

/-- `y` lies past `x`'s fields, data and the 10240 bytes its data may grow by. -/
def Gap (s : SvmState) (x y : UInt64) : Prop := x.toNat + (s.readU64 (x + 80)).toNat + 10336 ≤ y.toNat

theorem and_mask8 (n : Nat) (hn : n < 2 ^ 64) : n &&& (2 ^ 64 - 8) = n / 2 ^ 3 * 2 ^ 3 := by
  have h1 : (2 ^ 64 - 8 : Nat) = (2 ^ 61 - 1) * 2 ^ 3 := by decide
  rw [h1]
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_mul_two_pow,
    Nat.testBit_div_two_pow]
  by_cases h : 3 ≤ j
  · simp only [h, decide_true, Bool.true_and, Nat.sub_add_cancel h]
    by_cases hj : j - 3 < 61
    · simp [hj]
    · simp only [hj, decide_false, Bool.and_false]
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))]
  · simp [h]

theorem gap_of_next {s : SvmState} {x : UInt64} (hx : InInput x) (hd : s.readU8 x = 255)
    (hl : (s.readU64 (x + 80)).toNat ≤ 10485760) : Gap s x (nextAcc s x) := by
  unfold Gap nextAcc
  simp only [hd, ite_true]
  generalize s.readU64 (x + 80) = L at *
  obtain ⟨h1, h2⟩ := hx
  have hL : (L + 10343).toNat = L.toNat + 10343 := by rw [UInt64.toNat_add]; simp; omega
  have hm : ((L + 10343) &&& 0xFFFFFFFFFFFFFFF8).toNat = (L.toNat + 10343) / 2 ^ 3 * 2 ^ 3 := by
    rw [UInt64.toNat_and, hL, show (0xFFFFFFFFFFFFFFF8 : UInt64).toNat = 2 ^ 64 - 8 by decide]
    exact and_mask8 _ (by omega)
  rw [UInt64.toNat_add, hm]
  have := Nat.div_mul_le_self (L.toNat + 10343) (2 ^ 3)
  have := Nat.lt_div_mul_add (a := L.toNat + 10343) (b := 2 ^ 3) (by decide)
  omega

theorem gap_agree {t s : SvmState} (h : AgreeFrom inputStart t s) {x y : UInt64} (hx : InInput x) (hg : Gap s x y) :
    Gap t x y := by
  unfold Gap at *
  rw [readU64_agree h (inIn_add hx 80 (by decide)).1 (by have := inIn_add hx 80 (by decide); omega)]; exact hg

/-- Gaps add up along the walk. -/
theorem Gap.trans {s : SvmState} {x y z : UInt64} (h1 : Gap s x y) (h2 : Gap s y z) : Gap s x z := by
  unfold Gap at *; omega

/-- `a` lies outside what a called program may write back into the account at `x`. -/
def Away (S : SvmState) (a x : UInt64) : Prop :=
  a.toNat < x.toNat + 40 ∨ x.toNat + 88 + (S.readU64 (x + 80)).toNat + 10240 ≤ a.toNat

theorem not_in_range {x L : UInt64} {n : Nat} (h : (x.toNat < L.toNat ∧ L.toNat + n ≤ 2 ^ 64) ∨ L.toNat + n ≤ x.toNat) :
    ¬ (x - L).toNat < n := by
  rw [UInt64.toNat_sub]; have := x.toNat_lt; have := L.toNat_lt; omega

theorem accountWritable_away {p : UInt64 → UInt8} {i : CpiAccountInfo} {acc x : UInt64} (hacc : InInput acc)
    (hl : i.lamportsPtr = acc + 72) (ho : i.ownerPtr = acc + 40) (hdp : i.dataPtr = acc + 88)
    (hdl : i.dataLen.toNat ≤ 10485760)
    (hx1 : x.toNat < acc.toNat + 40 ∨ acc.toNat + 88 + i.dataLen.toNat + 10240 ≤ x.toNat)
    (hxi : i.infoPtr.toNat + 24 ≤ x.toNat) :
    cpiAccountWritable p i x = false := by
  obtain ⟨h1, h2⟩ := hacc
  have t : ∀ c : UInt64, c.toNat ≤ 88 → (acc + c).toNat = acc.toNat + c.toNat := fun c hc => by
    rw [UInt64.toNat_add]; omega
  have hi16 : (i.infoPtr + 16).toNat = i.infoPtr.toNat + 16 := by
    rw [UInt64.toNat_add]; have := x.toNat_lt; simp; omega
  unfold cpiAccountWritable
  split
  · rfl
  · rw [hl, ho, hdp]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]
    have q72 := t 72 (by decide); have q40 := t 40 (by decide); have q88 := t 88 (by decide)
    have q80 : (acc + 72 + 8).toNat = acc.toNat + 80 := by rw [UInt64.toNat_add, q72]; simp; omega
    simp only [UInt64.reduceToNat] at q72 q40 q88
    refine ⟨⟨⟨⟨not_in_range (by simp; omega), not_in_range (by simp; omega)⟩,
      not_in_range (by simp; omega)⟩, not_in_range (by simp; omega)⟩, ?_⟩
    apply not_in_range
    split
    · split
      · rename_i h3 h4
        have := UInt64.le_iff_toNat_le.mp h4; rw [UInt64.toNat_add] at this; simp at this; omega
      · rw [UInt64.toNat_add]; simp; omega
    · omega

/-- A source `cpiExecTC` changes nothing in the input region outside what the called program may write back into its
four accounts. -/
theorem cpiExecTC_keep (tp accs amt sig : UInt64) (dec : UInt8) (S : SvmState) (a : UInt64)
    (hsp : 1024 ≤ S.stackSp.toNat) (hsp' : S.stackSp.toNat ≤ inputStart.toNat) (ha : inputStart.toNat ≤ a.toNat)
    (hacc : ∀ k : UInt64, k < 4 → InInput (S.readU64 (accs + 8 * k)) ∧
      (S.readU64 (S.readU64 (accs + 8 * k) + 80)).toNat ≤ 10485760 ∧ Away S a (S.readU64 (accs + 8 * k))) :
    (after (Kit.cpiExecTC tp accs amt dec sig S)).mem a = S.mem a := by
  have hin := inputStart.toNat_lt
  obtain ⟨i0, l0, w0⟩ := hacc 0 (by decide)
  obtain ⟨i1, l1, w1⟩ := hacc 1 (by decide)
  obtain ⟨i2, l2, w2⟩ := hacc 2 (by decide)
  obtain ⟨i3, l3, w3⟩ := hacc 3 (by decide)
  simp only [UInt64.reduceMul, UInt64.add_zero] at i0 l0 w0 i1 l1 w1 i2 l2 w2 i3 l3 w3
  rw [cpiExecTC_eq]
  have hbN : (S.stackSp - 344).toNat + 344 = S.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  generalize S.stackSp - 344 = b at *
  generalize S.readU64 accs = src at *
  generalize S.readU64 (accs + 8) = mint at *
  generalize S.readU64 (accs + 16) = dst at *
  generalize S.readU64 (accs + 24) = auth at *
  obtain ⟨rc, t, hI⟩ := sysInvoke_ok b (b + 104) 4 sig (if (sig == 0) = true then 0 else 1)
    (tcBuf { S with stackSp := b } b tp src mint dst auth amt dec)
  have hafter : after (andThen (SvmStep.ok rc t) fun rc => SolanaM.require (rc == 0) rc) = t := by
    simp only [andThen_ok, SolanaM.require]; split <;> rfl
  rw [hI, hafter]
  have pres := (sysInvokeSignedC_preserves_non_writable _ _ _ _ _ _ _ _ hI).2 a
  have hinN : inputStart.toNat = 17179869184 := rfl
  refine (pres ?_).trans ?_
  rotate_left
  · rw [tcBuf_frame _ _ _ _ _ _ _ _ (by omega) a (by omega)]
  have f80 : ∀ c : UInt64, InInput c → b.toNat + 344 ≤ (c + 80).toNat ∧ (c + 80).toNat + 8 < 2 ^ 64 :=
    fun c hc => by have := hc.1; have := hc.2; rw [UInt64.toNat_add]; simp; omega
  obtain ⟨⟨i0l, i0d, i0p, i0o⟩, ⟨i1l, i1d, i1p, i1o⟩, ⟨i2l, i2d, i2p, i2o⟩, ⟨i3l, i3d, i3p, i3o⟩⟩ :=
    tcBuf_infos { S with stackSp := b } tp src mint dst auth amt dec (by omega)
      (f80 _ i0).1 (f80 _ i0).2 (f80 _ i1).1 (f80 _ i1).2 (f80 _ i2).1 (f80 _ i2).2 (f80 _ i3).1 (f80 _ i3).2
  have u4 : UInt64.toNat 4 = 4 := rfl
  have ip : ∀ c : UInt64, c.toNat ≤ 400 → (b + c).toNat = b.toNat + c.toNat := fun c hc => by
    rw [UInt64.toNat_add]; omega
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at i0l i0d i0p i0o i1l i1d i1p i1o i2l i2d i2p i2o i3l i3d i3p i3o
  simp only [decodeCpiInvocation, u4, decodeCpiInfos, cpiAddrWritable, List.any_cons, List.any_nil,
    Bool.or_false, Bool.or_eq_false_iff, memReadU64_eq, UInt64.add_assoc, UInt64.reduceAdd]
  have rd : ∀ c : UInt64, ({ S with stackSp := b } : SvmState).readU64 c = S.readU64 c := fun _ => rfl
  rw [rd] at i0d i1d i2d i3d
  unfold Away at w0 w1 w2 w3
  refine ⟨accountWritable_away i0 i0l i0o i0p (by rw [i0d]; exact l0) (by rw [i0d]; exact w0)
      (by simp only; rw [ip 104 (by decide)]; simp; omega),
    accountWritable_away i1 i1l i1o i1p (by rw [i1d]; exact l1) (by rw [i1d]; exact w1)
      (by simp only; rw [ip 160 (by decide)]; simp; omega),
    accountWritable_away i2 i2l i2o i2p (by rw [i2d]; exact l2) (by rw [i2d]; exact w2)
      (by simp only; rw [ip 216 (by decide)]; simp; omega),
    accountWritable_away i3 i3l i3o i3p (by rw [i3d]; exact l3) (by rw [i3d]; exact w3)
      (by simp only; rw [ip 272 (by decide)]; simp; omega)⟩

theorem away_lt {s : SvmState} {x y a : UInt64} (hg : Gap s x y) (ha : y.toNat + 80 ≤ a.toNat) : Away s a x :=
  Or.inr (by unfold Gap at hg; omega)

theorem away_gt {s : SvmState} {x y a : UInt64} (hg : Gap s y x) (ha : a.toNat < y.toNat + 88) : Away s a x :=
  Or.inl (by unfold Gap at hg; omega)

theorem away_agree {t s : SvmState} (h : AgreeFrom inputStart t s) {a x : UInt64} (hx : InInput x) (hw : Away s a x) :
    Away t a x := by
  unfold Away at *
  rw [readU64_agree h (inIn_add hx 80 (by decide)).1 (by have := inIn_add hx 80 (by decide); omega)]; exact hw

/-- A source transfer leaves the length of an account `y` apart from its four accounts. -/
theorem keep_len {tp accs amt sig y : UInt64} {dec : UInt8} {S : SvmState}
    (hsp : 1024 ≤ S.stackSp.toNat) (hsp' : S.stackSp.toNat ≤ inputStart.toNat) (hy : InInput y)
    (hacc : ∀ k : UInt64, k < 4 → InInput (S.readU64 (accs + 8 * k)) ∧
      (S.readU64 (S.readU64 (accs + 8 * k) + 80)).toNat ≤ 10485760 ∧
      ∀ a : UInt64, y.toNat + 80 ≤ a.toNat → a.toNat < y.toNat + 88 → Away S a (S.readU64 (accs + 8 * k))) :
    (after (Kit.cpiExecTC tp accs amt dec sig S)).readU64 (y + 80) = S.readU64 (y + 80) :=
  Kit.readU64_congr fun k hk => by
    have hk' := UInt64.lt_iff_toNat_lt.mp hk; simp at hk'
    have h80 := inIn_add hy 80 (by decide)
    have hy1 := hy.1; have hy2 := hy.2
    have e : (y + 80 + k).toNat = y.toNat + 80 + k.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
    exact cpiExecTC_keep _ _ _ _ _ _ _ hsp hsp' (by omega) fun j hj =>
      ⟨(hacc j hj).1, (hacc j hj).2.1, (hacc j hj).2.2 _ (by omega) (by omega)⟩

theorem bytes_agree {a b : SvmState} (h : AgreeFrom inputStart a b) {p : UInt64} {n : Nat}
    (hp : inputStart.toNat ≤ p.toNat) (hn : p.toNat + n ≤ 2 ^ 64) : bytesAt a.mem p n = bytesAt b.mem p n := by
  unfold bytesAt
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  exact h _ (by rw [UInt64.toNat_add]; simp; omega)

/-- The source's signed transfer: its frame at `b` (accounts, then the seeds as `seedView_layout` reads them),
then `cpiExecTC`. -/
theorem ttcs_facts (tp src mint dst pda amt : UInt64) (dec : UInt8) (tag : UInt32) (key : UInt64) (bump : UInt8)
    (t : SvmState) (hsp : 1024 ≤ t.stackSp.toNat) (hsp' : t.stackSp.toNat ≤ inputStart.toNat) :
    ∃ S2 : SvmState, CPI.tokenTransferCheckedSigned tp src mint dst pda amt dec tag key bump t =
      Kit.cpiExecTC tp (t.stackSp - 104) amt dec (t.stackSp - 104 + 88) S2 ∧
      S2.cpiHandler = t.cpiHandler ∧ S2.stackSp = t.stackSp - 104 ∧ AgreeFrom inputStart S2 t ∧
      S2.readU64 (t.stackSp - 104 + 0) = src ∧ S2.readU64 (t.stackSp - 104 + 8) = mint ∧
      S2.readU64 (t.stackSp - 104 + 16) = dst ∧ S2.readU64 (t.stackSp - 104 + 24) = pda ∧
      memReadU64 S2.mem (t.stackSp - 104 + 88) = t.stackSp - 104 + 40 ∧ memReadU64 S2.mem (t.stackSp - 104 + 96) = 3 ∧
      memReadU64 S2.mem (t.stackSp - 104 + 40) = t.stackSp - 104 + 32 ∧ memReadU64 S2.mem (t.stackSp - 104 + 48) = 4 ∧
      memReadU64 S2.mem (t.stackSp - 104 + 56) = key ∧ memReadU64 S2.mem (t.stackSp - 104 + 64) = 32 ∧
      memReadU64 S2.mem (t.stackSp - 104 + 72) = t.stackSp - 104 + 36 ∧ memReadU64 S2.mem (t.stackSp - 104 + 80) = 1 ∧
      S2.mem (t.stackSp - 104 + 32) = tag.toUInt8 ∧ S2.mem (t.stackSp - 104 + 33) = (tag >>> 8).toUInt8 ∧
      S2.mem (t.stackSp - 104 + 34) = (tag >>> 16).toUInt8 ∧ S2.mem (t.stackSp - 104 + 35) = (tag >>> 24).toUInt8 ∧
      S2.mem (t.stackSp - 104 + 36) = bump := by
  refine ⟨_, ttcs_src tp src mint dst pda amt dec tag key bump t, ?_⟩
  have hbN : (t.stackSp - 104).toNat + 104 = t.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hin := inputStart.toNat_lt
  have hinN : inputStart.toNat = 17179869184 := rfl
  generalize t.stackSp - 104 = b at *
  have hb : b.toNat + 4096 < 2 ^ 64 := by omega
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  have wb := Kit.mem_writeU32_bytes
    ((((({ t with stackSp := b } : SvmState).writeU64 (b + 0) src).writeU64 (b + 8) mint).writeU64 (b + 16) dst).writeU64
      (b + 24) pda) (b + 32) tag
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at wb
  obtain ⟨w0, w1, w2, w3⟩ := wb
  refine ⟨rfl, rfl, ?_, ?_⟩
  · refine (((((((((((((((AgreeFrom.refl _ t).setStackSp b).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_
      ).write64_left _ ?_).write32_left _ ?_).write8_left _ ?_).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_
      ).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_ <;>
      (rw [UInt64.toNat_add]; simp; omega)
  simp only [memReadU64_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | assumption) only [Kit.readU64_writeU64_same, Kit.rd_w64_off, Kit.rd_w8_off,
      Kit.rd_w32_off, Kit.m_w64_off, Kit.m_w8_off, Kit.mem_writeU8_self, w0, w1, w2, w3]

end Spec.Amm
