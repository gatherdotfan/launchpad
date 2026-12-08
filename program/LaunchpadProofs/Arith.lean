import LaunchpadProofs.Checks
import Launchpad.Verify

/-!
# The arithmetic steps, as state changes

Layer 1 (`Launchpad.Verify`) says what the fee split and the curve steps compute. Inside an instruction a proof
also needs what they leave of the state: lean-svm's multiply-and-divide uses 8 bytes of stack, so each step
lowers the stack pointer a little and writes only below it. `StackOnly s s'`: only memory and the stack
pointer changed (so the call handler, the clock and the log did not), the stack pointer did not rise, and no
byte at or above the old stack pointer changed.
-/

namespace LaunchpadProofs

open LeanSVM Kit Launchpad

/-- Only memory and the stack pointer changed: nothing below the stack pointer is read by anything else. -/
def Only (s s' : SvmState) : Prop := ∃ (m : UInt64 → UInt8) (sp : UInt64), s' = { s with mem := m, stackSp := sp }

theorem Only.refl (s : SvmState) : Only s s := ⟨s.mem, s.stackSp, rfl⟩

theorem Only.trans {s t u : SvmState} (h1 : Only s t) (h2 : Only t u) : Only s u := by
  obtain ⟨m1, sp1, rfl⟩ := h1; obtain ⟨m2, sp2, rfl⟩ := h2; exact ⟨m2, sp2, rfl⟩

theorem Only.handler {s t : SvmState} (h : Only s t) : t.cpiHandler = s.cpiHandler := by
  obtain ⟨m, sp, rfl⟩ := h; rfl
theorem Only.slot {s t : SvmState} (h : Only s t) : t.slot = s.slot := by obtain ⟨m, sp, rfl⟩ := h; rfl
theorem Only.logs {s t : SvmState} (h : Only s t) : t.logs = s.logs := by obtain ⟨m, sp, rfl⟩ := h; rfl

theorem Only.writeU64 (s : SvmState) (a v : UInt64) : Only s (s.writeU64 a v) := ⟨_, s.stackSp, rfl⟩

/-- `StackOnly`: `Only`, the stack pointer did not rise, and nothing at or above the old one changed. -/
def StackOnly (s s' : SvmState) : Prop :=
  Only s s' ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧ ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x

theorem StackOnly.refl (s : SvmState) : StackOnly s s := ⟨Only.refl s, Nat.le_refl _, fun _ _ => rfl⟩

theorem StackOnly.trans {s t u : SvmState} (h1 : StackOnly s t) (h2 : StackOnly t u) : StackOnly s u :=
  ⟨h1.1.trans h2.1, Nat.le_trans h2.2.1 h1.2.1, fun x hx => (h2.2.2 x (Nat.le_trans h1.2.1 hx)).trans (h1.2.2 x hx)⟩

theorem StackOnly.rd {s t : SvmState} (h : StackOnly s t) {a : UInt64} (ha : s.stackSp.toNat ≤ a.toNat)
    (ha' : a.toNat + 8 < 2 ^ 64) : t.readU64 a = s.readU64 a :=
  readU64_congr fun k hk => h.2.2 _ (by
    have := UInt64.lt_iff_toNat_lt.mp hk; simp at this; rw [UInt64.toNat_add]; omega)

theorem StackOnly.rd16 {s t : SvmState} (h : StackOnly s t) {a : UInt64} (ha : s.stackSp.toNat ≤ a.toNat)
    (ha' : a.toNat + 2 < 2 ^ 64) : t.readU16 a = s.readU16 a := by
  unfold SvmState.readU16
  rw [h.2.2 a ha, h.2.2 (a + 1) (by rw [UInt64.toNat_add]; simp; omega)]

theorem StackOnly.rd8 {s t : SvmState} (h : StackOnly s t) {a : UInt64} (ha : s.stackSp.toNat ≤ a.toNat) :
    t.readU8 a = s.readU8 a := h.2.2 a ha

/-! ## lean-svm's multiply-and-divide (Kit's copies, shown equal to lean-svm's) -/

theorem mulDiv128Slow_only {a b d p : UInt64} {s s' : SvmState} {u : Unit}
    (h : MD.mulDiv128Slow a b d p s = .ok u s') : Only s s' := by
  unfold MD.mulDiv128Slow at h
  split at h
  · simp only [rawStoreU64, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact Only.writeU64 _ _ _
  · obtain ⟨_, s7, h7, h8⟩ := bind_ok h; obtain ⟨-, rfl⟩ := require_ok h7
    simp only [rawStoreU64, SvmStep.ok.injEq] at h8; obtain ⟨-, rfl⟩ := h8; exact Only.writeU64 _ _ _

theorem mulDiv64_only {a b d q : UInt64} {s s' : SvmState} (h : LeanSVM.Math.mulDiv64 a b d s = .ok q s') :
    Only s s' := by
  rw [MD.slow_eq] at h
  unfold MD.mulDiv64 at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h; obtain ⟨-, rfl⟩ := require_ok h1
  split at h2
  · exact (pure_ok h2).2 ▸ Only.refl _
  · split at h2
    · exact (pure_ok h2).2 ▸ Only.refl _
    · obtain ⟨p, s3, h3, h4⟩ := bind_ok h2
      unfold stackAlloc rawStackAlloc at h3; simp only [SvmStep.ok.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
      obtain ⟨_, s5, h5, h6⟩ := bind_ok h4
      simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h6; obtain ⟨-, rfl⟩ := h6
      exact Only.trans ⟨s1.mem, _, rfl⟩ (mulDiv128Slow_only h5)

theorem mulDiv64Ceil_only {a b d q : UInt64} {s s' : SvmState}
    (h : LeanSVM.Math.mulDiv64Ceil a b d s = .ok q s') : Only s s' := by
  unfold LeanSVM.Math.mulDiv64Ceil at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h; obtain ⟨-, rfl⟩ := require_ok h1
  split at h2
  · exact (pure_ok h2).2 ▸ Only.refl _
  · obtain ⟨q1, s3, h3, h4⟩ := bind_ok h2
    have o := mulDiv64_only h3
    split at h4
    · split at h4
      · exact (pure_ok h4).2 ▸ o
      · obtain ⟨-, -, rfl⟩ := Kit.checkedAdd64_ok h4; exact o
    · split at h4
      · exact (pure_ok h4).2 ▸ o
      · obtain ⟨-, -, rfl⟩ := Kit.checkedAdd64_ok h4; exact o

/-- Each multiply-and-divide: `StackOnly`, at most 8 bytes of stack. -/
theorem mulDiv64_stack {a b d q : UInt64} {s s' : SvmState} (hsp : 8 ≤ s.stackSp.toNat)
    (h : LeanSVM.Math.mulDiv64 a b d s = .ok q s') :
    StackOnly s s' ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 8 := by
  have o := mulDiv64_only h
  obtain ⟨-, -, hst, hm⟩ := MD.mulDiv64_ok_spec a b d q s s' hsp (MD.slow_eq ▸ h)
  have e : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))
  refine ⟨⟨o, ?_, fun x hx => hm x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))⟩, ?_⟩ <;>
    rcases hst with h1 | h1 <;> rw [h1] <;> omega

theorem mulDiv64Ceil_stack {a b d q : UInt64} {s s' : SvmState} (hsp : 8 ≤ s.stackSp.toNat)
    (h : LeanSVM.Math.mulDiv64Ceil a b d s = .ok q s') :
    StackOnly s s' ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 8 := by
  have o := mulDiv64Ceil_only h
  obtain ⟨-, -, hst, hm⟩ := MD.mulDiv64Ceil_ok_spec a b d q s s' hsp (MD.ceil_eq ▸ h)
  have e : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))
  refine ⟨⟨o, ?_, fun x hx => hm x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))⟩, ?_⟩ <;>
    rcases hst with h1 | h1 <;> rw [h1] <;> omega

theorem feeSplit_stack {leg feeBps creatorBps : UInt64} {r : UInt64 × UInt64 × UInt64 × UInt64}
    {s s' : SvmState} (hsp : 16 ≤ s.stackSp.toNat) (h : feeSplit leg feeBps creatorBps s = .ok r s') :
    StackOnly s s' ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 16 := by
  unfold feeSplit at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h; obtain ⟨-, rfl⟩ := require_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨o2, l2⟩ := mulDiv64Ceil_stack (by omega) h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨o3, l3⟩ := mulDiv64_stack (by have := o2.2.1; omega) h3
  obtain ⟨-, rfl⟩ := pure_ok k3
  exact ⟨o2.trans o3, by omega⟩

theorem curveBuyStep_stack {x y real gross feeBps creatorBps minOut : UInt64} {r : UInt64 × UInt64 × UInt64}
    {s s' : SvmState} (hsp : 64 ≤ s.stackSp.toNat)
    (h : curveBuyStep x y real gross feeBps creatorBps minOut s = .ok r s') :
    StackOnly s s' ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 64 := by
  unfold curveBuyStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h; obtain ⟨-, rfl⟩ := require_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨o2, l2⟩ := feeSplit_stack (by omega) h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2; obtain ⟨-, rfl⟩ := require_ok h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3; obtain ⟨-, -, rfl⟩ := Kit.checkedAdd64_ok h4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨o5, l5⟩ := mulDiv64_stack (by have := o2.2.1; omega) h5
  have q5 := o2.trans o5
  split at k5
  · obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
    obtain ⟨o6, l6⟩ := mulDiv64Ceil_stack (by have := o5.2.1; omega) h6
    obtain ⟨_, s7, h7, k7⟩ := bind_ok k6
    obtain ⟨o7, l7⟩ := feeSplit_stack (by have := o6.2.1; omega) h7
    obtain ⟨_, s8, h8, k8⟩ := bind_ok k7; obtain ⟨-, -, rfl⟩ := Kit.checkedAdd64_ok h8
    obtain ⟨_, s9, h9, k9⟩ := bind_ok k8; obtain ⟨-, rfl⟩ := require_ok h9
    obtain ⟨-, rfl⟩ := pure_ok k9
    exact ⟨(q5.trans o6).trans o7, by omega⟩
  · obtain ⟨_, s6, h6, k6⟩ := bind_ok k5; obtain ⟨-, rfl⟩ := require_ok h6
    obtain ⟨-, rfl⟩ := pure_ok k6
    exact ⟨q5, by omega⟩

theorem curveSellStep_stack {x y realSol tokens g : UInt64} {s s' : SvmState} (hsp : 8 ≤ s.stackSp.toNat)
    (h : curveSellStep x y realSol tokens s = .ok g s') :
    StackOnly s s' ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 8 := by
  unfold curveSellStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h; obtain ⟨-, rfl⟩ := require_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1; obtain ⟨-, -, rfl⟩ := Kit.checkedAdd64_ok h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨o3, l3⟩ := mulDiv64_stack hsp h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3; obtain ⟨-, rfl⟩ := require_ok h4
  obtain ⟨-, rfl⟩ := pure_ok k4
  exact ⟨o3, l3⟩

/-! ## A pool's first shares: `⌊√(a·b)⌋` -/

/-- Newton's loop: whatever it returns, it left the state `StackOnly`, at most 8 bytes of stack a step. -/
theorem sqrtLoop_stack : ∀ (n : Nat) (a b y fuel r : UInt64) (s s' : SvmState), fuel.toNat = n →
    8 * n ≤ s.stackSp.toNat → sqrtLoop a b y fuel s = .ok r s' →
    StackOnly s s' ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 8 * n := by
  intro n
  induction n with
  | zero =>
    intro a b y fuel r s s' hf _ h
    have f0 : fuel = 0 := UInt64.toNat_inj.mp (by rw [hf]; rfl)
    rw [sqrtLoop] at h; simp only [f0, dite_true] at h
    obtain ⟨-, rfl⟩ := pure_ok h; exact ⟨StackOnly.refl _, by omega⟩
  | succ n ih =>
    intro a b y fuel r s s' hf hsp h
    have f0 : ¬ fuel = 0 := fun e => by rw [e] at hf; simp at hf
    rw [sqrtLoop] at h; simp only [f0, dite_false] at h
    obtain ⟨q, s1, h1, k1⟩ := bind_ok h
    obtain ⟨o1, l1⟩ := mulDiv64_stack (by omega) h1
    split at k1
    · obtain ⟨-, rfl⟩ := pure_ok k1; exact ⟨o1, by omega⟩
    · have hf' : (fuel - 1).toNat = n := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
      obtain ⟨o2, l2⟩ := ih _ _ _ _ _ _ _ hf' (by omega) k1
      exact ⟨o1.trans o2, by omega⟩

/-- `sqrtProduct`, as a state change: `StackOnly`, at most 656 bytes of stack (82 multiply-and-divides). -/
theorem sqrtProduct_stack {a b r : UInt64} {s s' : SvmState} (hsp : 656 ≤ s.stackSp.toNat)
    (h : sqrtProduct a b s = .ok r s') : StackOnly s s' ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 656 := by
  unfold sqrtProduct at h
  split at h
  · obtain ⟨-, rfl⟩ := pure_ok h; exact ⟨StackOnly.refl _, by omega⟩
  · obtain ⟨y, s1, h1, k1⟩ := bind_ok h
    obtain ⟨o1, l1⟩ := sqrtLoop_stack 80 _ _ _ _ _ _ _ rfl (by omega) h1
    obtain ⟨_, s2, h2, k2⟩ := bind_ok k1; obtain ⟨-, rfl⟩ := require_ok h2
    obtain ⟨q, s3, h3, k3⟩ := bind_ok k2
    obtain ⟨o3, l3⟩ := mulDiv64_stack (by have := o1.2.1; omega) h3
    obtain ⟨_, s4, h4, k4⟩ := bind_ok k3; obtain ⟨-, rfl⟩ := require_ok h4
    split at k4
    · obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
      obtain ⟨o5, l5⟩ := mulDiv64_stack (by have := o3.2.1; omega) h5
      obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
      obtain ⟨-, rfl⟩ := require_ok h6
      obtain ⟨-, rfl⟩ := pure_ok k6
      exact ⟨(o1.trans o3).trans o5, by omega⟩
    · obtain ⟨-, rfl⟩ := pure_ok k4
      exact ⟨o1.trans o3, by omega⟩

/-- `sqrtProduct`'s result is `⌊√(a·b)⌋`: `r² ≤ a·b < (r+1)²`, over the natural numbers (Layer 1). The
program checks both inequalities before it returns, so this does not rest on how fast Newton's method
converges. -/
theorem sqrtProduct_ok {a b r : UInt64} {s s' : SvmState} (hsp : 656 ≤ s.stackSp.toNat)
    (h : sqrtProduct a b s = .ok r s') :
    r.toNat * r.toNat ≤ a.toNat * b.toNat ∧ a.toNat * b.toNat < (r.toNat + 1) * (r.toNat + 1) := by
  unfold sqrtProduct at h
  split at h
  · obtain ⟨rfl, -⟩ := pure_ok h
    rename_i hz
    have : a.toNat = 0 ∨ b.toNat = 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hz
      rcases hz with e | e
      · left; rw [e]; rfl
      · right; rw [e]; rfl
    rcases this with e | e <;> rw [e] <;> simp
  · obtain ⟨y, s1, h1, k1⟩ := bind_ok h
    obtain ⟨o1, l1⟩ := sqrtLoop_stack 80 _ _ _ _ _ _ _ rfl (by omega) h1
    obtain ⟨_, s2, h2, k2⟩ := bind_ok k1; obtain ⟨hy, rfl⟩ := require_ok h2
    obtain ⟨q, s3, h3, k3⟩ := bind_ok k2
    obtain ⟨-, hq, -⟩ := Launchpad.Verify.mulDiv64_ok 8 (by have := o1.2.1; omega) (by omega) h3
    have o3 := (mulDiv64_stack (by have := o1.2.1; omega) h3)
    obtain ⟨_, s4, h4, k4⟩ := bind_ok k3; obtain ⟨hqy, rfl⟩ := require_ok h4
    have hy0 : 0 < y.toNat := by
      have := UInt64.lt_iff_toNat_lt.mp (by simpa using hy); simpa using this
    have hqy' : y.toNat ≤ q.toNat := UInt64.le_iff_toNat_le.mp (by simpa using hqy)
    -- y² ≤ ab: ⌊ab/y⌋ ≥ y
    have lo : y.toNat * y.toNat ≤ a.toNat * b.toNat := by
      rw [hq] at hqy'
      have := (Nat.le_div_iff_mul_le hy0).mp hqy'
      simpa [Nat.mul_comm] using this
    have ha := a.toNat_lt; have hb := b.toNat_lt
    split at k4
    · rename_i hmax
      have hmax' : y.toNat < 2 ^ 64 - 1 := by
        have := UInt64.lt_iff_toNat_lt.mp hmax; simpa using this
      obtain ⟨q2, s5, h5, k5⟩ := bind_ok k4
      obtain ⟨-, hq2, -⟩ := Launchpad.Verify.mulDiv64_ok 8 (by have := o3.1.2.1; omega) (by omega) h5
      obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
      obtain ⟨hlt, rfl⟩ := require_ok h6
      obtain ⟨rfl, -⟩ := pure_ok k6
      have e1 : (y + 1).toNat = y.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have hlt' : q2.toNat < y.toNat + 1 := by
        have := UInt64.lt_iff_toNat_lt.mp (by simpa using hlt); rw [e1] at this; exact this
      rw [hq2, e1] at hlt'
      refine ⟨lo, ?_⟩
      have := (Nat.div_lt_iff_lt_mul (by omega)).mp hlt'
      simpa [Nat.mul_comm] using this
    · rename_i hmax
      have hmax' : y.toNat = 2 ^ 64 - 1 := by
        have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hmax); simp at this; have := y.toNat_lt; omega
      obtain ⟨rfl, -⟩ := pure_ok k4
      refine ⟨lo, ?_⟩
      rw [hmax']
      have : a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : (2 ^ 64 - 1) * (2 ^ 64 - 1) < (2 ^ 64 - 1 + 1) * (2 ^ 64 - 1 + 1) := by decide
      omega

/-! ## The clock and the surcharge -/

theorem currentSlot_ok {s s' : SvmState} {v : UInt64} (hsp : 48 ≤ s.stackSp.toNat)
    (h : currentSlot s = .ok v s') : v = s.slot ∧ StackOnly s s' ∧ s.stackSp.toNat = s'.stackSp.toNat + 40 := by
  unfold currentSlot stackAlloc rawStackAlloc getClock sysGetClock loadU64 at h
  simp only [UInt64.reduceAdd, UInt64.reduceAnd] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  simp only [SvmStep.ok.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
  have e : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
  have hne : (s.stackSp - 40 == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h0
    have h1 := congrArg UInt64.toNat h0; rw [e] at h1
    have h2 : (0 : UInt64).toNat = 0 := rfl
    have h3 : s.stackSp.toNat - 40 = 0 := h1.trans h2
    omega
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  simp only [hne, Bool.false_eq_true, ite_false, SvmStep.ok.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok h; obtain ⟨-, rfl⟩ := require_ok h3
  simp only [UInt64.add_zero, rawLoadU64_apply, SvmStep.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  -- the five words written lie in the 40 bytes below the old stack pointer
  have hlt := s.stackSp.toNat_lt
  generalize hB : s.stackSp - 40 = b at e ⊢
  have w : ∀ (t : SvmState) (c : UInt64) (v : UInt64), c.toNat ≤ 32 →
      ∀ x : UInt64, (x.toNat < b.toNat + c.toNat ∨ b.toNat + c.toNat + 8 ≤ x.toNat) →
      (t.writeU64 (b + c) v).mem x = t.mem x := by
    intro t c v hc x hx
    apply mem_writeU64_outside
    · exact UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add]; simp; omega)
    · rcases hx with hx | hx
      · left; exact UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_add]; omega)
      · right; exact UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega)
  have w0 : ∀ (t : SvmState) (v : UInt64) (x : UInt64), (x.toNat < b.toNat ∨ b.toNat + 8 ≤ x.toNat) →
      (t.writeU64 b v).mem x = t.mem x := fun t v x hx => by
    have := w t 0 v (by simp) x (by simpa using hx); simpa using this
  refine ⟨?_, ⟨⟨_, b, rfl⟩, by simp only [stackSp_writeU64]; omega, fun x hx => ?_⟩, by simp only [stackSp_writeU64]; omega⟩
  · refine Eq.trans (readU64_congr fun k hk => ?_) (readU64_writeU64_same ({ s with stackSp := b } : SvmState) b s.slot)
    have hk' : k.toNat < 8 := by have := UInt64.lt_iff_toNat_lt.mp hk; simpa using this
    have ek : (b + k).toNat = b.toNat + k.toNat := by rw [UInt64.toNat_add]; omega
    rw [w _ 32 _ (by simp) _ (by simp; omega), w _ 24 _ (by simp) _ (by simp; omega),
      w _ 16 _ (by simp) _ (by simp; omega), w _ 8 _ (by simp) _ (by simp; omega)]
  · rw [w _ 32 _ (by simp) _ (by simp; omega), w _ 24 _ (by simp) _ (by simp; omega),
      w _ 16 _ (by simp) _ (by simp; omega), w _ 8 _ (by simp) _ (by simp; omega), w0 _ _ _ (by omega)]

/-- The surcharge now, for the pool whose data is at `d` (above the stack): the pool's start and length, and
the slots since its launch slot (0 if the clock is behind it). -/
theorem surchargeNow_ok {d : Ptr} {s s' : SvmState} {e : UInt64} (hsp : 48 ≤ s.stackSp.toNat)
    (hd : s.stackSp.toNat ≤ d.toNat) (hd' : d.toNat + 512 < 2 ^ 64) (h : surchargeNow d s = .ok e s') :
    e = surcharge (s.readU16 (d + 264)).toUInt64 (s.readU16 (d + 266)).toUInt64
      (if s.slot ≥ s.readU64 (d + 312) then s.slot - s.readU64 (d + 312) else 0) ∧
    StackOnly s s' ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 40 := by
  unfold surchargeNow loadU64 loadU16 at h
  obtain ⟨v, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, o1, l1⟩ := currentSlot_ok hsp h1
  simp only [load64_bind, load16_bind, pure_apply, offLaunchSlot, offSnipeStart, offSnipeSlots,
    SvmStep.ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have r1 : s1.readU64 (d + 312) = s.readU64 (d + 312) := o1.rd (by rw [UInt64.toNat_add]; simp; omega)
    (by rw [UInt64.toNat_add]; simp; omega)
  have r2 : s1.readU16 (d + 264) = s.readU16 (d + 264) := o1.rd16 (by rw [UInt64.toNat_add]; simp; omega)
    (by rw [UInt64.toNat_add]; simp; omega)
  have r3 : s1.readU16 (d + 266) = s.readU16 (d + 266) := o1.rd16 (by rw [UInt64.toNat_add]; simp; omega)
    (by rw [UInt64.toNat_add]; simp; omega)
  rw [r1, r2, r3]
  exact ⟨rfl, o1, by omega⟩

end LaunchpadProofs
