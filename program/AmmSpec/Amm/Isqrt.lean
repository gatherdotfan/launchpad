import AmmSpec.Amm.Helpers

/-!
# The AMM build's `isqrt64`

lean-svm's `isqrt64` (a first guess from the bit length, then Newton's iteration `isqrtLoop`, private to lean-svm,
for at most 32 rounds) is the build's function at 1920, its loop at 1944. `isqrt64_does`: it returns
`LeanSVM.Math.isqrt64` of r1.
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM
open Lean Meta Elab Term

local notation "is" => Built.lean_amm.insns

/-- lean-svm's private `isqrtLoop`, by its name. -/
elab "isqrtLoopP%" : term => do
  let n := Name.mkNum (`_private ++ `LeanSVM.Math) 0 ++ `LeanSVM.Math.isqrtLoop
  unless (← getEnv).contains n do throwError "missing {n}"
  return mkConst n

/-- lean-svm's private `isqrtLoop`. -/
def isqrtLoopP : UInt64 → UInt64 → UInt64 → UInt64 := isqrtLoopP%

open Lean Meta Elab Tactic in
/-- Adds `isqrtLoop`'s unfolding equation as `heq`. -/
elab "isqrt_eqn" : tactic => do
  let n := Name.mkNum (`_private ++ `LeanSVM.Math) 0 ++ `LeanSVM.Math.isqrtLoop
  let some eq ← getUnfoldEqnFor? n (nonRec := true) | throwError "no equation for {n}"
  let g ← getMainGoal
  let t ← inferType (mkConst eq)
  let g' ← g.assert `heq t (mkConst eq)
  let (_, g'') ← g'.intro1P
  replaceMainGoal [g'']

theorem isqrtLoopP_eq (x y f : UInt64) : isqrtLoopP x y f =
    if f = 0 then y else if (y + x / y) >>> 1 ≥ y then y else isqrtLoopP x ((y + x / y) >>> 1) (f - 1) := by
  isqrt_eqn
  unfold isqrtLoopP
  rw [heq]
  rfl

theorem isqrt64_eq (x : UInt64) : LeanSVM.Math.isqrt64 x = if x ≤ 1 then x else isqrtLoopP x
      (if x ≥ 0x100000000 then (if x ≥ 0x1000000000000 then (x >>> 24) + 1 else (x >>> 16) + 1)
       else if x ≥ 0x10000 then (x >>> 8) + 1 else (x >>> 1) + 1) 32 := by
  unfold LeanSVM.Math.isqrt64; rfl

/-- The loop (1944..1959): Newton's rounds on y in r2, x in r1, rounds left in r3. -/
theorem isqrt_loop (o : Out) (f : Frame) (fs : List Frame) : ∀ (n : Nat) (reg : Nat → UInt64) (env : SvmState),
    (reg 3).toNat = n → Halts is ⟨reg, 1944, f :: fs, env⟩ o →
    Returns is f fs (isqrtLoopP (reg 1) (reg 2) (reg 3)) env o := by
  intro n
  induction n with
  | zero =>
    intro reg env hr h
    have hz : reg 3 = 0 := UInt64.toNat_inj.mp (by simpa using hr)
    iterate 4 (rw [halts_iff] at h; simp [step, Src.get, jumpTaken, set_apply, alu64, hz] at h)
    rw [isqrtLoopP_eq]; simp only [hz, ite_true]
    simpa [set_apply] using exit_returns (by simp) h
  | succ k ih =>
    intro reg env hr h
    have hz : reg 3 ≠ 0 := by intro e; rw [e] at hr; simp at hr
    rw [halts_iff] at h; simp [step, Src.get, jumpTaken, set_apply, hz] at h
    have hdiv : ∀ (r : Nat → UInt64), Halts is ⟨set r 4 (reg 1 / reg 2), 1952, f :: fs, env⟩ o →
        r 1 = reg 1 → r 2 = reg 2 → r 3 = reg 3 →
        Returns is f fs (isqrtLoopP (reg 1) (reg 2) (reg 3)) env o := by
      intro r h e1 e2 e3
      iterate 2 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply, set_set_same, e1, e2, e3] at h)
      rw [isqrtLoopP_eq]; simp only [hz, ite_false]
      have ec : reg 1 / reg 2 + reg 2 = reg 2 + reg 1 / reg 2 := UInt64.add_comm _ _
      rw [ec] at h
      rw [halts_iff] at h; simp [step, Src.get, jumpTaken, set_apply, e2] at h
      by_cases hg : reg 2 > (reg 2 + reg 1 / reg 2) >>> 1
      · have hn : ¬ (reg 2 + reg 1 / reg 2) >>> 1 ≥ reg 2 := UInt64.not_le.mpr hg
        simp only [hn, ite_false]
        simp only [hg, ite_true] at h
        iterate 3 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply, set_set_same, e1, e3] at h)
        have hk : (reg 3).toNat ≠ 0 := fun e => hz (UInt64.toNat_inj.mp (by simpa using e))
        have hlt := (reg 3).toNat_lt
        have := ih _ env (by simp only [set_apply]; simp; omega) h
        simpa [set_apply, e1, show reg 3 + 18446744073709551615 = reg 3 - 1 by rw [UInt64.sub_eq_add_neg]; rfl]
          using this
      · have hn : (reg 2 + reg 1 / reg 2) >>> 1 ≥ reg 2 := UInt64.not_lt.mp hg
        simp only [hn, ite_true]
        simp only [hg, ite_false] at h
        iterate 3 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply, set_set_same, e2] at h)
        simpa [set_apply] using exit_returns (by simp) h
    by_cases hy : reg 2 = 0
    · rw [halts_iff] at h; simp [step, Src.get, jumpTaken, set_apply, hy] at h
      rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply] at h
      exact hdiv reg (by simpa [hy] using h) rfl rfl rfl
    · rw [halts_iff] at h; simp [step, Src.get, jumpTaken, set_apply, hy] at h
      iterate 3 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply, set_set_same, hy] at h)
      exact hdiv (set reg 4 (reg 1)) (by simpa [set_set_same] using h) (by simp [set_apply]) (by simp [set_apply])
        (by simp [set_apply])

/-- `isqrt64` (1920..1961): returns lean-svm's `isqrt64` of r1. -/
theorem isqrt64_does :
    CallDoes is 1920 0 (fun _ _ => True) (fun reg env v env' => v = LeanSVM.Math.isqrt64 (reg 1) ∧ env' = env) := by
  intro reg f fs env o _ _ h
  refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
  rw [isqrt64_eq]
  rw [halts_iff] at h; simp [step, Src.get, jumpTaken, set_apply] at h
  by_cases h1 : reg 1 ≤ 1
  · simp only [h1, ite_true] at h ⊢
    iterate 1 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply] at h)
    simpa [set_apply] using exit_returns (by simp) h
  simp only [h1, ite_false] at h ⊢
  have loop := fun (r : Nat → UInt64) (hr : r 1 = reg 1) (y : UInt64)
      (h : Halts is ⟨set (set r 2 y) 3 32, 1944, f :: fs, env⟩ o) =>
    (by simpa [set_apply, hr] using isqrt_loop o f fs 32 _ env (by simp [set_apply]) h :
      Returns is f fs (isqrtLoopP (reg 1) y 32) env o)
  rw [halts_iff] at h; simp [step, Src.get, set_apply] at h
  rw [halts_iff] at h; simp [step, Src.get, jumpTaken, set_apply] at h
  by_cases h32 : 4294967296 ≤ reg 1
  · simp only [h32, ite_true, GE.ge] at h ⊢
    rw [halts_iff] at h; simp [step, Src.get, set_apply] at h
    rw [halts_iff] at h; simp [step, Src.get, jumpTaken, set_apply] at h
    by_cases h48 : 281474976710656 ≤ reg 1
    · simp only [h48, ite_true] at h ⊢
      iterate 4 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply, set_set_same] at h)
      exact loop _ (by simp [set_apply]) _ h
    · simp only [h48, ite_false] at h ⊢
      iterate 5 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply, set_set_same] at h)
      exact loop _ (by simp [set_apply]) _ h
  · simp only [h32, ite_false, GE.ge] at h ⊢
    rw [halts_iff] at h; simp [step, Src.get, jumpTaken, set_apply] at h
    by_cases h16 : 65536 ≤ reg 1
    · simp only [h16, ite_true] at h ⊢
      iterate 5 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply, set_set_same] at h)
      exact loop _ (by simp [set_apply]) _ h
    · simp only [h16, ite_false] at h ⊢
      iterate 5 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply, set_set_same] at h)
      exact loop _ (by simp [set_apply]) _ h

end Spec.Amm
