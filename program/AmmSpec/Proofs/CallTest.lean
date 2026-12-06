import Spec.Calls
import AmmSpec.Built.calltest
import RefProgs.CallTest

/-!
# A build with an internal call that uses the stack does what its Lean source says

`calltest_refines`: build/calltest.so (`lake exe lean-svm build RefProgs.CallTest RefProgs.CallTest.entrypoint
-o build/calltest.so`, then `node scripts/spec-gen.mjs build/calltest.so calltest > AmmSpec/Built/calltest.lean`;
RefProgs.CallTest: the entrypoint `call`s a `@[noinline]` helper that
writes two words into a `stackAlloc` buffer and reads them back) refines `RefProgs.CallTest.entrypoint`.

The helper's buffer is at 0x200001FF0 in the build (the callee's frame, `r10` = 0x200002000) and at
0x200000FF0 in the source (`stackSp` = 0x200001000, less 16). The recipe:

1. the source helper, run from any state, returns a value that does not depend on its stack pointer
   (`helper_run`, from `readU64_after_alloc`);
2. the build's callee, run symbolically, reads back from its own frame (`Kit.readU64_writeU64_same/disjoint`);
3. the two final memories agree from the input region up (`AgreeFrom`): the same writes there, and each side's
   own stack writes below it.
-/

namespace Spec.Proofs
open LeanSVM

/-- The source helper, from any state: the sum of the two words, whatever the stack pointer. -/
theorem helper_run (x : UInt64) (s : SvmState) :
    RefProgs.CallTest.helper x s = .ok (x + (x + 1))
      (({ s with stackSp := s.stackSp - 16 } : SvmState).writeU64 (s.stackSp - 16) x |>.writeU64
        (s.stackSp - 16 + 8) (x + 1)) := by
  have r := readU64_after_alloc { s with stackSp := s.stackSp - 16 } s.stackSp x (x + 1)
  unfold RefProgs.CallTest.helper
  simp only [bind_apply, stackAlloc, rawStackAlloc, storeU64, loadU64, rawStoreU64, rawLoadU64, andThen_ok,
    UInt64.reduceAdd, UInt64.reduceAnd, UInt64.add_zero, Pure.pure, SolanaM.pure]
  rw [r.1, r.2]

theorem entry_run (env : SvmState) :
    RefProgs.CallTest.entrypoint inputStart env = .ok ()
      (((({ env with stackSp := env.stackSp - 16 } : SvmState).writeU64 (env.stackSp - 16) (env.readU64 0x400000060)
        |>.writeU64 (env.stackSp - 16 + 8) (env.readU64 0x400000060 + 1)).writeU64 0x400000060
          (env.readU64 0x400000060 + (env.readU64 0x400000060 + 1)))) := by
  unfold RefProgs.CallTest.entrypoint
  simp only [bind_apply, Input.firstAccount, AccountView.readDataU64, AccountView.writeDataU64, rawLoadU64,
    rawStoreU64, andThen_ok, ABI.accDataOffset, inputStart, helper_run, UInt64.reduceAdd]

set_option hygiene false in
macro "ct_sym" : tactic => `(tactic| repeat' (first | split at h | (rw [halts_step 100000] at h; rotate_left; simp; simp [step, set, load, store, Src.get, alu64, jumpTaken, syscall] at h)))

theorem calltest_refines : Refines Built.calltest RefProgs.CallTest.entrypoint := by
  apply refines_of_halts
  intro env env' r0 hl h
  have hsp := hl.2
  simp only [start, Built.calltest_entry] at h
  rw [Built.calltest_insns] at h
  ct_sym
  obtain ⟨rfl, rfl⟩ := h
  -- the build read back what its callee wrote in its own frame
  have b1 : ((env.writeU64 8589942768 (env.readU64 17179869280)).writeU64 8589942776
      (env.readU64 17179869280 + 1)).readU64 8589942768 = env.readU64 17179869280 := by
    rw [Kit.readU64_writeU64_disjoint _ _ _ _ (by decide) (by decide) (by decide), Kit.readU64_writeU64_same]
  rw [b1]
  simp only [SolanaM.runEntry, entry_run, hsp]
  refine ⟨by trivial, AgreeFrom.input ?_⟩
  -- the same word into the account; each side's own stack writes below the input region
  refine AgreeFrom.write64 ?_ _ _
  refine AgreeFrom.trans (b := env) ?_ ?_
  · exact ((AgreeFrom.refl _ env).setStackSp _ |>.write64_left _ (by decide)).write64_left _ (by decide)
  · exact ((AgreeFrom.refl _ env).write64_right _ (by decide)).write64_right _ (by decide)

end Spec.Proofs
