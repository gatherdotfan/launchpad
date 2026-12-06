import Spec.MulDiv
import AmmSpec.Built.muldivtest
import RefProgs.MulDivTest

/-!
# A build that calls lean-svm's multiply-and-divide does what its Lean source says

`muldivtest_refines`: build/muldivtest.so (`lake exe lean-svm build RefProgs.MulDivTest
RefProgs.MulDivTest.entrypoint -o build/muldivtest.so`, then `node scripts/spec-gen.mjs build/muldivtest.so
muldivtest > AmmSpec/Built/muldivtest.lean`) refines `RefProgs.MulDivTest.entrypoint`, which reads a, b, d from the
first account and writes `LeanSVM.Math.mulDiv64 a b d` back. The recipe:

1. the caller's inline part (zero divisor, a zero factor, both factors below 2^32) runs symbolically, stopping at
   the callee (`md_sym`, `halts_step 73`);
2. the call to `mulDiv128Slow` is replaced by `Spec.slow_call` (with `Spec.div_loop` inside for the 64 steps): the
   build returns what Kit's copy of lean-svm's source returns from the build's own memory;
3. that source run is the source program's, up to the stack pointer (`slow_sp`); when it succeeds it wrote
   `⌊a·b/d⌋` (`Kit.MD.mulDiv128Slow_ok`), and when it fails its code is the overflow error (`slow_err`).
-/

set_option linter.unusedSimpArgs false

namespace Spec.Proofs
open LeanSVM

theorem slow_sp (a b d p x : UInt64) (s : SvmState) :
    Kit.MD.mulDiv128Slow a b d p { s with stackSp := x } =
      match Kit.MD.mulDiv128Slow a b d p s with
      | .ok u s' => .ok u { s' with stackSp := x }
      | .err e s' => .err e { s' with stackSp := x } := by
  unfold Kit.MD.mulDiv128Slow
  simp only [rawStoreU64, bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail]
  split
  · rfl
  · split <;> rfl

theorem writeU64_mem_congr {s t : SvmState} (h : s.mem = t.mem) (p v : UInt64) :
    (s.writeU64 p v).mem = (t.writeU64 p v).mem := by
  cases s; cases t; cases h; rfl

theorem readU64_mem_congr {s t : SvmState} (h : s.mem = t.mem) (p : UInt64) : s.readU64 p = t.readU64 p := by
  cases s; cases t; cases h; rfl

theorem slow_err {a b d p e : UInt64} {s s' : SvmState} (h : Kit.MD.mulDiv128Slow a b d p s = .err e s') :
    e = Err.arithmeticOverflow := by
  unfold Kit.MD.mulDiv128Slow at h
  simp only [rawStoreU64, bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail] at h
  split at h
  · cases h
  · split at h <;> cases h; rfl

theorem src_run (env : SvmState) :
    (RefProgs.MulDivTest.entrypoint inputStart).runEntry env =
      match Kit.MD.mulDiv64 (env.readU64 0x400000060) (env.readU64 0x400000068) (env.readU64 0x400000070) env with
      | .ok q s => (0, s.writeU64 0x400000060 q)
      | .err e s => (e, s) := by
  unfold RefProgs.MulDivTest.entrypoint
  simp only [SolanaM.runEntry, bind_apply, Input.firstAccount, AccountView.readDataU64, AccountView.writeDataU64,
    rawLoadU64, rawStoreU64, ABI.accDataOffset, inputStart, UInt64.reduceAdd, Kit.MD.slow_eq, andThen_ok]
  cases Kit.MD.mulDiv64 (env.readU64 0x400000060) (env.readU64 0x400000068) (env.readU64 0x400000070) env <;> rfl

set_option hygiene false in
macro "md_sym" : tactic => `(tactic| repeat' (first | split at h | (rw [halts_step 73] at h; rotate_left; simp; simp [step, set, load, store, Src.get, alu64, mov32_ones, jumpTaken, *] at h)))

theorem muldivtest_refines : Refines Built.muldivtest RefProgs.MulDivTest.entrypoint := by
  apply refines_of_halts
  intro env env' r0 hl h
  have hsp := hl.2
  simp only [start, Built.muldivtest_entry] at h
  rw [Built.muldivtest_insns] at h
  md_sym
  all_goals simp only [src_run, Kit.MD.mulDiv64, bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
    pure]
  · rename_i hd
    obtain ⟨rfl, rfl⟩ := h
    simp [hd, SolanaM.pure, SolanaM.fail]
  · rename_i hd ha
    obtain ⟨rfl, rfl⟩ := h
    simp [hd, ha, SolanaM.pure, SolanaM.fail]
  · rename_i hd ha hb
    obtain ⟨rfl, rfl⟩ := h
    simp [hd, ha, hb, SolanaM.pure, SolanaM.fail]
  · rename_i hd ha hb hsm
    obtain ⟨rfl, rfl⟩ := h
    simp [hd, ha, hb, hsm, SolanaM.pure, SolanaM.fail]
  · rename_i hd ha hb hsm
    have hs : SlowAt Built.muldivtestIs 73 50 := by simp [SlowAt]
    have hl : DivLoopAt Built.muldivtestIs 50 := by simp [DivLoopAt]
    have hc := slow_call hs hl (by simp) h
    simp [set] at hc
    simp [hd, ha, hb, hsm, SolanaM.pure, stackAlloc, rawStackAlloc, hsp, slow_sp, SolanaM.bind,
      rawLoadU64]
    generalize ha' : env.readU64 17179869280 = a at *
    generalize hb' : env.readU64 17179869288 = b at *
    generalize hd' : env.readU64 17179869296 = d at *
    cases hm : Kit.MD.mulDiv128Slow a b d 8589938680 env with
    | ok u env2 =>
      obtain ⟨v, rfl, hv⟩ := Kit.MD.mulDiv128Slow_ok a b d _ u env _ hd hm
      simp only [hm, Returns.of] at hc
      obtain ⟨reg', e0, e6, e7, e8, e9, e10, h⟩ := hc
      md_sym
      obtain ⟨rfl, rfl⟩ := h
      simp only [SolanaM.runEntry]
      refine ⟨by trivial, fun x _ => ?_⟩
      have e : ({ env.writeU64 8589938680 v with stackSp := 8589938680 } : SvmState).mem =
        (env.writeU64 8589938680 v).mem := rfl
      simp only [Kit.readU64_writeU64_same]
      rw [writeU64_mem_congr e, readU64_mem_congr e, Kit.readU64_writeU64_same]
    | err e env2 =>
      have he := slow_err hm
      simp only [Err.arithmeticOverflow] at he
      subst he
      simp only [hm, Returns.of] at hc
      obtain ⟨reg', e0, e6, e7, e8, e9, e10, h⟩ := hc
      md_sym
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, fun _ _ => rfl⟩

end Spec.Proofs
