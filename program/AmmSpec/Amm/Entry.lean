import Spec.Callee
import Spec.RefinesOn
import AmmSpec.Amm.Source
import AmmSpec.Built.lean_amm_insns

/-!
# The AMM build's entrypoint, for a swap

build/lean_amm.so starts by walking the accounts (a loop calling lean-svm's `nextCursor`, at 71), checks the
instruction's length, dispatches on its first byte, checks the number of accounts and calls the instruction's
function (a swap: at 1451), whose code it then returns. `amm_swap_refines`: given that the function at 1451 does
what `LeanAmm.swap` does (`SwapRefines H`), the build refines `LeanAmm.entrypoint` on every swap whose memory
satisfies `H`.
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

/-- lean-svm's `nextCursor` (71..82): the next account, as `nextAcc` walks. -/
theorem nextCursor_does :
    CallDoes is 71 0 (fun _ _ => True) (fun reg env v env' => v = nextAcc env (reg 1) ∧ env' = env) := by
  intro reg f fs env o _ _ h
  rw [halts_iff] at h; simp [step, set, Src.get, load] at h
  by_cases hb : env.readU8 (reg 1) = 0xFF
  · have hb' : (env.readU8 (reg 1)).toUInt64 = 255 := by rw [hb]; rfl
    rw [halts_iff] at h; simp [step, set, Src.get, jumpTaken, hb'] at h
    iterate 5 (rw [halts_iff] at h; simp [step, set, Src.get, alu64, load] at h)
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    have := exit_returns (by simp) h
    simpa [set, nextAcc, hb, UInt64.add_comm] using this
  · have hb' : ¬ (env.readU8 (reg 1)).toUInt64 = 255 := by
      intro e; apply hb; exact (u8_toUInt64_eq _ 255 (by decide)).mp e
    rw [halts_iff] at h; simp [step, set, Src.get, jumpTaken, hb'] at h
    iterate 3 (rw [halts_iff] at h; simp [step, set, Src.get, alu64] at h)
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    have := exit_returns (by simp) h
    simpa [set, nextAcc, hb] using this

/-- The entrypoint's account walk (5..11), `k` accounts left in r9: r8 ends at `skipV`, r6, r7, r10 kept. -/
theorem entry_loop (o : Out) : ∀ (k : Nat) (reg : Nat → UInt64) (env : SvmState), (reg 9).toNat = k →
    Halts is ⟨reg, 5, [], env⟩ o →
    ∃ reg' : Nat → UInt64, reg' 8 = skipV env (reg 8) k ∧ reg' 6 = reg 6 ∧ reg' 7 = reg 7 ∧ reg' 10 = reg 10 ∧
      Halts is ⟨reg', 12, [], env⟩ o := by
  intro k
  induction k with
  | zero =>
    intro reg env hr h
    have hz : reg 9 = 0 := UInt64.toNat_inj.mp (by simpa using hr)
    rw [halts_iff] at h; simp [step, Src.get, jumpTaken, hz] at h
    exact ⟨reg, rfl, rfl, rfl, rfl, h⟩
  | succ k ih =>
    intro reg env hr h
    have hz : reg 9 ≠ 0 := by intro e; rw [e] at hr; simp at hr
    rw [halts_iff] at h; simp [step, Src.get, jumpTaken, hz] at h
    rw [halts_iff] at h; simp [step, Src.get, alu64] at h
    obtain ⟨v, env', reg', ⟨hv, he⟩, e0, e6, e7, e8, e9, e10, h⟩ :=
      call_step (by simp) nextCursor_does (by simp) trivial h
    rw [he] at h
    simp [set] at hv e6 e7 e8 e9 e10
    iterate 4 (rw [halts_iff] at h; simp [step, Src.get, alu64, set_apply, e0, e9] at h)
    obtain ⟨reg'', r8, r6, r7, r10, h⟩ := ih _ env (by
      simp only [set_apply]; simp; have := (reg 9).toNat_lt; omega) h
    refine ⟨reg'', ?_, ?_, ?_, ?_, h⟩
    · rw [r8]; simp [set_apply, hv, skipV]
    · rw [r6]; simp [set_apply, e6]
    · rw [r7]; simp [set_apply, e7]
    · rw [r10]; simp [set_apply, e10]

/-- The swap function at 1451 does what `LeanAmm.swap` does, for memories satisfying `H`: called with its four
arguments in r1..r4 on a memory `e` that agrees from the input region up with the source's `s` (and is `s`
otherwise, but for bytes), it returns the source's exit code, and leaves a memory agreeing with the source's from
the input region up. Its program id and instruction (r2, r3) and its eleven accounts (from r1) lie in the input
region (`SwapAccts`; the build and the source keep their stacks at different addresses, so a pointer into the stack
would read different bytes on the two sides), and its frame is the one the entrypoint gives it (r10).

`H` is needed: the token transfers' `sol_invoke_signed_c` hands the whole memory and an invocation of raw
pointers to `s.cpiHandler`, and the build lays out its instruction, account infos and seeds in its own stack
frames, at other addresses than the source's `stackAlloc` buffers. A handler that looks at those addresses, or
at stack bytes, can answer the two differently. `H` is to say the handler sees only what a called program sees:
the accounts (memory from `inputStart` up) and the contents the invocation points to. -/
def SwapRefines (H : SvmState → Prop) : Prop :=
  ∀ (reg : Nat → UInt64) (f : Frame) (e s : SvmState) (o : Out), H s →
    { s with mem := e.mem } = e → AgreeFrom inputStart e s → s.stackSp = 0x200001000 →
    InInput (reg 2) → InInput (reg 3) → SwapAccts s (reg 1) → reg 10 = 0x200002000 →
    Halts is ⟨reg, 1451, [f], e⟩ o →
    ∃ e', Returns is f [] ((LeanAmm.swap (reg 1) (reg 2) (reg 3) (reg 4)).runEntry s).1 e' o ∧
      AgreeFrom inputStart e' ((LeanAmm.swap (reg 1) (reg 2) (reg 3) (reg 4)).runEntry s).2

theorem amm_swap_refines (H : SvmState → Prop) (hS : SwapRefines H) :
    RefinesOn (fun env => SwapIx env ∧ H env) Built.lean_amm LeanAmm.entrypoint := by
  apply refinesOn_of_halts
  intro env env' r0 hl ⟨hp, hH⟩ h
  have hsp := hl.2
  simp only [start, Built.lean_amm_entry] at h
  iterate 5 (rw [halts_iff] at h; simp [step, set_apply, Src.get, alu64, load] at h)
  obtain ⟨reg, r8, r6, r7, r10, hrun⟩ := entry_loop _ _ _ env rfl h
  clear h; have h := hrun; clear hrun
  simp [set_apply] at r8 r6 r7 r10
  rw [entry_swap env hp]
  obtain ⟨hlo, hhi, h2, hix, hprog, hacc⟩ := hp
  rw [show skipV env 17179869192 (env.readU64 17179869184).toNat = ixAt env from rfl] at r8
  generalize ixAt env = c at *
  generalize env.readU64 17179869184 = n at *
  rw [halts_iff] at h; simp [step, Src.get, load, set_apply, r8] at h
  by_cases hl1 : env.readU64 c ≥ 1
  · have h0 : env.readU64 c ≠ 0 := by intro e; rw [e] at hl1; exact absurd hl1 (by decide)
    rw [halts_iff] at h; simp [step, Src.get, jumpTaken, set_apply, h0] at h
    simp only [hl1, ↓reduceIte]
    iterate 5 (rw [halts_iff] at h; simp [step, Src.get, alu64, store, set_apply, r8, r10] at h)
    -- the instruction's first byte, past the entry's two stack words
    have hb : ((env.writeU64 8589938680 (c + 8)).writeU64 8589938672 (c + 8 + env.readU64 c)).readU8 (c + 8) = 2 := by
      simp only [SvmState.readU8]
      have hc8 : (c + 8).toNat = c.toNat + 8 := by rw [UInt64.toNat_add]; simp; omega
      simp [inputStart] at hlo
      rw [Kit.mem_writeU64_outside _ _ _ _ (by decide)
          (Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hc8]; simp; omega))),
        Kit.mem_writeU64_outside _ _ _ _ (by decide) (Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hc8]; simp; omega)))]
      exact h2
    rw [halts_iff] at h; simp [step, Src.get, load, set_apply, r8, r10, hb] at h
    iterate 4 (rw [halts_iff] at h; simp [step, Src.get, jumpTaken, set_apply] at h)
    by_cases hn : n = 11
    · simp only [hn, r6, ↓reduceIte] at h ⊢
      iterate 4 (rw [halts_iff] at h; simp [step, Src.get, load, set_apply, r7, r10, Kit.readU64_writeU64_same,
        Kit.readU64_writeU64_disjoint _ 8589938672 8589938680 _ (by decide) (by decide) (by decide)] at h)
      rw [halts_iff] at h; simp [step, set_apply] at h
      have hag : AgreeFrom inputStart ((env.writeU64 8589938680 (c + 8)).writeU64 8589938672 (c + 8 + env.readU64 c))
          env := ((AgreeFrom.refl _ env).write64_left _ (by decide)).write64_left _ (by decide)
      obtain ⟨e', ⟨reg', e0, -, -, -, -, -, h⟩, hag'⟩ := hS _ _ _ env _ hH rfl hag hsp
        (by simpa [set_apply] using hprog) (by simpa [set_apply] using hix) (by simpa [set_apply, alu64] using hacc)
        (by simp [set_apply, r10]) h
      simp [set_apply, r7] at e0 h
      rw [halts_iff] at h; simp [step, e0] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, AgreeFrom.input hag'.symm⟩
    · simp only [hn, r6, ↓reduceIte] at h ⊢
      iterate 2 (rw [halts_iff] at h; simp [step, set_apply] at h)
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, AgreeFrom.input (((AgreeFrom.refl _ env).write64_right _ (by decide)).write64_right _ (by decide))⟩
  · have h0 : env.readU64 c = 0 := by
      rw [GE.ge, UInt64.le_iff_toNat_le] at hl1; apply UInt64.toNat_inj.mp; simp at hl1 ⊢; omega
    rw [halts_iff] at h; simp [step, Src.get, jumpTaken, set_apply, h0] at h
    simp only [hl1, ↓reduceIte]
    iterate 4 (rw [halts_iff] at h; simp [step, Src.get, set_apply] at h)
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ _ => rfl⟩

end Spec.Amm
