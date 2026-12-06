import AmmSpec.Amm.Entry

/-!
# The AMM build refuses what its source refuses

`amm_refused_refines`: on every input whose instruction is empty, whose first byte is no instruction (5 to 255),
or which passes another number of accounts than its instruction takes, build/lean_amm.so refines
`LeanAmm.entrypoint`: both refuse with the same error and change nothing in the input region. No CPI is made, so
nothing is assumed of the handler.
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

/-- An input the AMM refuses before reading any account: the instruction (found by walking the accounts as
lean-svm walks them) lies in the input region, and it is empty, or its first byte is 5 or more, or the number of
accounts is not the one its instruction takes (11, 14, 11, 14, 12 for 0 to 4). -/
def RefusedIx (env : SvmState) : Prop :=
  inputStart.toNat ≤ (ixAt env).toNat ∧ (ixAt env).toNat + 9 ≤ 2 ^ 64 ∧
    (env.readU64 (ixAt env) = 0 ∨ 5 ≤ env.readU8 (ixAt env + 8) ∨
      (env.readU8 (ixAt env + 8) = 0 ∧ env.readU64 0x400000000 ≠ 11) ∨
      (env.readU8 (ixAt env + 8) = 1 ∧ env.readU64 0x400000000 ≠ 14) ∨
      (env.readU8 (ixAt env + 8) = 2 ∧ env.readU64 0x400000000 ≠ 11) ∨
      (env.readU8 (ixAt env + 8) = 3 ∧ env.readU64 0x400000000 ≠ 14) ∨
      (env.readU8 (ixAt env + 8) = 4 ∧ env.readU64 0x400000000 ≠ 12))

theorem entry_eval (env : SvmState) :
    (LeanAmm.entrypoint inputStart).runEntry env =
      if env.readU64 (ixAt env) ≥ 1 then
        if env.readU8 (ixAt env + 8) = 0 then
          (if env.readU64 0x400000000 = 11 then (LeanAmm.openPool 0x400000008 (ixAt env + 8 + env.readU64 (ixAt env))
            (ixAt env + 8) (env.readU64 (ixAt env))).runEntry env else (Err.notEnoughAccountKeys, env))
        else if env.readU8 (ixAt env + 8) = 1 then
          (if env.readU64 0x400000000 = 14 then (LeanAmm.deposit 0x400000008 (ixAt env + 8 + env.readU64 (ixAt env))
            (ixAt env + 8) (env.readU64 (ixAt env))).runEntry env else (Err.notEnoughAccountKeys, env))
        else if env.readU8 (ixAt env + 8) = 2 then
          (if env.readU64 0x400000000 = 11 then (LeanAmm.swap 0x400000008 (ixAt env + 8 + env.readU64 (ixAt env))
            (ixAt env + 8) (env.readU64 (ixAt env))).runEntry env else (Err.notEnoughAccountKeys, env))
        else if env.readU8 (ixAt env + 8) = 3 then
          (if env.readU64 0x400000000 = 14 then (LeanAmm.withdraw 0x400000008 (ixAt env + 8 + env.readU64 (ixAt env))
            (ixAt env + 8) (env.readU64 (ixAt env))).runEntry env else (Err.notEnoughAccountKeys, env))
        else if env.readU8 (ixAt env + 8) = 4 then
          (if env.readU64 0x400000000 = 12 then (LeanAmm.openCurve 0x400000008 (ixAt env + 8 + env.readU64 (ixAt env))
            (ixAt env + 8) (env.readU64 (ixAt env))).runEntry env else (Err.notEnoughAccountKeys, env))
        else (Err.invalidInstructionData, env)
      else (Err.invalidInstructionData, env) := by
  unfold LeanAmm.entrypoint
  unfold ixAt
  simp only [SolanaM.runEntry, ↓bind_apply, Input.parseIxOnly, Input.numAccounts, Input.firstAccount, rawLoadU64,
    andThen_ok, skipAccounts_eq', Pure.pure, SolanaM.pure, inputStart, UInt64.reduceAdd, loadU8, rawLoadU8, UInt64.add_zero]
  generalize env.readU64 17179869184 = n
  generalize skipV env 17179869192 n.toNat = c
  by_cases hl : env.readU64 c ≥ 1
  · simp only [hl, ↓reduceIte, SolanaM.require, decide_true, andThen_ok]
    by_cases h0 : env.readU8 (c + 8) = 0
    · by_cases hn : n = 11 <;> simp [h0, hn, SolanaM.pure, SolanaM.fail, bind_apply, andThen_ok, andThen_err]
    by_cases h1 : env.readU8 (c + 8) = 1
    · by_cases hn : n = 14 <;> simp [h1, hn, SolanaM.pure, SolanaM.fail, bind_apply, andThen_ok, andThen_err]
    by_cases h2 : env.readU8 (c + 8) = 2
    · by_cases hn : n = 11 <;> simp [h2, hn, SolanaM.pure, SolanaM.fail, bind_apply, andThen_ok, andThen_err]
    by_cases h3 : env.readU8 (c + 8) = 3
    · by_cases hn : n = 14 <;> simp [h3, hn, SolanaM.pure, SolanaM.fail, bind_apply, andThen_ok, andThen_err]
    by_cases h4 : env.readU8 (c + 8) = 4
    · by_cases hn : n = 12 <;> simp [h4, hn, SolanaM.pure, SolanaM.fail, bind_apply, andThen_ok, andThen_err]
    simp [h0, h1, h2, h3, h4, SolanaM.pure, SolanaM.fail, bind_apply, andThen_ok, andThen_err]
  · simp [SolanaM.require, hl, SolanaM.fail, andThen_err]

/-- The entrypoint's two stack words (at `0x200001ff8` and `0x200001ff0`) leave the instruction's first byte. -/
theorem refused_byte (env : SvmState) {c : UInt64} (hlo : inputStart.toNat ≤ c.toNat) (hhi : c.toNat + 9 ≤ 2 ^ 64)
    (v w : UInt64) : ((env.writeU64 8589938680 v).writeU64 8589938672 w).readU8 (c + 8) = env.readU8 (c + 8) := by
  simp only [SvmState.readU8]
  have hc8 : (c + 8).toNat = c.toNat + 8 := by rw [UInt64.toNat_add]; simp; omega
  simp [inputStart] at hlo
  rw [Kit.mem_writeU64_outside _ _ _ _ (by decide)
      (Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hc8]; simp; omega))),
    Kit.mem_writeU64_outside _ _ _ _ (by decide) (Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hc8]; simp; omega)))]

/-- **The build refines its source on every refused input**: with an empty instruction, an unknown first byte (5 to
255), or another number of accounts than the instruction takes, both return the same error and the build leaves
the input region as it was. -/
theorem amm_refused_refines : RefinesOn RefusedIx Built.lean_amm LeanAmm.entrypoint := by
  apply refinesOn_of_halts
  intro env env' r0 hl hp h
  simp only [start, Built.lean_amm_entry] at h
  iterate 5 (rw [halts_iff] at h; simp [step, set_apply, Src.get, alu64, load] at h)
  obtain ⟨reg, r8, r6, r7, r10, hrun⟩ := entry_loop _ _ _ env rfl h
  clear h; have h := hrun; clear hrun
  simp [set_apply] at r8 r6 r7 r10
  rw [entry_eval env]
  obtain ⟨hlo, hhi, hcase⟩ := hp
  have hbyte := refused_byte env hlo hhi
  rw [show skipV env 17179869192 (env.readU64 17179869184).toNat = ixAt env from rfl] at r8
  generalize ixAt env = c at *
  generalize env.readU64 17179869184 = n at *
  generalize env.readU8 (c + 8) = t at *
  have hag : AgreeFrom inputStart env ((env.writeU64 8589938680 (c + 8)).writeU64 8589938672 (c + 8 + env.readU64 c)) :=
    ((AgreeFrom.refl _ env).write64_right _ (by decide)).write64_right _ (by decide)
  rw [halts_iff] at h; simp [step, Src.get, load, set_apply, r8] at h
  by_cases hl1 : env.readU64 c ≥ 1
  · have h0 : env.readU64 c ≠ 0 := by intro e; rw [e] at hl1; exact absurd hl1 (by decide)
    rw [halts_iff] at h; simp [step, Src.get, jumpTaken, set_apply, h0] at h
    simp only [hl1, ↓reduceIte]
    iterate 5 (rw [halts_iff] at h; simp [step, Src.get, alu64, store, set_apply, r8, r10] at h)
    rw [halts_iff] at h; simp [step, Src.get, load, set_apply, r8, r10, hbyte] at h
    have hc : t ≥ 5 ∨ (t = 0 ∧ n ≠ 11) ∨ (t = 1 ∧ n ≠ 14) ∨ (t = 2 ∧ n ≠ 11) ∨ (t = 3 ∧ n ≠ 14) ∨
        (t = 4 ∧ n ≠ 12) := by
      rcases hcase with e | e | e | e | e | e | e
      · exact absurd e h0
      all_goals (first | exact Or.inl e | simp_all)
    rcases hc with ht | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩
    · have t0 : t ≠ 0 := by intro e; subst e; exact absurd ht (by decide)
      have t1 : t ≠ 1 := by intro e; subst e; exact absurd ht (by decide)
      have t2 : t ≠ 2 := by intro e; subst e; exact absurd ht (by decide)
      have t3 : t ≠ 3 := by intro e; subst e; exact absurd ht (by decide)
      have t4 : t ≠ 4 := by intro e; subst e; exact absurd ht (by decide)
      have u0 : t.toUInt64 ≠ 0 := fun e => t0 (UInt8.toNat_inj.mp (by have := congrArg UInt64.toNat e; simpa using this))
      have u1 : t.toUInt64 ≠ 1 := fun e => t1 (UInt8.toNat_inj.mp (by have := congrArg UInt64.toNat e; simpa using this))
      have u2 : t.toUInt64 ≠ 2 := fun e => t2 (UInt8.toNat_inj.mp (by have := congrArg UInt64.toNat e; simpa using this))
      have u3 : t.toUInt64 ≠ 3 := fun e => t3 (UInt8.toNat_inj.mp (by have := congrArg UInt64.toNat e; simpa using this))
      have u4 : t.toUInt64 ≠ 4 := fun e => t4 (UInt8.toNat_inj.mp (by have := congrArg UInt64.toNat e; simpa using this))
      iterate 9 (rw [halts_iff] at h; simp [step, Src.get, jumpTaken, set_apply, t0, t1, t2, t3, t4, u0, u1, u2, u3,
        u4] at h)
      obtain ⟨rfl, rfl⟩ := h
      simp only [t0, t1, t2, t3, t4, ↓reduceIte]
      exact ⟨rfl, AgreeFrom.input hag⟩
    all_goals
      simp only [hn, ↓reduceIte]
      repeat (rw [halts_iff] at h; simp [step, Src.get, jumpTaken, set_apply, r6, hn] at h)
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, AgreeFrom.input hag⟩
  · have h0 : env.readU64 c = 0 := by
      rw [GE.ge, UInt64.le_iff_toNat_le] at hl1; apply UInt64.toNat_inj.mp; simp at hl1 ⊢; omega
    rw [halts_iff] at h; simp [step, Src.get, jumpTaken, set_apply, h0] at h
    simp only [hl1, ↓reduceIte]
    iterate 4 (rw [halts_iff] at h; simp [step, Src.get, set_apply] at h)
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ _ => rfl⟩

end Spec.Amm
