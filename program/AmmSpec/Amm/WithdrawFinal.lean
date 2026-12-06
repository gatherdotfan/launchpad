import AmmSpec.Amm.WithdrawP1
import AmmSpec.Amm.SwapFinal

/-!
# The AMM build refines its source on every withdrawal

`amm_withdraw_refines_cpi`: build/lean_amm.so refines `LeanAmm.entrypoint` on every withdrawal input
(`WithdrawIx`) whose CPI handler sees only what a called program sees (`CpiSeesContents`) and leaves accounts with at
most 10 MiB of data (`CpiLensBounded`).
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

/-- A withdrawal: the instruction's first byte is 3, and the instruction, the program id after it and the fourteen
accounts lie in the input region, each account with at most 10 MiB of data (as for `SwapIx`). -/
def WithdrawIx (env : SvmState) : Prop :=
  inputStart.toNat ≤ (ixAt env).toNat ∧ (ixAt env).toNat + 9 ≤ 2 ^ 64 ∧ env.readU8 (ixAt env + 8) = 3 ∧
    InInput (ixAt env + 8) ∧ InInput (ixAt env + 8 + env.readU64 (ixAt env)) ∧ AcctsN env 0x400000008 13

theorem entry_withdraw (env : SvmState) (hp : WithdrawIx env) :
    (LeanAmm.entrypoint inputStart).runEntry env =
      if (env.readU64 (ixAt env)) ≥ 1 then
        if env.readU64 0x400000000 = 14 then
          (LeanAmm.withdraw 0x400000008 (ixAt env + 8 + env.readU64 (ixAt env)) (ixAt env + 8)
            (env.readU64 (ixAt env))).runEntry env
        else (Err.notEnoughAccountKeys, env)
      else (Err.invalidInstructionData, env) := by
  unfold LeanAmm.entrypoint
  have h2 : env.readU8 (ixAt env + 8) = 3 := hp.2.2.1
  unfold ixAt at h2 ⊢
  simp only [SolanaM.runEntry, ↓bind_apply, Input.parseIxOnly, Input.numAccounts, Input.firstAccount, rawLoadU64,
    andThen_ok, skipAccounts_eq', Pure.pure, SolanaM.pure, inputStart, UInt64.reduceAdd, loadU8, rawLoadU8, UInt64.add_zero, h2]
  generalize env.readU64 17179869184 = n at *
  generalize skipV env 17179869192 n.toNat = c at *
  by_cases hl : env.readU64 c ≥ 1
  · by_cases hn : n = 14
    · simp [SolanaM.require, hl, hn, h2, SolanaM.pure, andThen_ok]
    · simp [SolanaM.require, hl, hn, h2, SolanaM.pure, SolanaM.fail, andThen_ok, andThen_err]
  · simp [SolanaM.require, hl, SolanaM.fail, andThen_err]


theorem amm_withdraw_refines (H : SvmState → Prop) (hS : WithdrawRefines H) :
    RefinesOn (fun env => WithdrawIx env ∧ H env) Built.lean_amm LeanAmm.entrypoint := by
  apply refinesOn_of_halts
  intro env env' r0 hl ⟨hp, hH⟩ h
  have hsp := hl.2
  simp only [start, Built.lean_amm_entry] at h
  iterate 5 (rw [halts_iff] at h; simp [step, set_apply, Src.get, alu64, load] at h)
  obtain ⟨reg, r8, r6, r7, r10, hrun⟩ := entry_loop _ _ _ env rfl h
  clear h; have h := hrun; clear hrun
  simp [set_apply] at r8 r6 r7 r10
  rw [entry_withdraw env hp]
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
    have hb : ((env.writeU64 8589938680 (c + 8)).writeU64 8589938672 (c + 8 + env.readU64 c)).readU8 (c + 8) = 3 := by
      simp only [SvmState.readU8]
      have hc8 : (c + 8).toNat = c.toNat + 8 := by rw [UInt64.toNat_add]; simp; omega
      simp [inputStart] at hlo
      rw [Kit.mem_writeU64_outside _ _ _ _ (by decide)
          (Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hc8]; simp; omega))),
        Kit.mem_writeU64_outside _ _ _ _ (by decide) (Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hc8]; simp; omega)))]
      exact h2
    rw [halts_iff] at h; simp [step, Src.get, load, set_apply, r8, r10, hb] at h
    iterate 5 (rw [halts_iff] at h; simp [step, Src.get, jumpTaken, set_apply] at h)
    by_cases hn : n = 14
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


theorem amm_withdraw_refines_cpi :
    RefinesOn (fun env => WithdrawIx env ∧ CpiSeesContents env.cpiHandler ∧ CpiLensBounded env.cpiHandler)
      Built.lean_amm LeanAmm.entrypoint :=
  amm_withdraw_refines _ withdraw_refines

end Spec.Amm
