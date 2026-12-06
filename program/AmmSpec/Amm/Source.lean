import Spec.Lemmas
import Spec.Calls
import LeanAmm.Program

/-!
# The AMM's source, up to the instruction's own function

`entry_swap`: with instruction byte 2, `LeanAmm.entrypoint` is its checks of the instruction's length and of
the number of accounts, then `LeanAmm.swap`, on the memory it was given.
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

/-- Where the instruction's length is: after the accounts, walked as lean-svm walks them from 0x400000008. -/
def ixAt (env : SvmState) : UInt64 := skipV env 0x400000008 (env.readU64 0x400000000).toNat

/-- An address in the input region, with 16 MiB before the end of memory (room for an account's fields and data). -/
def InInput (a : UInt64) : Prop := inputStart.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 24 < 2 ^ 64

/-- The first eleven accounts from `a0`, walked as lean-svm walks them, lie in the input region, each with at most
10 MiB of data (Solana's limit). The bound is asked at a duplicate entry too, where the word
read is the next entry's: inputs with a duplicate before an account holding over 10 MiB of lamports are left out
(AmmFinal.lean). -/
def SwapAccts (s : SvmState) (a0 : UInt64) : Prop :=
  ∀ k ≤ 10, InInput (skipV s a0 k) ∧ (s.readU64 (skipV s a0 k + 80)).toNat ≤ 10485760

/-- A swap: the instruction's first byte, after the 8-byte length that follows the accounts, is 2, and the
instruction, the program id after it and the accounts lie in the input region (as they do for every input the
runtime lays out: the walk only moves up from 0x400000008 by account sizes, which are small). -/
def SwapIx (env : SvmState) : Prop :=
  inputStart.toNat ≤ (ixAt env).toNat ∧ (ixAt env).toNat + 9 ≤ 2 ^ 64 ∧ env.readU8 (ixAt env + 8) = 2 ∧
    InInput (ixAt env + 8) ∧ InInput (ixAt env + 8 + env.readU64 (ixAt env)) ∧ SwapAccts env 0x400000008

theorem entry_swap (env : SvmState) (hp : SwapIx env) :
    (LeanAmm.entrypoint inputStart).runEntry env =
      if (env.readU64 (ixAt env)) ≥ 1 then
        if env.readU64 0x400000000 = 11 then
          (LeanAmm.swap 0x400000008 (ixAt env + 8 + env.readU64 (ixAt env)) (ixAt env + 8)
            (env.readU64 (ixAt env))).runEntry env
        else (Err.notEnoughAccountKeys, env)
      else (Err.invalidInstructionData, env) := by
  unfold LeanAmm.entrypoint
  have h2 : env.readU8 (ixAt env + 8) = 2 := hp.2.2.1
  unfold ixAt at h2 ⊢
  simp only [SolanaM.runEntry, ↓bind_apply, Input.parseIxOnly, Input.numAccounts, Input.firstAccount, rawLoadU64,
    andThen_ok, skipAccounts_eq', Pure.pure, SolanaM.pure, inputStart, UInt64.reduceAdd, loadU8, rawLoadU8, UInt64.add_zero, h2]
  generalize env.readU64 17179869184 = n at *
  generalize skipV env 17179869192 n.toNat = c at *
  by_cases hl : env.readU64 c ≥ 1
  · by_cases hn : n = 11
    · simp [SolanaM.require, hl, hn, h2, SolanaM.pure, andThen_ok]
    · simp [SolanaM.require, hl, hn, h2, SolanaM.pure, SolanaM.fail, andThen_ok, andThen_err]
  · simp [SolanaM.require, hl, SolanaM.fail, andThen_err]

end Spec.Amm
