import Spec.Loops
import AmmSpec.Built.vault
import Examples.Vault

/-!
# lean-svm's Vault: its build does what its Lean source says

`vault_refines`: on every input, whenever the instructions of build/lsvm/build/vault.so finish,
`Examples.Vault.entrypoint` exits with the same code and leaves the accounts as they do.
-/

set_option linter.unusedSimpArgs false

namespace Spec.Proofs
open LeanSVM

set_option hygiene false in
macro "sym" stop:term : tactic => `(tactic| repeat' (first | split at h | (rw [halts_step $stop] at h; rotate_left; simp; simp [step, set, load, store, Src.get, alu64, jumpTaken, syscall] at h)))

set_option hygiene false in
macro "sym2" : tactic => `(tactic| repeat' (first | split at h | (rw [halts_step 100000] at h; rotate_left; simp; simp [step, set, load, store, Src.get, alu64, jumpTaken, syscall, r1, r3, r4, hc] at h)))

theorem add_fffd {n : UInt64} (h : ¬ n < 3) : n + 18446744073709551613 = n - 3 := by
  rw [UInt64.lt_iff_toNat_lt] at h
  apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add, UInt64.toNat_sub_of_le]
  · have := n.toNat_lt; simp at h ⊢; omega
  · rw [UInt64.le_iff_toNat_le]; simp at h ⊢; omega

set_option hygiene false in
macro "vault_leaf" : tactic => `(tactic| simp_all [← UInt64.not_lt, UInt64.add_assoc, UInt64.add_comm, fold_lits,
  store, Examples.Vault.entrypoint, Examples.Vault.transferLamports, Input.parse3,
  Input.numAccounts, Input.firstAccount, SolanaM.runEntry, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
  SolanaM.require, SolanaM.fail, rawLoadU64, rawLoadU8, rawStoreU64, inputStart, nextCursor_eq, AccountView.isWritable,
  AccountView.isSigner, AccountView.ownerPtr, AccountView.keyPtr, AccountView.dataPtr, AccountView.dataLen,
  AccountView.lamports, AccountView.setLamports, checkedSub64, log, sysLog,
  pubkeyEq, checkedAdd64, loadU8, loadU64, ABI.accIsWritableOffset, ABI.accIsSignerOffset, ABI.accOwnerOffset,
  add_fffd, ABI.accKeyOffset, ABI.accDataLenOffset, ABI.accDataOffset, ABI.accLamportsOffset, Err.notEnoughAccountKeys,
  skipAccounts_eq'])

theorem vault_loop : SkipLoopAt Built.vaultIs 33 46 2 6 5 := by
  unfold SkipLoopAt; simp only [Nat.reduceAdd, Built.vaultIs_33, Built.vaultIs_34, Built.vaultIs_35, Built.vaultIs_36, Built.vaultIs_37, Built.vaultIs_38, Built.vaultIs_39, Built.vaultIs_40, Built.vaultIs_41, Built.vaultIs_42, Built.vaultIs_43, Built.vaultIs_44, Built.vaultIs_45, and_self]

set_option maxErrors 1000 in
set_option maxHeartbeats 40000000 in
/-- After the accounts are found: the rest of the run, once, whatever the cursors are. -/
theorem vault_after (env env' : SvmState) (r0 : UInt64) (hn : ¬ env.readU64 0x400000000 < 3)
    (reg : Nat → UInt64) (h1 : reg 1 = 0x400000000) (h2 : reg 2 = env.readU64 0x400000000 + 18446744073709551613)
    (h4 : reg 4 = nextAcc env 0x400000008) (h3 : reg 3 = nextAcc env (reg 4)) (h5 : reg 5 = nextAcc env (reg 3))
    (h : Halts Built.vaultIs ⟨reg, 33, [], env⟩ (.exit r0 env')) :
    ((Examples.Vault.entrypoint inputStart).runEntry env).fst = r0 ∧
    ∀ a, a ≥ inputStart → ((Examples.Vault.entrypoint inputStart).runEntry env).snd.mem a = env'.mem a := by
  obtain ⟨reg', hc, hp, h⟩ := skip_loop vault_loop (by decide) (by decide) (by decide) _ _ _ _ _ rfl h
  have r1 := hp 1 (by decide) (by decide) (by decide)
  have r3 := hp 3 (by decide) (by decide) (by decide)
  have r4 := hp 4 (by decide) (by decide) (by decide)
  rw [h1] at r1
  rw [h5, h3, h4, h2, add_fffd hn] at hc; rw [h3, h4] at r3; rw [h4] at r4
  clear hp h1 h2 h3 h4 h5
  sym2
  all_goals (obtain ⟨rfl, rfl⟩ := h; vault_leaf)

set_option maxHeartbeats 8000000 in
theorem vault_refines : Refines Built.vault Examples.Vault.entrypoint := by
  apply refines_of_halts
  intro env env' r0 _ h
  simp only [start, Built.vault_entry] at h
  rw [Built.vault_insns] at h
  sym 33
  all_goals (try (
    apply vault_after env env' r0 (by assumption) _ (by simp [set]) (by simp [set])
      (by simp_all [set, nextAcc, UInt64.add_comm]) (by simp_all [set, nextAcc, UInt64.add_comm])
      (by simp_all [set, nextAcc, UInt64.add_comm]) h))
  all_goals (obtain ⟨rfl, rfl⟩ := h; vault_leaf)
end Spec.Proofs
