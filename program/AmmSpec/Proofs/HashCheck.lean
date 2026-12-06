import Spec.Loops
import AmmSpec.Built.hashcheck
import Examples.HashCheck

/-!
# lean-svm's HashCheck: its build does what its Lean source says

`hashcheck_refines`: on every input, whenever the instructions of build/lsvm/build/hashcheck.so finish,
`Examples.HashCheck.entrypoint` exits with the same code and leaves the accounts as they do. The first program
proven with stack buffers and system calls (sol_sha256, sol_get_clock_sysvar): the source's buffers are where the
build's are, and both sides call the same definitions.
-/

set_option linter.unusedSimpArgs false

namespace Spec.Proofs
open LeanSVM

set_option hygiene false in
macro "hc_sym" stop:term : tactic => `(tactic| repeat' (first | split at h | (rw [halts_step $stop] at h; rotate_left; simp; simp [step, set, load, store, Src.get, alu64, jumpTaken, syscall, sysSha256, sysGetClock] at h)))

set_option hygiene false in
macro "hc_sym2" : tactic => `(tactic| repeat' (first | split at h | (rw [halts_step 100000] at h; rotate_left; simp; simp [step, set, load, store, Src.get, alu64, jumpTaken, syscall, sysSha256, sysGetClock, r6, r10, hc] at h)))

set_option hygiene false in
macro "hc_leaf" : tactic => `(tactic| simp_all (config := { implicitDefEqProofs := false }) [bind_apply, solanaBind_apply, andThen_ok, andThen_err, UInt64.not_lt, UInt64.not_le, UInt64.add_assoc, UInt64.add_comm, fold_lits,
  store, Examples.HashCheck.entrypoint, Input.parse1, sha256, sysSha256, getClock, sysGetClock, stackAlloc, rawStackAlloc,
  storeU64, rawStoreU8, Input.numAccounts, Input.firstAccount, SolanaM.runEntry, Pure.pure,
  SolanaM.pure, SolanaM.require, SolanaM.fail, rawLoadU64, rawLoadU8, rawStoreU64, inputStart, nextCursor_eq,
  AccountView.isWritable, AccountView.ownerPtr, AccountView.dataPtr, AccountView.dataLen, AccountView.writeDataU64,
  log, sysLog, pubkeyEq, loadU64, ABI.accIsWritableOffset, ABI.accOwnerOffset, ABI.accDataLenOffset,
  ABI.accDataOffset, Err.notEnoughAccountKeys, skipAccounts_eq', writeU8_mem, writeU16_mem, writeU32_mem,
  writeU64_mem, writeBytes_mem, readU64_mem, readSliceVec_mem, readBytes_mem])

set_option maxRecDepth 20000 in
theorem hashcheck_loop : SkipLoopAt Built.hashcheckIs 16 29 1 2 3 := by
  exact ⟨Built.hashcheckIs_16, Built.hashcheckIs_17, Built.hashcheckIs_18, Built.hashcheckIs_19, Built.hashcheckIs_20, Built.hashcheckIs_21, Built.hashcheckIs_22, Built.hashcheckIs_23, Built.hashcheckIs_24, Built.hashcheckIs_25, Built.hashcheckIs_26, Built.hashcheckIs_27, Built.hashcheckIs_28⟩

set_option maxRecDepth 200000 in
set_option Elab.async false in
set_option maxErrors 1000 in
set_option maxHeartbeats 40000000 in
/-- After the accounts are found. -/
theorem hashcheck_after (env env' : SvmState) (r0 : UInt64) (hsp : env.stackSp = 0x200001000)
    (hn0 : env.readU64 0x400000000 ≠ 0)
    (reg : Nat → UInt64) (h6 : reg 6 = 0x400000000) (h10 : reg 10 = 0x200001000)
    (h1 : reg 1 = env.readU64 0x400000000 + 18446744073709551615) (h3 : reg 3 = nextAcc env 0x400000008)
    (h : Halts Built.hashcheckIs ⟨reg, 16, [], env⟩ (.exit r0 env')) :
    ((Examples.HashCheck.entrypoint inputStart).runEntry env).fst = r0 ∧
    ∀ a, a ≥ inputStart → ((Examples.HashCheck.entrypoint inputStart).runEntry env).snd.mem a = env'.mem a := by
  have hn : ¬ env.readU64 0x400000000 < 1 := by
    rw [UInt64.lt_iff_toNat_lt]; intro hlt; apply hn0; apply UInt64.toNat_inj.mp; simp at hlt ⊢; omega
  have hsub : env.readU64 0x400000000 + 18446744073709551615 = env.readU64 0x400000000 - 1 := by
    rw [UInt64.lt_iff_toNat_lt] at hn
    apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add, UInt64.toNat_sub_of_le]
    · have := (env.readU64 0x400000000).toNat_lt; simp at hn ⊢; omega
    · rw [UInt64.le_iff_toNat_le]; simp at hn ⊢; omega
  obtain ⟨reg', hc, hp, h'⟩ := skip_loop hashcheck_loop (by decide) (by decide) (by decide) _ _ _ _ _ rfl h
  clear h; have h := h'; clear h'
  have r6 := hp 6 (by decide) (by decide) (by decide)
  have r10 := hp 10 (by decide) (by decide) (by decide)
  rw [h6] at r6; rw [h10] at r10
  rw [h3, h1, hsub] at hc
  clear hp h1 h3 h6 h10
  hc_sym2
  all_goals (obtain ⟨rfl, rfl⟩ := h; hc_leaf)

set_option maxHeartbeats 8000000 in
theorem hashcheck_refines : Refines Built.hashcheck Examples.HashCheck.entrypoint := by
  apply refines_of_halts
  intro env env' r0 hl h
  have hsp := hl.2
  simp only [start, Built.hashcheck_entry] at h
  rw [Built.hashcheck_insns] at h
  hc_sym 16
  all_goals (first | (obtain ⟨rfl, rfl⟩ := h; hc_leaf) | (
    apply hashcheck_after env env' r0 hsp (by assumption) _ (by simp [set]) (by simp [set]) (by simp [set])
      (by simp_all [set, nextAcc, UInt64.add_comm]) h))
end Spec.Proofs

