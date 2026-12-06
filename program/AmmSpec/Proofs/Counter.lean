import Spec.Lemmas
import AmmSpec.Built.counter
import Examples.Counter

/-!
# lean-svm's Counter: its build does what its Lean source says

`counter_refines`: on every input (any number of accounts, every instruction), whenever the instructions of
build/lsvm/build/counter.so (`Spec.Built.counter`) finish, `Examples.Counter.entrypoint` exits with the same code
and leaves the accounts as they do. The proof steps through both sides; the bytecode's loop over the accounts
after the first is `counter_loop`, by induction on how many there are.
-/

namespace Spec.Proofs
open LeanSVM

/-- The bytecode's loop over the accounts after the first (instructions 15 to 27) ends where `skipAccounts` does. -/
theorem counter_loop (o : Out) : ∀ (n : Nat) (reg : Nat → UInt64) (frames : List Frame) (env : SvmState),
    (reg 2).toNat = n → Halts Built.counter.insns ⟨reg, 15, frames, env⟩ o →
    ∃ reg', reg' 4 = skipV env (reg 4) n ∧ (∀ i, i ≠ 2 → i ≠ 3 → i ≠ 4 → reg' i = reg i) ∧
      Halts Built.counter.insns ⟨reg', 28, frames, env⟩ o := by
  intro n
  induction n with
  | zero =>
    intro reg frames env hr h
    have h0 : reg 2 = 0 := UInt64.toNat_inj.mp (by simpa using hr)
    rw [Built.counter_insns, halts_iff] at h
    simp [step, Src.get, jumpTaken, h0] at h
    exact ⟨reg, rfl, fun _ _ _ _ => rfl, by rw [Built.counter_insns]; exact h⟩
  | succ n ih =>
    intro reg frames env hr h
    have h0 : reg 2 ≠ 0 := by intro h; rw [h] at hr; simp at hr
    rw [Built.counter_insns] at h
    have hdup := u8_toUInt64_eq (env.readU8 (reg 4)) 255 (by decide)
    by_cases hd : env.readU8 (reg 4) = 0xFF
    · have hd' : (env.readU8 (reg 4)).toUInt64 = 255 := hdup.mpr hd
      iterate 10 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, h0, hd'] at h)
      rw [← Built.counter_insns] at h
      have hn : (reg 2 + 18446744073709551615).toNat = n := by
        rw [UInt64.toNat_add]; have := (reg 2).toNat_lt; simp; omega
      obtain ⟨reg', h4, hpres, hh⟩ := ih _ frames env (by simpa [set] using hn) h
      refine ⟨reg', ?_, ?_, hh⟩
      · rw [h4]; simp [set, skipV, nextAcc, hd]
      · intro i h2 h3 h4'; rw [hpres i h2 h3 h4']; simp [set, h2, h3, h4']
    · have hd' : (env.readU8 (reg 4)).toUInt64 ≠ 255 := fun e => hd (hdup.mp e)
      iterate 9 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, h0, hd'] at h)
      rw [← Built.counter_insns] at h
      have hn : (reg 2 + 18446744073709551615).toNat = n := by
        rw [UInt64.toNat_add]; have := (reg 2).toNat_lt; simp; omega
      obtain ⟨reg', h4, hpres, hh⟩ := ih _ frames env (by simpa [set] using hn) h
      refine ⟨reg', ?_, ?_, hh⟩
      · rw [h4]; simp [set, skipV, nextAcc, hd]
      · intro i h2 h3 h4'; rw [hpres i h2 h3 h4']; simp [set, h2, h3, h4']

/-- The source's own steps, for `simp`. -/
macro "src_simp" : tactic => `(tactic| simp_all [← UInt64.not_lt, UInt64.add_assoc, UInt64.add_comm, fold_lits, store, Examples.Counter.entrypoint, Examples.Counter.processCounter, Input.parse1,
  Input.numAccounts, Input.firstAccount, SolanaM.runEntry, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
  SolanaM.require, SolanaM.fail, rawLoadU64, rawLoadU8, rawStoreU64, inputStart, nextCursor_eq, AccountView.isWritable,
  AccountView.isSigner, AccountView.ownerPtr, AccountView.dataLen, AccountView.readDataU64, AccountView.writeDataU64,
  pubkeyEq, checkedAdd64, loadU8, loadU64, ABI.accIsWritableOffset, ABI.accIsSignerOffset, ABI.accOwnerOffset,
  ABI.accDataLenOffset, ABI.accDataOffset, Err.notEnoughAccountKeys, skipAccounts_eq'])

set_option maxHeartbeats 4000000 in
theorem counter_refines : Refines Built.counter Examples.Counter.entrypoint := by
  apply refines_of_halts
  intro env env' r0 _ h
  simp only [start] at h
  rw [Built.counter_insns] at h
  revert h; intro h
  have hdup := u8_toUInt64_eq (env.readU8 0x400000008) 255 (by decide)
  by_cases hn : env.readU64 0x400000000 < 1
  · have hn' : ¬ (1 ≤ env.readU64 0x400000000) := by
      rw [UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at hn; simpa using hn
    iterate 4 (rw [halts_iff] at h; simp [step, set, load, Src.get, jumpTaken, hn] at h)
    obtain ⟨rfl, rfl⟩ := h
    src_simp
  · have hn' : 1 ≤ env.readU64 0x400000000 := by
      rw [UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at hn; simp at hn ⊢; omega
    have after : ∀ reg : Nat → UInt64, reg 1 = 0x400000000 → reg 2 = env.readU64 0x400000000 + 18446744073709551615 →
        reg 4 = nextAcc env 0x400000008 → Halts Built.counter.insns ⟨reg, 15, [], env⟩ (.exit r0 env') →
        ((Examples.Counter.entrypoint inputStart).runEntry env).fst = r0 ∧
        ∀ a, a ≥ inputStart → ((Examples.Counter.entrypoint inputStart).runEntry env).snd.mem a = env'.mem a := by
      intro reg h1 h2 h4 h
      obtain ⟨reg', h4', hp, h⟩ := counter_loop _ _ reg [] env rfl h
      have r1 : reg' 1 = 0x400000000 := by rw [hp 1 (by decide) (by decide) (by decide), h1]
      have hsub : env.readU64 0x400000000 + 18446744073709551615 = env.readU64 0x400000000 - 1 := by
        apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ hn']; simp
        rw [UInt64.le_iff_toNat_le] at hn'; have := (env.readU64 0x400000000).toNat_lt; simp at hn'; omega
      rw [h4, h2, hsub] at h4'
      clear h1 h2 h4 hp
      rw [Built.counter_insns] at h
      repeat' (first | split at h | (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, r1, h4'] at h))
      all_goals (obtain ⟨rfl, rfl⟩ := h; src_simp)
      all_goals done
    by_cases hd : env.readU8 0x400000008 = 0xFF
    · have hd' : (env.readU8 0x400000008).toUInt64 = 255 := hdup.mpr hd
      iterate 12 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, hn, hd'] at h)
      rw [← Built.counter_insns] at h
      exact after _ (by simp [set]) (by simp [set]) (by simp [set, nextAcc, hd, UInt64.add_comm]) h
    · have hd' : (env.readU8 0x400000008).toUInt64 ≠ 255 := fun e => hd (hdup.mp e)
      iterate 10 (rw [halts_iff] at h; simp [step, set, load, Src.get, alu64, jumpTaken, hn, hd'] at h)
      rw [← Built.counter_insns] at h
      exact after _ (by simp [set]) (by simp [set]) (by simp [set, nextAcc, hd]) h
end Spec.Proofs
