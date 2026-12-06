import AmmSpec.Amm.CheckMint
import AmmSpec.Amm.LiqHelpers

/-!
# The AMM build's checks for opening a pool

`checkVault` (401), `checkLpMint` (463) and `pubkeyCopy` (513), as `CallDoes`, matched to the source by `*_src`.
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

theorem u32e0 (x : UInt32) : x.toUInt64 = 0 ↔ x = 0 := by
  constructor
  · intro h; apply UInt32.toNat_inj.mp; have := congrArg UInt64.toNat h; simpa using this
  · intro h; rw [h]; rfl
theorem u32e1 (x : UInt32) : x.toUInt64 = 1 ↔ x = 1 := by
  constructor
  · intro h; apply UInt32.toNat_inj.mp; have := congrArg UInt64.toNat h; simpa using this
  · intro h; rw [h]; rfl

/-- What `checkVault` answers: 0, or the error it fails with. -/
def vaultCode (s : SvmState) (v mint tp auth : UInt64) : UInt64 :=
  if !keyEq s (v + 40) (tp + 8) then Err.illegalOwner
  else if s.readU64 (v + 80) < 165 then Err.invalidAccountData
  else if !keyEq s (v + 88) (mint + 8) then Err.invalidAccountData
  else if !keyEq s (v + 120) (auth + 8) then Err.invalidAccountData
  else if s.readU64 (v + 152) ≠ 0 then Err.invalidAccountData
  else if s.readU32 (v + 160) ≠ 0 then Err.invalidAccountData
  else if s.readU8 (v + 196) ≠ 1 then Err.invalidAccountData
  else if s.readU32 (v + 217) ≠ 0 then Err.invalidAccountData
  else 0

theorem checkVault_src (s : SvmState) (v mint tp auth : UInt64) :
    LeanAmm.checkVault v mint tp auth s =
      if vaultCode s v mint tp auth = 0 then .ok () s else .err (vaultCode s v mint tp auth) s := by
  unfold LeanAmm.checkVault vaultCode
  have g1 : (165 ≤ s.readU64 (v + 80)) ↔ ¬ s.readU64 (v + 80) < 165 := UInt64.not_lt.symm
  by_cases h0 : keyEq s (v + 40) (tp + 8) = true <;>
  by_cases h1 : s.readU64 (v + 80) < 165 <;>
  by_cases h2 : keyEq s (v + 88) (mint + 8) = true <;>
  by_cases h3 : keyEq s (v + 120) (auth + 8) = true <;>
  by_cases h4 : s.readU64 (v + 152) = 0 <;>
  by_cases h5 : s.readU32 (v + 160) = 0 <;>
  by_cases h6 : s.readU8 (v + 196) = 1 <;>
  by_cases h7 : s.readU32 (v + 217) = 0 <;>
  simp (config := { implicitDefEqProofs := false }) only [↓bind_apply, AccountView.ownerPtr, AccountView.keyPtr,
    AccountView.dataLen, AccountView.dataPtr, rawLoadU8, rawLoadU32, rawLoadU64, loadU8, loadU32, loadU64,
    pubkeyEq_src, andThen_ok, andThen_err, SolanaM.require, fail_apply, spure_apply, ABI.accOwnerOffset,
    ABI.accKeyOffset, ABI.accDataLenOffset, ABI.accDataOffset, UInt64.add_assoc, UInt64.reduceAdd, h0, h1, h2, h3,
    h4, h5, h6, h7, g1, GE.ge, decide_eq_true_eq, beq_iff_eq, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ite_true, ite_false, not_true_eq_false, not_false_eq_true, ne_eq, Pure.pure, Err.illegalOwner,
    Err.invalidAccountData] <;> first | rfl | simp

/-- `checkVault` (401..462): the vault at r1, its mint at r2, the token program at r3, the authority at r4. -/
theorem checkVault_does :
    CallDoes is 401 2 (fun _ _ => True) (fun reg env v env' =>
      v = vaultCode env (reg 1) (reg 2) (reg 3) (reg 4) ∧ env' = env) := by
  intro reg f fs env o hd _ h
  have hd' : ¬ 62 ≤ fs.length := by omega
  callee_sym 169
  obtain ⟨v1, env1, ⟨hv1, rfl⟩, reg1, a0, a6, a7, a8, a9, a10, h⟩ :=
    pubkeyEq_does _ _ (f :: fs) env o (by simp; omega) trivial h
  simp [set_apply] at hv1 a6 a7 a8
  callee_sym 169
  all_goals try (obtain ⟨v2, env2, ⟨hv2, rfl⟩, reg2, b0, b6, b7, b8, b9, b10, h⟩ := pubkeyEq_does _ _ (f :: fs) _ o (by simp; omega) trivial h; simp [set_apply] at hv2 b6 b7 b8; callee_sym 169)
  all_goals try (obtain ⟨v3, env3, ⟨hv3, rfl⟩, reg3, c0, c6, c7, c8, c9, c10, h⟩ := pubkeyEq_does _ _ (f :: fs) _ o (by simp; omega) trivial h; simp [set_apply] at hv3 c6 c7 c8; callee_sym 100000)
  all_goals (refine ⟨_, _, ⟨?_, rfl⟩, h⟩; simp only [set_apply] at *; simp_all [vaultCode, u32e0, u32e1, Err.illegalOwner,
    Err.invalidAccountData, ← UInt64.not_lt])

/-- What `checkLpMint` answers: 0, or the error it fails with. -/
def lpCode (s : SvmState) (lp tp auth : UInt64) : UInt64 :=
  if !keyEq s (lp + 40) (tp + 8) then Err.illegalOwner
  else if s.readU64 (lp + 80) ≠ 82 then Err.invalidAccountData
  else if s.readU32 (lp + 88) ≠ 1 then Err.invalidAccountData
  else if !keyEq s (lp + 92) (auth + 8) then Err.invalidAccountData
  else if s.readU64 (lp + 124) ≠ 0 then Err.invalidAccountData
  else if s.readU8 (lp + 133) ≠ 1 then Err.uninitializedAccount
  else if s.readU32 (lp + 134) ≠ 0 then Err.invalidAccountData
  else 0

theorem checkLpMint_src (s : SvmState) (lp tp auth : UInt64) :
    LeanAmm.checkLpMint lp tp auth s =
      if lpCode s lp tp auth = 0 then .ok () s else .err (lpCode s lp tp auth) s := by
  unfold LeanAmm.checkLpMint lpCode
  by_cases h0 : keyEq s (lp + 40) (tp + 8) = true <;>
  by_cases h1 : s.readU64 (lp + 80) = 82 <;>
  by_cases h2 : s.readU32 (lp + 88) = 1 <;>
  by_cases h3 : keyEq s (lp + 92) (auth + 8) = true <;>
  by_cases h4 : s.readU64 (lp + 124) = 0 <;>
  by_cases h5 : s.readU8 (lp + 133) = 1 <;>
  by_cases h6 : s.readU32 (lp + 134) = 0 <;>
  simp (config := { implicitDefEqProofs := false }) only [↓bind_apply, AccountView.ownerPtr, AccountView.keyPtr,
    AccountView.dataLen, AccountView.dataPtr, rawLoadU8, rawLoadU32, rawLoadU64, loadU8, loadU32, loadU64,
    pubkeyEq_src, andThen_ok, andThen_err, SolanaM.require, fail_apply, spure_apply, ABI.accOwnerOffset,
    ABI.accKeyOffset, ABI.accDataLenOffset, ABI.accDataOffset, UInt64.add_assoc, UInt64.reduceAdd, UInt64.add_zero,
    h0, h1, h2, h3, h4, h5, h6, decide_eq_true_eq, beq_iff_eq, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ite_true, ite_false, not_true_eq_false, not_false_eq_true, ne_eq, Pure.pure, Err.illegalOwner,
    Err.invalidAccountData, Err.uninitializedAccount] <;> first | rfl | simp

/-- `checkLpMint` (463..512): the LP mint at r1, the token program at r2, the authority at r3. -/
theorem checkLpMint_does :
    CallDoes is 463 2 (fun _ _ => True) (fun reg env v env' =>
      v = lpCode env (reg 1) (reg 2) (reg 3) ∧ env' = env) := by
  intro reg f fs env o hd _ h
  have hd' : ¬ 62 ≤ fs.length := by omega
  callee_sym 169
  obtain ⟨v1, env1, ⟨hv1, rfl⟩, reg1, a0, a6, a7, a8, a9, a10, h⟩ :=
    pubkeyEq_does _ _ (f :: fs) env o (by simp; omega) trivial h
  simp [set_apply] at hv1 a6 a7 a8
  callee_sym 169
  all_goals try (obtain ⟨v2, env2, ⟨hv2, rfl⟩, reg2, b0, b6, b7, b8, b9, b10, h⟩ := pubkeyEq_does _ _ (f :: fs) _ o (by simp; omega) trivial h; simp [set_apply] at hv2 b6 b7 b8; callee_sym 100000)
  all_goals (refine ⟨_, _, ⟨?_, rfl⟩, h⟩; simp only [set_apply] at *; simp_all [lpCode, u32e0, u32e1, Err.illegalOwner,
    Err.invalidAccountData, Err.uninitializedAccount])

/-- The four words of the key at `src` copied to `dst` (lean-svm's `pubkeyCopy`). -/
def keyCopy (s : SvmState) (dst src : UInt64) : SvmState :=
  let s1 := s.writeU64 dst (s.readU64 src)
  let s2 := s1.writeU64 (dst + 8) (s1.readU64 (src + 8))
  let s3 := s2.writeU64 (dst + 16) (s2.readU64 (src + 16))
  s3.writeU64 (dst + 24) (s3.readU64 (src + 24))

/-- `pubkeyCopy` (513..522): copies the key at r2 to r1. -/
theorem pubkeyCopy_does :
    CallDoes is 513 0 (fun _ _ => True) (fun reg env v env' => v = 0 ∧ env' = keyCopy env (reg 1) (reg 2)) := by
  intro reg f fs env o _ _ h
  callee_sym 100000
  refine ⟨_, _, ⟨?_, ?_⟩, h⟩
  · simp [set_apply]
  · simp [set_apply, store, keyCopy, UInt64.add_comm]

theorem pubkeyCopy_src (s : SvmState) (dst src : UInt64) : pubkeyCopy dst src s = .ok () (keyCopy s dst src) := by
  unfold pubkeyCopy keyCopy
  simp only [↓bind_apply, loadU64, storeU64, rawLoadU64, rawStoreU64, andThen_ok, UInt64.add_zero]

end Spec.Amm
