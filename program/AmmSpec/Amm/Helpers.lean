import AmmSpec.Amm.Entry

/-!
# The AMM build's helper functions

Each `*_does` theorem: the function of build/lean_amm.so at that index, as `CallDoes` (its value and memory
as functions of its arguments), matched to the source's function by a `*_src` theorem of the same form.
-/

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

set_option hygiene false in
/-- Steps a callee to its `exit` (then `h : Returns ..`), splitting at each branch. -/
macro "callee_sym" n:num : tactic => `(tactic| repeat' (first
  | (replace h := exit_returns ?hx h; case hx => simp)
  | split at h
  | (rw [halts_step $n] at h; rotate_left; simp; simp [step, set_apply, Src.get, alu64, mov32_ones, load, jumpTaken, *] at h)))

/-- Two public keys equal, word by word, as lean-svm's `pubkeyEq` compares them. -/
def keyEq (s : SvmState) (p q : UInt64) : Bool :=
  s.readU64 p == s.readU64 q && s.readU64 (p + 8) == s.readU64 (q + 8) &&
    s.readU64 (p + 16) == s.readU64 (q + 16) && s.readU64 (p + 24) == s.readU64 (q + 24)

theorem pubkeyEq_src (s : SvmState) (p q : UInt64) : pubkeyEq p q s = .ok (keyEq s p q) s := by
  unfold pubkeyEq keyEq
  simp only [↓bind_apply, rawLoadU64, andThen_ok]
  by_cases h0 : s.readU64 p = s.readU64 q <;> simp [h0, Pure.pure, SolanaM.pure] <;>
  by_cases h1 : s.readU64 (p + 8) = s.readU64 (q + 8) <;> simp [h1, Pure.pure, SolanaM.pure] <;>
  by_cases h2 : s.readU64 (p + 16) = s.readU64 (q + 16) <;> simp [h2, Pure.pure, SolanaM.pure]

/-- lean-svm's `pubkeyEq` (169..194): 1 if the keys at r1 and r2 are equal, 0 if not. -/
theorem pubkeyEq_does :
    CallDoes is 169 0 (fun _ _ => True)
      (fun reg env v env' => v = (if keyEq env (reg 1) (reg 2) then 1 else 0) ∧ env' = env) := by
  intro reg f fs env o _ _ h
  callee_sym 100000
  all_goals (refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩; simp only [set_apply] at h; simp at h; simp [keyEq, *])

/-- The pool's record at `off` is the key of `acc`. -/
def recorded (s : SvmState) (pool acc off : UInt64) : Bool := keyEq s (pool + 88 + off) (acc + 8)

theorem requireRecorded_src (s : SvmState) (pool acc off : UInt64) :
    LeanAmm.requireRecorded pool acc off s =
      if recorded s pool acc off then .ok () s else .err Err.invalidAccountData s := by
  unfold LeanAmm.requireRecorded recorded
  simp only [↓bind_apply, AccountView.dataPtr, AccountView.keyPtr, pubkeyEq_src, andThen_ok, SolanaM.require,
    ABI.accDataOffset, ABI.accKeyOffset]
  split <;> rfl

/-- `requireRecorded` (927..937): 0 if the pool at r1 recorded at offset r3 the key of the account at r2. -/
theorem requireRecorded_does :
    CallDoes is 927 2 (fun _ _ => True) (fun reg env v env' =>
      v = (if recorded env (reg 1) (reg 2) (reg 3) then 0 else Err.invalidAccountData) ∧ env' = env) := by
  intro reg f fs env o hd _ h
  have hd' : ¬ 62 ≤ fs.length := by omega
  callee_sym 169
  obtain ⟨v, env', ⟨hv, rfl⟩, reg', e0, -, -, -, -, -, h⟩ := pubkeyEq_does _ _ (f :: fs) env o (by simp; omega) trivial h
  simp [set_apply] at hv
  callee_sym 100000
  all_goals (refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩; simp only [set_apply] at h; simp at h; simpa [recorded, *] using h)

/-- What `checkPool` answers: 0, or the error it fails with. -/
def poolCheck (s : SvmState) (pool prog : UInt64) : UInt64 :=
  if s.readU8 (pool + 2) = 0 then Err.invalidAccountData
  else if !keyEq s (pool + 40) prog then Err.illegalOwner
  else if s.readU64 (pool + 80) ≠ 256 then Err.invalidAccountData
  else if s.readU64 (pool + 88) ≠ LeanAmm.magic then Err.uninitializedAccount
  else 0

theorem checkPool_src (s : SvmState) (pool prog : UInt64) :
    LeanAmm.checkPool pool prog s = if poolCheck s pool prog = 0 then .ok () s else .err (poolCheck s pool prog) s := by
  unfold LeanAmm.checkPool poolCheck
  simp only [↓bind_apply, AccountView.isWritable, AccountView.ownerPtr, AccountView.dataLen, AccountView.dataPtr,
    rawLoadU8, rawLoadU64, loadU64, pubkeyEq_src, andThen_ok, Pure.pure, SolanaM.pure, ABI.accIsWritableOffset,
    ABI.accOwnerOffset, ABI.accDataLenOffset, ABI.accDataOffset, UInt64.add_zero]
  by_cases h0 : s.readU8 (pool + 2) = 0 <;> by_cases h1 : keyEq s (pool + 40) prog <;>
  by_cases h2 : s.readU64 (pool + 80) = 256 <;> by_cases h3 : s.readU64 (pool + 88) = LeanAmm.magic <;>
  simp [h0, h1, h2, h3, SolanaM.require, SolanaM.fail, SolanaM.pure, andThen_ok, andThen_err, Err.invalidAccountData,
    Err.illegalOwner, Err.uninitializedAccount, pubkeyEq_src]

/-- `checkPool` (902..926): the pool at r1, the program's key at r2. -/
theorem checkPool_does :
    CallDoes is 902 2 (fun _ _ => True) (fun reg env v env' => v = poolCheck env (reg 1) (reg 2) ∧ env' = env) := by
  intro reg f fs env o hd _ h
  have hd' : ¬ 62 ≤ fs.length := by omega
  callee_sym 169
  all_goals try (obtain ⟨v, env', ⟨hv, rfl⟩, reg', e0, e6, -, -, -, -, h⟩ :=
    pubkeyEq_does _ _ (f :: fs) env o (by simp; omega) trivial h; simp [set_apply] at hv e6; callee_sym 100000)
  all_goals (refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩; simp only [set_apply] at h; simp at h; simpa [poolCheck, *] using h)

theorem nextDistinct_src (s : SvmState) (acc : UInt64) :
    LeanAmm.nextDistinct acc s =
      if s.readU8 (nextAcc s acc) = 0xFF then .ok (nextAcc s acc) s else .err Err.invalidAccountData s := by
  unfold LeanAmm.nextDistinct
  simp only [↓bind_apply, nextCursor_eq, andThen_ok, AccountView.requireNonDup, rawLoadU8]
  by_cases h : s.readU8 (nextAcc s acc) = 0xFF <;>
    simp [h, SolanaM.require, SolanaM.fail, SolanaM.pure, Pure.pure, andThen_ok, andThen_err, ABI.nonDupMarker]

/-- `nextDistinct` (83..93): the account after the one at r1, stored at r2, if it is a full one. -/
theorem nextDistinct_does :
    CallDoes is 83 2 (fun _ _ => True) (fun reg env v env' =>
      if env.readU8 (nextAcc env (reg 1)) = 0xFF then v = 0 ∧ env' = env.writeU64 (reg 2) (nextAcc env (reg 1))
      else v = Err.invalidAccountData ∧ env' = env) := by
  intro reg f fs env o hd _ h
  have hd' : ¬ 62 ≤ fs.length := by omega
  callee_sym 71
  obtain ⟨v, env', ⟨hv, rfl⟩, reg', e0, e6, -, -, -, -, h⟩ :=
    nextCursor_does _ _ (f :: fs) env o (by simp; omega) trivial h
  simp [set_apply] at hv e6
  subst hv
  by_cases hb : env'.readU8 (nextAcc env' (reg 1)) = 0xFF
  · have hb' : (env'.readU8 (nextAcc env' (reg 1))).toUInt64 = 255 := by rw [hb]; rfl
    callee_sym 100000
    all_goals (refine ⟨_, _, ?_, h⟩; simp [set_apply, hb, store, e6])
  · have hb' : ¬ (env'.readU8 (nextAcc env' (reg 1))).toUInt64 = 255 := by
      intro e; apply hb; exact (u8_toUInt64_eq _ 255 (by decide)).mp e
    callee_sym 100000
    all_goals (refine ⟨_, _, ?_, h⟩; simp [set_apply, hb])

/-- The account at `acc` is the SPL Token or the Token-2022 program (its key, word by word). -/
def tokenProg (s : SvmState) (acc : UInt64) : Bool :=
  let w0 := s.readU64 (acc + 8); let w1 := s.readU64 (acc + 16)
  let w2 := s.readU64 (acc + 24); let w3 := s.readU64 (acc + 32)
  (w0 == CPI.TOKEN_PROG_W0 && w1 == CPI.TOKEN_PROG_W1 && w2 == CPI.TOKEN_PROG_W2 && w3 == CPI.TOKEN_PROG_W3) ||
  (w0 == CPI.TOKEN_2022_W0 && w1 == CPI.TOKEN_2022_W1 && w2 == CPI.TOKEN_2022_W2 && w3 == CPI.TOKEN_2022_W3)

theorem checkTokenOr2022Prog_src (s : SvmState) (acc : UInt64) :
    CPI.checkTokenOr2022Prog acc s =
      if tokenProg s acc then .ok () s else .err Err.incorrectProgramId s := by
  unfold CPI.checkTokenOr2022Prog tokenProg
  simp only [↓bind_apply, AccountView.keyPtr, loadU64, rawLoadU64, andThen_ok, ABI.accKeyOffset, UInt64.add_zero,
    SolanaM.require, UInt64.add_assoc, UInt64.reduceAdd]
  split <;> rfl

/-- `checkTokenOr2022Prog` (94..168): 0 if the account at r1 is a token program. -/
theorem checkTokenOr2022Prog_does :
    CallDoes is 94 0 (fun _ _ => True) (fun reg env v env' =>
      v = (if tokenProg env (reg 1) then 0 else Err.incorrectProgramId) ∧ env' = env) := by
  intro reg f fs env o _ _ h
  callee_sym 100000
  all_goals (refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩; simp only [set_apply] at h; simp at h; refine Returns.congr_v ?_ h; simp [tokenProg, CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2,
    CPI.TOKEN_PROG_W3, CPI.TOKEN_2022_W0, CPI.TOKEN_2022_W1, CPI.TOKEN_2022_W2, CPI.TOKEN_2022_W3, Err.incorrectProgramId, *])

end Spec.Amm
