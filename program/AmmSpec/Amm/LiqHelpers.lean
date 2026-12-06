import AmmSpec.Amm.MintProof

/-!
# More helper functions of the AMM build: the SPL Token and System program checks

`checkTokenProg` (208) and `checkSystemProg` (195), as `CallDoes`, matched to the source's by `*_src`.
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

/-- The account at `acc` is the SPL Token program (its key, word by word). -/
def splToken (s : SvmState) (acc : UInt64) : Bool :=
  s.readU64 (acc + 8) == CPI.TOKEN_PROG_W0 && s.readU64 (acc + 16) == CPI.TOKEN_PROG_W1 &&
    s.readU64 (acc + 24) == CPI.TOKEN_PROG_W2 && s.readU64 (acc + 32) == CPI.TOKEN_PROG_W3

theorem checkTokenProg_src (s : SvmState) (acc : UInt64) :
    CPI.checkTokenProg acc s = if splToken s acc then .ok () s else .err Err.incorrectProgramId s := by
  unfold CPI.checkTokenProg splToken
  simp only [↓bind_apply, AccountView.keyPtr, loadU64, rawLoadU64, andThen_ok, ABI.accKeyOffset, UInt64.add_zero,
    SolanaM.require, UInt64.add_assoc, UInt64.reduceAdd]
  split <;> rfl

/-- `checkTokenProg` (208..228): 0 if the account at r1 is the SPL Token program. -/
theorem checkTokenProg_does :
    CallDoes is 208 0 (fun _ _ => True) (fun reg env v env' =>
      v = (if splToken env (reg 1) then 0 else Err.incorrectProgramId) ∧ env' = env) := by
  intro reg f fs env o _ _ h
  callee_sym 100000
  all_goals (refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩; simp only [set_apply] at h; simp at h; refine Returns.congr_v ?_ h; simp [splToken, CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3,
      Err.incorrectProgramId, *])

/-- The account at `acc` is the System program (its key all zero). -/
def sysProgKey (s : SvmState) (acc : UInt64) : Bool :=
  (s.readU64 (acc + 8) ||| s.readU64 (acc + 16) ||| s.readU64 (acc + 24) ||| s.readU64 (acc + 32)) == 0

theorem checkSystemProg_src (s : SvmState) (acc : UInt64) :
    CPI.checkSystemProg acc s = if sysProgKey s acc then .ok () s else .err Err.incorrectProgramId s := by
  unfold CPI.checkSystemProg sysProgKey
  simp only [↓bind_apply, AccountView.keyPtr, loadU64, rawLoadU64, andThen_ok, ABI.accKeyOffset, UInt64.add_zero,
    SolanaM.require, UInt64.add_assoc, UInt64.reduceAdd]
  split <;> rfl

/-- `checkSystemProg` (195..207): 0 if the account at r1 is the System program. -/
theorem checkSystemProg_does :
    CallDoes is 195 0 (fun _ _ => True) (fun reg env v env' =>
      v = (if sysProgKey env (reg 1) then 0 else Err.incorrectProgramId) ∧ env' = env) := by
  intro reg f fs env o _ _ h
  callee_sym 100000
  all_goals (refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩; simp only [set_apply] at h; simp at h; refine Returns.congr_v ?_ h; simp [sysProgKey, Err.incorrectProgramId, *])

section agree
variable {e s : SvmState}

theorem splToken_agree (h : AgreeFrom inputStart e s) {acc : UInt64} (ha : InInput acc) :
    splToken e acc = splToken s acc := by
  unfold splToken
  have h8 := inIn_add ha 8 (by decide); have h16 := inIn_add ha 16 (by decide)
  have h24 := inIn_add ha 24 (by decide); have h32 := inIn_add ha 32 (by decide)
  rw [readU64_agree h h8.1 (by omega), readU64_agree h h16.1 (by omega), readU64_agree h h24.1 (by omega),
    readU64_agree h h32.1 (by omega)]

theorem sysProgKey_agree (h : AgreeFrom inputStart e s) {acc : UInt64} (ha : InInput acc) :
    sysProgKey e acc = sysProgKey s acc := by
  unfold sysProgKey
  have h8 := inIn_add ha 8 (by decide); have h16 := inIn_add ha 16 (by decide)
  have h24 := inIn_add ha 24 (by decide); have h32 := inIn_add ha 32 (by decide)
  rw [readU64_agree h h8.1 (by omega), readU64_agree h h16.1 (by omega), readU64_agree h h24.1 (by omega),
    readU64_agree h h32.1 (by omega)]

theorem splToken_w64 {p : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) {acc : UInt64} (ha : InInput acc) :
    splToken (e.writeU64 p v) acc = splToken e acc := splToken_agree (ag64 hp v) ha

theorem sysProgKey_w64 {p : UInt64} (hp : p.toNat + 8 ≤ inputStart.toNat) (v : UInt64) {acc : UInt64}
    (ha : InInput acc) : sysProgKey (e.writeU64 p v) acc = sysProgKey e acc := sysProgKey_agree (ag64 hp v) ha

end agree

end Spec.Amm
