import AmmSpec.Amm.Helpers
import Spec.Cpi
import Kit.TokenCall

/-!
# The AMM build's token transfer

lean-svm's `tokenTransferChecked` and `tokenTransferCheckedSigned` share one outlined function,
`cpiExecTransferChecked`: in build/lean_amm.so it is at 523, and it writes each of its four account infos with
`writeAccountInfo` (229).
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

local notation "is" => Built.lean_amm.insns

/-- The 56-byte `SolAccountInfo` of the account at `acc`, written at `p` (lean-svm's `writeAccountInfo`). -/
def writeInfo (s : SvmState) (p acc : UInt64) : SvmState :=
  ((((((((s.writeU64 p (acc + 8)).writeU64 (p + 8) (acc + 72)).writeU64 (p + 16) (s.readU64 (acc + 80))).writeU64
    (p + 24) (acc + 88)).writeU64 (p + 32) (acc + 40)).writeU64 (p + 40) 0).writeU8 (p + 48)
    (s.readU8 (acc + 1))).writeU8 (p + 49) (s.readU8 (acc + 2))).writeU8 (p + 50) (s.readU8 (acc + 3))

theorem writeAccountInfo_src (s : SvmState) (p acc : UInt64) :
    CPI.writeAccountInfo p acc s = .ok () (writeInfo s p acc) := by
  unfold CPI.writeAccountInfo writeInfo
  simp only [↓bind_apply, AccountView.dataLen, AccountView.keyPtr, AccountView.dataPtr, AccountView.ownerPtr,
    rawLoadU8, rawLoadU64, storeU64, storeU8, rawStoreU64, rawStoreU8, andThen_ok, ABI.accDataLenOffset,
    ABI.accIsSignerOffset, ABI.accIsWritableOffset, ABI.accIsExecutableOffset, ABI.accKeyOffset,
    ABI.accLamportsOffset, ABI.accDataOffset, ABI.accOwnerOffset, UInt64.add_zero]

/-- `writeAccountInfo` (229..250): the info of the account at r2, at r1. -/
theorem writeAccountInfo_does :
    CallDoes is 229 0 (fun _ _ => True) (fun reg env v env' => v = 0 ∧ env' = writeInfo env (reg 1) (reg 2)) := by
  intro reg f fs env o _ _ h
  callee_sym 100000
  refine ⟨_, _, ⟨?_, ?_⟩, h⟩
  · simp [set_apply]
  · simp [set_apply, store, writeInfo, UInt64.add_comm]

/-- The result code of a source run (0 on success). -/
def code {α : Type} : SvmStep α → UInt64
  | .ok _ _ => 0
  | .err c _ => c

/-- The state after a source run. -/
def after {α : Type} : SvmStep α → SvmState
  | .ok _ s => s
  | .err _ s => s

/-- The signer seeds at `sig` read the same whatever the memory holds in `[lo, hi)`: every address `seedView`
reads (the seeds array, each seed's pointer and length, the seed bytes) lies outside it. -/
def SeedsOutside (mem : UInt64 → UInt8) (sig lo hi : UInt64) : Prop :=
  ∀ m' : UInt64 → UInt8, (∀ a : UInt64, a.toNat < lo.toNat ∨ hi.toNat ≤ a.toNat → m' a = mem a) →
    seedView m' sig 1 = seedView mem sig 1

/-- The function at 523 does what the source's `cpiExecTC` does: called with the token program in r1, the four
accounts' words at r2 (below the callee's frame; each account with at most 10 MiB of data), the amount in r3, the decimals in r4 and the signer seeds in r5,
on a memory `env` agreeing from `inputStart` up with the source's `s` (whose `cpiExecTC` reads its four accounts at
`accs` and its seeds at `sig`, with the same contents), it returns the source's code and leaves a memory agreeing
with the source's from `inputStart` up, and every byte below its frame as it was. The seeds, when there are any, must not lie where either side writes its
frame (`SeedsOutside`): the build writes `[r10 − 384, r10)` (its frame and five spilled words below it), the source
`[stackSp − 344, stackSp)`. -/
def TransferRefines : Prop :=
  ∀ (reg : Nat → UInt64) (f : Frame) (fs : List Frame) (env s : SvmState) (o : Out) (accs sig : UInt64),
    fs.length + 2 < 64 → CpiSeesContents s.cpiHandler → env.cpiHandler = s.cpiHandler →
    AgreeFrom inputStart env s →
    (∀ k : UInt64, k < 4 → env.readU64 (reg 2 + 8 * k) = s.readU64 (accs + 8 * k) ∧
      inputStart.toNat ≤ (s.readU64 (accs + 8 * k)).toNat ∧ (s.readU64 (accs + 8 * k)).toNat + 2 ^ 24 < 2 ^ 64 ∧
      (s.readU64 (s.readU64 (accs + 8 * k) + 80)).toNat ≤ 10485760) →
    (reg 2).toNat + 32 + 4096 ≤ (reg 10).toNat →
    inputStart.toNat ≤ (reg 1).toNat → (reg 1).toNat + 2 ^ 24 < 2 ^ 64 →
    (reg 5 = 0 ↔ sig = 0) →
    (reg 5 ≠ 0 → seedView env.mem (reg 5) 1 = seedView s.mem sig 1 ∧
      SeedsOutside env.mem (reg 5) (reg 10 - 384) (reg 10) ∧ SeedsOutside s.mem sig (s.stackSp - 344) s.stackSp) →
    (reg 10).toNat + 4096 ≤ inputStart.toNat → 4096 ≤ (reg 10).toNat →
    1024 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ inputStart.toNat →
    Halts is ⟨reg, 523, f :: fs, env⟩ o →
    ∃ env', Returns is f fs (code (Kit.cpiExecTC (reg 1) accs (reg 3) (reg 4).toUInt8 sig s)) env' o ∧
      AgreeFrom inputStart env' (after (Kit.cpiExecTC (reg 1) accs (reg 3) (reg 4).toUInt8 sig s)) ∧
      { env with mem := env'.mem } = env' ∧ ∀ x : UInt64, x.toNat + 384 < (reg 10).toNat → env'.mem x = env.mem x

end Spec.Amm
