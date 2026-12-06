import LaunchpadProofs.Sweep
import LaunchpadProofs.Arith

/-!
# A curve trade's accounts

`tradeAccounts_ok`: the eleven accounts of a Buy or Sell (user, pool, authority, mint, wSOL mint, the two vaults,
the user's two token accounts, Token-2022, SPL Token) are the next eleven of the input walk, none a duplicate;
the user signed; the pool is this program's; the two token programs are what they must be; and the authority,
the two mints and the two vaults are the ones the pool records.
-/

namespace LaunchpadProofs

open LeanSVM LeanSVM.CPI Kit Launchpad LeanAmm

set_option linter.unusedSimpArgs false

/-- Token-2022's id, as four words. -/
def token2022Key : UInt64 × UInt64 × UInt64 × UInt64 := (TOKEN_2022_W0, TOKEN_2022_W1, TOKEN_2022_W2, TOKEN_2022_W3)

/-- What `tradeAccounts` checks of the eleven accounts. -/
structure TradeOk (s : SvmState) (progId : Ptr) (t : Trade) : Prop where
  nonDup : ∀ a ∈ [t.user, t.pool, t.auth, t.mint, t.wsolMint, t.vaultA, t.vaultB, t.userA, t.userB, t.tok22,
    t.tokenProg], s.readU8 a = 0xFF
  signed : s.readU8 (t.user + 1) ≠ 0
  poolOk : PoolOk s t.pool progId
  tok22 : key s (t.tok22 + 8) = token2022Key
  tokenProg : key s (t.tokenProg + 8) = tokenProgramKey
  authRec : key s (t.pool + 88 + 176) = key s (t.auth + 8)
  mintRec : key s (t.pool + 88 + 16) = key s (t.mint + 8)
  wsolRec : key s (t.pool + 88 + 48) = key s (t.wsolMint + 8)
  vaultARec : key s (t.pool + 88 + 80) = key s (t.vaultA + 8)
  vaultBRec : key s (t.pool + 88 + 112) = key s (t.vaultB + 8)

/-- The trade accounts the walk gives, from the first (the user). -/
def walkTrade (s : SvmState) (user : Ptr) : Trade :=
  let w := Spec.skipV s user
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10⟩

theorem tradeAccounts_ok {a0 progId : Ptr} {s s' : SvmState} {t : Trade}
    (h : tradeAccounts a0 progId s = .ok t s') : s' = s ∧ t = walkTrade s a0 ∧ TradeOk s progId t := by
  unfold tradeAccounts nextDistinct AccountView.requireNonDup Launchpad.checkPool checkToken2022 checkTokenProg
    keyIs requireRecorded AccountView.isWritable AccountView.isSigner AccountView.ownerPtr AccountView.dataLen
    AccountView.dataPtr AccountView.keyPtr loadU64 at h
  run_simp at h
  simp only [ite_err_ok, SvmStep.ok.injEq, ABI.nonDupMarker, Launchpad.offMagic, Launchpad.offAuth,
    Launchpad.offMintA, Launchpad.offMintB, Launchpad.offVaultA, Launchpad.offVaultB, UInt64.add_zero,
    Bool.and_eq_true] at h
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, sg, pw, po, pl, pm, ⟨⟨⟨j0, j1⟩, j2⟩, j3⟩,
    ⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, ra, rm, rw, rva, rvb, rfl, rfl⟩ := h
  simp only [beq_iff_eq] at j0 j1 j2 j3 k0 k1 k2 k3
  refine ⟨rfl, rfl, ?_, sg, ⟨⟨po, pl, pm⟩, pw⟩, by simp only [walkTrade, key, token2022Key, j0, j1, j2, j3],
    by simp only [walkTrade, key, tokenProgramKey, k0, k1, k2, k3], ra, rm, rw, rva, rvb⟩
  intro a ha
  simp only [walkTrade, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (first | exact n0 | exact n1 | exact n2 | exact n3 | exact n4 | exact n5 | exact n6 | exact n7 | exact n8 | exact n9 | exact n10)

end LaunchpadProofs
