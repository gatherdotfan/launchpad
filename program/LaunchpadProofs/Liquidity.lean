import LaunchpadProofs.Swap

/-!
# Deposit and Withdraw, whole (Layer 2)

`deposit_ok` and `withdraw_ok`, for the accounts the input walk gives (`walkLiq`: the first twelve in order; side
A's and side B's token programs either the next two accounts or, where those are duplicates, the accounts their
markers name). Both check `LiqOk`: the user signed; the pool is this program's and graduated (AMM phase); SPL Token
is account 12; each side's token program is SPL Token or Token-2022; the authority, the two mints, the two vaults and
the LP mint are the ones the pool records.

Deposit. The first into an empty pool (`FirstDeposit`): both mints belong to the programs given for them, are
initialized and have the recorded decimals; the shares `firstShares maxA maxB` exceed the 1,000 locked; the
maxima went in, those shares less the locked ones were minted to the user. A later one (`LaterDeposit`): lean-amm's
`depositStep` (Layer 1: the shares the smaller of the two proportions, each side's payment the shares' worth rounded
up and at most its maximum, each share's worth in either token no lower). Either way `Deposited`: the user's two
token accounts paid exactly those amounts into the two vaults, the LP supply and the user's LP balance rose by the
shares minted, the record holds the new reserves and share count, nothing else above the stack changed, and the
LP was minted only on a call signed for the pool's authority.

Withdraw. The pool's share count is at least its locked shares (a graduated pool's first liquidity), and the shares
withdrawn at most the difference; lean-amm's `withdrawStep` (each side paid the shares' worth rounded down, at
least its minimum, the locked 1,000 never paid out, each share's worth no lower); `Withdrawn`: the shares were
burned from the user's own LP account, the two vaults paid those amounts to the user, the record holds the new
reserves and count, nothing else above the stack changed, and the vaults paid only on a call signed for the pool's
authority.

Assumed: SPL Token's `TransferChecked`, `MintTo` and `Burn` behave as specified (`Kit.TransferCheckedSpec`,
`Kit.MintToSpec`, `Kit.BurnSpec`), Token-2022's `TransferChecked` for the two mints, which have a property `P` of
their own data (`MintLocal`); Agave's signer rule for the `signer` parts; the input laid out as the runtime does
(`LiqLayout`, which `entrypoint_deposit` and `entrypoint_withdraw` derive from `Spec.InputLaidOut`). Not restated:
the value of `firstShares` (an integer square root, left as the program's function), and the result of the walk
over a Token-2022 mint's extensions on the first deposit (shown only to read nothing but the mint).
-/

namespace LaunchpadProofs

open LeanSVM LeanSVM.CPI Kit Launchpad LeanAmm

set_option linter.unusedSimpArgs false

/-- `tokenProgramAt`: the account at `acc` if it is not a duplicate (and SPL Token or Token-2022), else the
account its marker names, of the two it may name. -/
theorem tokenProgramAt_ok {acc a1 a2 r : Ptr} {i1 i2 : UInt8} {s s' : SvmState}
    (h : tokenProgramAt acc i1 a1 i2 a2 s = .ok r s') :
    s' = s ∧ ((s.readU8 acc = 0xFF ∧ r = acc ∧
        (key s (acc + 8) = tokenProgramKey ∨ key s (acc + 8) = token2022Key)) ∨
      (s.readU8 acc ≠ 0xFF ∧ s.readU8 acc = i1 ∧ r = a1) ∨
      (s.readU8 acc ≠ 0xFF ∧ s.readU8 acc ≠ i1 ∧ s.readU8 acc = i2 ∧ r = a2)) := by
  unfold tokenProgramAt checkTokenOr2022Prog AccountView.keyPtr loadU64 at h
  run_simp at h
  have hr : s.readU8 acc = s.mem acc := rfl
  by_cases e1 : s.mem acc = ABI.nonDupMarker
  · simp only [e1, ↓reduceIte] at h
    run_simp at h
    simp only [ite_err_ok, SvmStep.ok.injEq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hk, rfl, rfl⟩ := h
    refine ⟨rfl, Or.inl ⟨by rw [hr]; exact e1, rfl, ?_⟩⟩
    rcases hk with ⟨⟨⟨j0, j1⟩, j2⟩, j3⟩ | ⟨⟨⟨j0, j1⟩, j2⟩, j3⟩
    · left; simp only [key, tokenProgramKey, j0, j1, j2, j3]
    · right; simp only [key, token2022Key, j0, j1, j2, j3]
  · simp only [e1, ↓reduceIte] at h
    by_cases e2 : s.mem acc = i1
    · simp only [e2, ↓reduceIte] at h
      run_simp at h
      simp only [SvmStep.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, Or.inr (Or.inl ⟨by rw [hr]; exact e1, by rw [hr]; exact e2, rfl⟩)⟩
    · simp only [e2, ↓reduceIte] at h
      run_simp at h
      simp only [ite_err_ok, SvmStep.ok.injEq, beq_iff_eq] at h
      obtain ⟨e3, rfl, rfl⟩ := h
      exact ⟨rfl, Or.inr (Or.inr ⟨by rw [hr]; exact e1, by rw [hr]; exact e2, by rw [hr]; exact e3, rfl⟩)⟩

/-- The liquidity accounts the walk gives, from the first (the user): the first twelve in order; side A's token
program the 13th if it is not a duplicate, else SPL Token (the 12th); side B's the 14th if it is not a duplicate,
else the one its marker names (the 12th, or side A's). -/
def walkLiq (s : SvmState) (user : Ptr) : LeanAmm.Liquidity :=
  let w := Spec.skipV s user
  let pA := if s.readU8 (w 12) = 0xFF then w 12 else w 11
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, pA,
    if s.readU8 (w 13) = 0xFF then w 13 else if s.readU8 (w 13) = 11 then w 11 else pA⟩

/-- What `liquidityAccounts` checks of the fourteen accounts and of the pool. -/
structure LiqOk (s : SvmState) (progId : Ptr) (l : LeanAmm.Liquidity) : Prop where
  nonDup : ∀ a ∈ [l.user, l.pool, l.auth, l.mintA, l.mintB, l.vaultA, l.vaultB, l.userA, l.userB, l.lpMint,
    l.userLp, l.tokenProg], s.readU8 a = 0xFF
  signed : s.readU8 (l.user + 1) ≠ 0
  poolOk : PoolOk s l.pool progId
  tokenProg : key s (l.tokenProg + 8) = tokenProgramKey
  progA : key s (l.progA + 8) = tokenProgramKey ∨ key s (l.progA + 8) = token2022Key
  progB : key s (l.progB + 8) = tokenProgramKey ∨ key s (l.progB + 8) = token2022Key
  authRec : key s (l.pool + 88 + 176) = key s (l.auth + 8)
  mintARec : key s (l.pool + 88 + 16) = key s (l.mintA + 8)
  mintBRec : key s (l.pool + 88 + 48) = key s (l.mintB + 8)
  vaultARec : key s (l.pool + 88 + 80) = key s (l.vaultA + 8)
  vaultBRec : key s (l.pool + 88 + 112) = key s (l.vaultB + 8)
  lpMintRec : key s (l.pool + 88 + 144) = key s (l.lpMint + 8)
  amm : s.readU8 (l.pool + 88 + 257) = phaseAmm

theorem walkLiq_eq (s : SvmState) (a0 : Ptr) : walkLiq s a0 =
    ⟨a0, (Spec.nextAcc s a0), (Spec.nextAcc s (Spec.nextAcc s a0)), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))))), if s.readU8 (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))))))))) = 0xFF then (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))))))))) else (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))))), if s.readU8 (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))))))) = 0xFF then (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))))))) else if s.readU8 (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))))))) = 11 then (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))))) else if s.readU8 (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))))))))) = 0xFF then (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))))))))) else (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))))))))⟩ := rfl

set_option maxHeartbeats 4000000 in
/-- `liquidityAccounts` reads only, and returns the walk's accounts, which pass `LiqOk`. -/
theorem liquidityAccounts_ok {a0 progId : Ptr} {s s' : SvmState} {l : LeanAmm.Liquidity}
    (h : Launchpad.liquidityAccounts a0 progId s = .ok l s') : s' = s ∧ l = walkLiq s a0 ∧ LiqOk s progId l := by
  unfold Launchpad.liquidityAccounts nextDistinct AccountView.requireNonDup Launchpad.checkPool
    checkTokenProg requireRecorded AccountView.isWritable AccountView.isSigner AccountView.ownerPtr
    AccountView.dataLen AccountView.dataPtr AccountView.keyPtr loadU64 loadU8 at h
  run_simp at h
  simp only [ite_err_ok, SvmStep.ok.injEq, ABI.nonDupMarker, UInt64.add_zero, Bool.and_eq_true] at h
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, h⟩ := h
  obtain ⟨pA, t1, h1, k1⟩ := bind_ok h
  obtain ⟨e1, hA⟩ := tokenProgramAt_ok h1
  subst t1
  run_simp at k1
  obtain ⟨pB, t2, h2, k2⟩ := bind_ok k1
  obtain ⟨e2, hB⟩ := tokenProgramAt_ok h2
  subst t2
  run_simp at k2
  simp only [ite_err_ok, SvmStep.ok.injEq, ABI.nonDupMarker, Launchpad.offMagic, Launchpad.offAuth,
    Launchpad.offMintA, Launchpad.offMintB, Launchpad.offVaultA, Launchpad.offVaultB, Launchpad.offLpMint,
    UInt64.add_zero, Bool.and_eq_true, offPhase, phaseAmm] at k2
  obtain ⟨sg, pw, po, pl, pm, ⟨⟨⟨j0, j1⟩, j2⟩, j3⟩, ra, rmA, rmB, rva, rvb, rlp, ph, rfl, rfl⟩ := k2
  simp only [beq_iff_eq] at j0 j1 j2 j3
  have hkT : key s ((Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))))) + 8) = tokenProgramKey := by simp only [key, tokenProgramKey, j0, j1, j2, j3]
  have hr : ∀ a, s.readU8 a = s.mem a := fun _ => rfl
  have kA : key s (pA + 8) = tokenProgramKey ∨ key s (pA + 8) = token2022Key := by
    rcases hA with ⟨-, rfl, hk⟩ | ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩
    · exact hk
    · exact Or.inl hkT
    · exact Or.inl hkT
  refine ⟨rfl, ?_, ⟨?_, sg, ⟨⟨po, pl, pm⟩, pw⟩, hkT, kA, ?_, ra, rmA, rmB, rva, rvb, rlp, ph⟩⟩
  · rw [walkLiq_eq]
    rcases hA with ⟨a1, rfl, -⟩ | ⟨a1, a2, rfl⟩ | ⟨a1, a2, a3, rfl⟩ <;>
    rcases hB with ⟨b1, rfl, -⟩ | ⟨b1, b2, rfl⟩ | ⟨b1, b2, b3, rfl⟩ <;>
    simp only [a1, b1, ↓reduceIte] <;> simp_all
  · intro a ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (first | exact n0 | exact n1 | exact n2 | exact n3 | exact n4 | exact n5 | exact n6 | exact n7 | exact n8 | exact n9 | exact n10 | exact n11)
  · rcases hB with ⟨-, rfl, hk⟩ | ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩
    · exact hk
    · exact Or.inl hkT
    · exact kA

/-! ## The reads and the arithmetic -/

theorem load16_ok' {β : Type} {p : Ptr} {f : UInt16 → SolanaM β} {s s' : SvmState} {b : β}
    (h : (rawLoadU16 p >>= f) s = .ok b s') : f (s.readU16 p) s = .ok b s' := h

/-- The walk over a Token-2022 mint's extensions reads only. -/
theorem extensionsHarmless_pure : ∀ (n : Nat) (fuel data off stop : UInt64) (s s' : SvmState) (r : Bool),
    fuel.toNat = n → extensionsHarmless data off stop fuel s = .ok r s' → s' = s := by
  intro n
  induction n with
  | zero =>
    intro fuel data off stop s s' r hf h
    have : fuel = 0 := UInt64.toNat_inj.mp (by simpa using hf)
    subst this
    rw [extensionsHarmless] at h
    simp only [dite_true] at h
    exact (pure_ok h).2
  | succ n ih =>
    intro fuel data off stop s s' r hf h
    rw [extensionsHarmless] at h
    have hne : fuel ≠ 0 := fun e => by subst e; simp at hf
    simp only [hne, dite_false] at h
    split at h
    · exact (pure_ok h).2
    · have h := load16_ok' h
      split at h
      · exact (pure_ok h).2
      · split at h
        · exact (pure_ok h).2
        · have h := load16_ok' h
          exact ih (fuel - 1) data _ stop s s' r (by
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega) h

/-- `checkMint` reads only, and returns the mint's decimals (byte 44 of its data); the mint belongs to the token
program given, and is initialized. -/
theorem checkMint_ok {mint tp : Ptr} {s s' : SvmState} {d : UInt8} (h : checkMint mint tp s = .ok d s') :
    s' = s ∧ d = s.readU8 (mint + 88 + 44) ∧ key s (mint + 40) = key s (tp + 8) ∧
      s.readU8 (mint + 88 + 45) = 1 := by
  unfold checkMint AccountView.ownerPtr AccountView.keyPtr AccountView.dataLen AccountView.readDataU8
    AccountView.dataPtr at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  rw [Kit.pubkeyEq_eq] at h1; simp only [SvmStep.ok.injEq] at h1; obtain ⟨ho, hs⟩ := h1; rw [← hs] at h2
  obtain ⟨_, s1, h1, h3⟩ := bind_ok h2; obtain ⟨hk, hs⟩ := require_ok h1; rw [hs] at h3
  have h4 := load64_ok h3
  obtain ⟨_, s1, h1, h5⟩ := bind_ok h4; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h5
  have h6 := load8_ok h5
  obtain ⟨_, s1, h1, h7⟩ := bind_ok h6; obtain ⟨hi, hs⟩ := require_ok h1; rw [hs] at h7
  dsimp only at h7
  subst ho
  have hk' : key s (mint + 40) = key s (tp + 8) := by
    have := of_decide_eq_true hk; simpa [ABI.accOwnerOffset, ABI.accKeyOffset] using this
  have hi' : s.readU8 (mint + 88 + 45) = 1 := by
    simp only [UInt64.add_assoc, UInt64.reduceAdd]; simpa [ABI.accDataOffset] using hi
  split at h7
  · obtain ⟨_, s1, h1, h8⟩ := bind_ok h7; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h8
    have h9 := load8_ok h8
    obtain ⟨_, s1, h1, h10⟩ := bind_ok h9; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h10
    obtain ⟨_, s1, h1, h11⟩ := bind_ok h10; rw [extensionsHarmless_pure _ _ _ _ _ _ _ _ rfl h1] at h11
    obtain ⟨_, s1, h1, h12⟩ := bind_ok h11; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h12
    simp only [rawLoadU8_apply, SvmStep.ok.injEq] at h12
    exact ⟨h12.2.symm, by rw [← h12.1]; simp [ABI.accDataOffset, UInt64.add_assoc], hk', hi'⟩
  · simp only [rawLoadU8_apply, SvmStep.ok.injEq] at h7
    exact ⟨h7.2.symm, by rw [← h7.1]; simp [ABI.accDataOffset, UInt64.add_assoc], hk', hi'⟩

theorem depositStep_stack {maxA maxB resA resB supply minShares : UInt64}
    {r : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64} {s s' : SvmState} (hsp : 32 ≤ s.stackSp.toNat)
    (h : depositStep maxA maxB resA resB supply minShares s = .ok r s') :
    StackOnly s s' ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 32 := by
  unfold depositStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h; obtain ⟨-, rfl⟩ := require_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨o2, l2⟩ := mulDiv64_stack (by omega) h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨o3, l3⟩ := mulDiv64_stack (by have := o2.2.1; omega) h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3; obtain ⟨-, rfl⟩ := require_ok h4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨o5, l5⟩ := mulDiv64Ceil_stack (by have := o2.2.1; have := o3.2.1; omega) h5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨o6, l6⟩ := mulDiv64Ceil_stack (by have := o2.2.1; have := o3.2.1; have := o5.2.1; omega) h6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok k6; obtain ⟨-, rfl⟩ := require_ok h7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok k7; obtain ⟨-, -, rfl⟩ := Kit.checkedAdd64_ok h8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok k8; obtain ⟨-, -, rfl⟩ := Kit.checkedAdd64_ok h9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok k9; obtain ⟨-, -, rfl⟩ := Kit.checkedAdd64_ok h10
  obtain ⟨-, rfl⟩ := pure_ok k10
  exact ⟨((o2.trans o3).trans o5).trans o6, by omega⟩

theorem withdrawStep_stack {shares resA resB supply minA minB : UInt64}
    {r : UInt64 × UInt64 × UInt64 × UInt64 × UInt64} {s s' : SvmState} (hsp : 16 ≤ s.stackSp.toNat)
    (h : withdrawStep shares resA resB supply minA minB s = .ok r s') :
    StackOnly s s' ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 16 := by
  unfold withdrawStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h; obtain ⟨-, rfl⟩ := require_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨o2, l2⟩ := mulDiv64_stack (by omega) h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨o3, l3⟩ := mulDiv64_stack (by have := o2.2.1; omega) h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3; obtain ⟨-, rfl⟩ := require_ok h4
  obtain ⟨-, rfl⟩ := pure_ok k4
  exact ⟨o2.trans o3, by omega⟩

/-! ## Where the accounts are -/

/-- Where the runtime puts the fourteen accounts (in the state `s`): above the stack, the first twelve in order
and 10,336 bytes apart, each mint's data wholly below the next account; the two token programs for A and B at or
after SPL Token, all with 16 MiB to spare before the end of memory; the six token accounts' and the LP mint's data
within 10 MiB. -/
structure LiqLayout (s : SvmState) (l : LeanAmm.Liquidity) : Prop where
  above : s.stackSp.toNat ≤ l.user.toNat
  s1 : l.user.toNat + 10336 ≤ l.pool.toNat
  s2 : l.pool.toNat + 10336 ≤ l.auth.toNat
  s3 : l.auth.toNat + 10336 ≤ l.mintA.toNat
  s4 : l.mintA.toNat + (s.readU64 (l.mintA + 80)).toNat + 10336 ≤ l.mintB.toNat
  s5 : l.mintB.toNat + (s.readU64 (l.mintB + 80)).toNat + 10336 ≤ l.vaultA.toNat
  s6 : l.vaultA.toNat + 10336 ≤ l.vaultB.toNat
  s7 : l.vaultB.toNat + 10336 ≤ l.userA.toNat
  s8 : l.userA.toNat + 10336 ≤ l.userB.toNat
  s9 : l.userB.toNat + 10336 ≤ l.lpMint.toNat
  s10 : l.lpMint.toNat + 10336 ≤ l.userLp.toNat
  s11 : l.userLp.toNat + 10336 ≤ l.tokenProg.toNat
  top : l.tokenProg.toNat + 2 ^ 24 < 2 ^ 64
  progA : l.tokenProg.toNat ≤ l.progA.toNat ∧ l.progA.toNat + 2 ^ 24 < 2 ^ 64
  progB : l.tokenProg.toNat ≤ l.progB.toNat ∧ l.progB.toNat + 2 ^ 24 < 2 ^ 64
  lenVA : s.readU64 (l.vaultA + 80) ≤ 10485760
  lenVB : s.readU64 (l.vaultB + 80) ≤ 10485760
  lenUA : s.readU64 (l.userA + 80) ≤ 10485760
  lenUB : s.readU64 (l.userB + 80) ≤ 10485760
  lenLp : s.readU64 (l.lpMint + 80) ≤ 10485760
  lenUL : s.readU64 (l.userLp + 80) ≤ 10485760

/-! ## The record's three words -/

set_option maxHeartbeats 4000000 in
/-- The tail of a deposit or withdrawal: the two reserves and the share count written; nothing else. -/
theorem liqTail_ok {d a b c : UInt64} {t s' : SvmState} {u : Unit} (hd : d.toNat + 400 < 2 ^ 64)
    (h : (do
      storeU64 d 208 a
      storeU64 d 216 b
      storeU64 d 224 c : SolanaM Unit) t = .ok u s') :
    s'.readU64 (d + 208) = a ∧ s'.readU64 (d + 216) = b ∧ s'.readU64 (d + 224) = c ∧
    s'.stackSp = t.stackSp ∧ s'.cpiHandler = t.cpiHandler ∧
    ∀ x, Outside x (d + 208) → Outside x (d + 216) → Outside x (d + 224) → s'.mem x = t.mem x := by
  unfold storeU64 at h
  obtain ⟨_, t1, h1, k1⟩ := bind_ok h; simp only [store64_run, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  obtain ⟨_, t2, h2, k2⟩ := bind_ok k1; simp only [store64_run, SvmStep.ok.injEq] at h2; obtain ⟨-, rfl⟩ := h2
  simp only [store64_run, SvmStep.ok.injEq] at k2; obtain ⟨-, rfl⟩ := k2
  have a0 : (d + 208).toNat = d.toNat + 208 := by addr_lin
  have a1 : (d + 216).toNat = d.toNat + 216 := by addr_lin
  have a2 : (d + 224).toNat = d.toNat + 224 := by addr_lin
  generalize d + 208 = q0 at *
  generalize d + 216 = q1 at *
  generalize d + 224 = q2 at *
  simp only [stackSp_writeU64, cpiHandler_writeU64]
  refine ⟨?_, ?_, ?_, trivial, trivial, ?_⟩
  · simp (disch := omega) only [rd_same, rd_apart]
  · simp (disch := omega) only [rd_same, rd_apart]
  · simp (disch := omega) only [rd_same, rd_apart]
  · intro x h0 h1 h2
    simp (disch := first | assumption | omega) only [mem_apart]

/-! ## Deposits -/

/-- What a deposit moved, seen from `s` (before) and `s'` (after): the user's two token accounts paid `payA` and
`payB` into the two vaults; `minted` LP tokens were minted to the user's LP account, by an LP mint whose
authority is the pool's authority, the LP account being of that mint; the reserves and share count are now
`nA`, `nB`, `nS`; no other byte above the stack changed; and the LP was minted only on a call signed for the
pool's authority, which, unless it signed itself, is the address `["auth", pool, bump]` derives. -/
structure Deposited (s s' : SvmState) (l : LeanAmm.Liquidity) (payA payB minted nA nB nS : UInt64) : Prop where
  userAPaid : (s'.readU64 (l.userA + 152)).toNat + payA.toNat = (s.readU64 (l.userA + 152)).toNat
  vaultAGot : (s'.readU64 (l.vaultA + 152)).toNat = (s.readU64 (l.vaultA + 152)).toNat + payA.toNat
  userBPaid : (s'.readU64 (l.userB + 152)).toNat + payB.toNat = (s.readU64 (l.userB + 152)).toNat
  vaultBGot : (s'.readU64 (l.vaultB + 152)).toNat = (s.readU64 (l.vaultB + 152)).toNat + payB.toNat
  lpSupply : (s'.readU64 (l.lpMint + 124)).toNat = (s.readU64 (l.lpMint + 124)).toNat + minted.toNat
  userLpGot : (s'.readU64 (l.userLp + 152)).toNat = (s.readU64 (l.userLp + 152)).toNat + minted.toNat
  lpAuth : bytesAt s.mem (l.lpMint + 92) 32 = bytesAt s.mem (l.auth + 8) 32
  userLpMint : bytesAt s.mem (l.userLp + 88) 32 = bytesAt s.mem (l.lpMint + 8) 32
  resA : s'.readU64 (l.pool + 88 + 208) = nA
  resB : s'.readU64 (l.pool + 88 + 216) = nB
  shares : s'.readU64 (l.pool + 88 + 224) = nS
  frame : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → Outside x (l.userA + 152) → Outside x (l.vaultA + 152) →
    Outside x (l.userB + 152) → Outside x (l.vaultB + 152) → Outside x (l.lpMint + 124) →
    Outside x (l.userLp + 152) → Outside x (l.pool + 88 + 208) → Outside x (l.pool + 88 + 216) →
    Outside x (l.pool + 88 + 224) → s'.mem x = s.mem x
  signer : ∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
    ¬ cs (bytesAt s.mem (l.auth + 8) 32) →
    createProgramAddress [tagBytes tagAuth, bytesAt s.mem (l.pool + 8) 32, ⟨#[s.readU8 (l.pool + 88 + 8)]⟩] pid =
      some (bytesAt s.mem (l.auth + 8) 32)

set_option maxHeartbeats 40000000 in
/-- The part of a deposit both branches share: the two transfers in, the LP minted, the record written. It
begins in `t0`, which differs from `s` only on the stack. -/
theorem depositCore_ok {l : LeanAmm.Liquidity} {pA pB sh nA nB nS : UInt64} {decA decB bump : UInt8}
    {s t0 s' : SvmState} {u : Unit} {QA QB : Mem → UInt64 → UInt64 → Prop}
    (o : StackOnly s t0) (hsp : 1300 ≤ t0.stackSp.toNat) (hL : LiqLayout s l)
    (hTA : TransferCheckedSpecFor QA s.cpiHandler (key s (l.progA + 8))) (hQA : MintLocal QA s l.mintA)
    (hTB : TransferCheckedSpecFor QB s.cpiHandler (key s (l.progB + 8))) (hQB : MintLocal QB s l.mintB)
    (hkT : key s (l.tokenProg + 8) = tokenProgramKey) (hM : MintToSpec s.cpiHandler tokenProgramKey)
    (hbump : s.readU8 (l.pool + 88 + 8) = bump)
    (h : (do
      tokenTransferChecked l.progA l.userA l.mintA l.vaultA l.user pA decA
      tokenTransferChecked l.progB l.userB l.mintB l.vaultB l.user pB decB
      tokenMintToSigned l.tokenProg l.lpMint l.userLp l.auth sh tagAuth (l.pool + 8) bump
      storeU64 (l.pool + 88) 208 nA
      storeU64 (l.pool + 88) 216 nB
      storeU64 (l.pool + 88) 224 nS : SolanaM Unit) t0 = .ok u s') :
    Deposited s s' l pA pB sh nA nB nS := by
  obtain ⟨hab, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, htop, ⟨pA1, pA2⟩, ⟨pB1, pB2⟩,
    lva, lvb, lua, lub, llp, lul⟩ := hL
  have q0 := o.2.1
  have P8 : (l.pool + 8).toNat = l.pool.toNat + 8 := by lin
  have P88 : (l.pool + 88).toNat = l.pool.toNat + 88 := by lin
  have W8 : (l.pool + 88 + 8).toNat = l.pool.toNat + 96 := by lin
  have W208 : (l.pool + 88 + 208).toNat = l.pool.toNat + 296 := by lin
  have W216 : (l.pool + 88 + 216).toNat = l.pool.toNat + 304 := by lin
  have W224 : (l.pool + 88 + 224).toNat = l.pool.toNat + 312 := by lin
  have Au8 : (l.auth + 8).toNat = l.auth.toNat + 8 := by lin
  have MA80 : (l.mintA + 80).toNat = l.mintA.toNat + 80 := by lin
  have MA88 : (l.mintA + 88).toNat = l.mintA.toNat + 88 := by lin
  have MB80 : (l.mintB + 80).toNat = l.mintB.toNat + 80 := by lin
  have MB88 : (l.mintB + 88).toNat = l.mintB.toNat + 88 := by lin
  have VA80 : (l.vaultA + 80).toNat = l.vaultA.toNat + 80 := by lin
  have VB80 : (l.vaultB + 80).toNat = l.vaultB.toNat + 80 := by lin
  have UA80 : (l.userA + 80).toNat = l.userA.toNat + 80 := by lin
  have UB80 : (l.userB + 80).toNat = l.userB.toNat + 80 := by lin
  have VA : (l.vaultA + 152).toNat = l.vaultA.toNat + 152 := by lin
  have VB : (l.vaultB + 152).toNat = l.vaultB.toNat + 152 := by lin
  have UA : (l.userA + 152).toNat = l.userA.toNat + 152 := by lin
  have UB : (l.userB + 152).toNat = l.userB.toNat + 152 := by lin
  have LM8 : (l.lpMint + 8).toNat = l.lpMint.toNat + 8 := by lin
  have LM80 : (l.lpMint + 80).toNat = l.lpMint.toNat + 80 := by lin
  have LM92 : (l.lpMint + 92).toNat = l.lpMint.toNat + 92 := by lin
  have LM : (l.lpMint + 124).toNat = l.lpMint.toNat + 124 := by lin
  have UL80 : (l.userLp + 80).toNat = l.userLp.toNat + 80 := by lin
  have UL88 : (l.userLp + 88).toNat = l.userLp.toNat + 88 := by lin
  have UL : (l.userLp + 152).toNat = l.userLp.toNat + 152 := by lin
  have KA : (l.progA + 8).toNat = l.progA.toNat + 8 := by lin
  have KB : (l.progB + 8).toNat = l.progB.toNat + 8 := by lin
  have KT : (l.tokenProg + 8).toNat = l.tokenProg.toNat + 8 := by lin
  have hh0 : t0.cpiHandler = s.cpiHandler := o.1.handler
  have ab0 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat + 2 ^ 24 < 2 ^ 64 → AboveStack t0.stackSp a :=
    fun a h1 h2 => ⟨by omega, h2⟩
  -- side A's tokens to the pool
  obtain ⟨_, t1, h1, k1⟩ := bind_ok h
  have X1 : Xfer t0 t1 l.userA l.vaultA pA :=
    xfer_plain (P := QA) (K := key s (l.progA + 8)) (by omega) (ab0 _ (by omega) (by omega))
      (ab0 _ (by omega) (by omega)) (ab0 _ (by omega) (by omega)) (ab0 _ (by omega) (by omega))
      (ab0 _ (by omega) (by omega)) (hh0 ▸ hTA)
      (key_of (by omega) (fun x h1 h2 => o.2.2 x (by omega))) (by lin)
      ⟨by rw [o.rd (by omega) (by omega)]; exact lua, by rw [o.rd (by omega) (by omega)]; exact lva⟩
      (fun m hm => by
        rw [o.rd (by omega) (by omega)]
        exact hQA m (fun x h1 h2 => by rw [hm x (by omega)]; exact o.2.2 x (by omega))) h1
  have q1 := X1.1
  have q1' := X1.2.1
  have hh1 : t1.cpiHandler = s.cpiHandler := X1.2.2.1.trans hh0
  have ag1 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → Outside x (l.userA + 152) → Outside x (l.vaultA + 152) →
      t1.mem x = s.mem x := fun x hx o1 o2 => (X1.2.2.2.2.2 x (by omega) o1 o2).trans (o.2.2 x hx)
  have lo1 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < l.vaultA.toNat → t1.mem x = s.mem x :=
    fun x h1 h2 => ag1 x h1 (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega))
  have hi1 : ∀ x : UInt64, l.userA.toNat + 160 ≤ x.toNat → t1.mem x = s.mem x :=
    fun x h1 => ag1 x (by omega) (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega))
  have ab1 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat + 2 ^ 24 < 2 ^ 64 → AboveStack t1.stackSp a :=
    fun a h1 h2 => ⟨by omega, h2⟩
  -- side B's tokens to the pool
  obtain ⟨_, t2, h2, k2⟩ := bind_ok k1
  have X2 : Xfer t1 t2 l.userB l.vaultB pB :=
    xfer_plain (P := QB) (K := key s (l.progB + 8)) (by omega) (ab1 _ (by omega) (by omega))
      (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega))
      (ab1 _ (by omega) (by omega)) (hh1 ▸ hTB)
      (key_of (by omega) (fun x h1 h2 => hi1 x (by omega))) (by lin)
      ⟨by rw [rd_of (by omega) (fun x h1 h2 => hi1 x (by omega))]; exact lub,
       by rw [rd_of (by omega) (fun x h1 h2 => ag1 x (by omega) (outside_of (by omega) (by omega))
        (outside_of (by omega) (by omega)))]; exact lvb⟩
      (fun m hm => by
        rw [rd_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))]
        exact hQB m (fun x h1 h2 => by rw [hm x (by omega)]; exact lo1 x (by omega) (by omega))) h2
  have q2 := X2.1
  have q2' := X2.2.1
  have hh2 : t2.cpiHandler = s.cpiHandler := X2.2.2.1.trans hh1
  have ag2 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → Outside x (l.userA + 152) → Outside x (l.vaultA + 152) →
      Outside x (l.userB + 152) → Outside x (l.vaultB + 152) → t2.mem x = s.mem x :=
    fun x hx o1 o2 o3 o4 => (X2.2.2.2.2.2 x (by omega) o3 o4).trans (ag1 x hx o1 o2)
  have lo2 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < l.vaultA.toNat → t2.mem x = s.mem x :=
    fun x h1 h2 => ag2 x h1 (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega))
  have hi2 : ∀ x : UInt64, l.userB.toNat + 160 ≤ x.toNat → t2.mem x = s.mem x :=
    fun x h1 => ag2 x (by omega) (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega))
  have ab2 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat + 2 ^ 24 < 2 ^ 64 → AboveStack t2.stackSp a :=
    fun a h1 h2 => ⟨by omega, h2⟩
  -- the LP tokens, minted to the user, signed for the authority
  obtain ⟨_, t3, h3, k3⟩ := bind_ok k2
  obtain ⟨M, D, Msp, Mh⟩ := tokenMintToSigned_ok (K := tokenProgramKey) (by omega)
    (ab2 _ (by omega) (by omega)) (ab2 _ (by omega) (by omega)) (ab2 _ (by omega) (by omega))
    (ab2 _ (by omega) (by omega)) (ab2 _ (by omega) (by omega)) (hh2 ▸ hM)
    (by rw [key_of (by omega) (fun x h1 h2 => hi2 x (by omega))]; exact hkT) (by lin)
    ⟨by rw [rd_of (by omega) (fun x h1 h2 => hi2 x (by omega))]; exact llp,
     by rw [rd_of (by omega) (fun x h1 h2 => hi2 x (by omega))]; exact lul⟩ h3
  have e3 : t3.stackSp.toNat + 368 = t2.stackSp.toNat := by
    rw [Msp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  obtain ⟨Mk, -, Ma, Ms, Md, Mf⟩ := M
  -- the record
  obtain ⟨T208, T216, T224, Tsp, Th, Tf⟩ := liqTail_ok (d := l.pool + 88) (by omega) k3
  have f4 : ∀ a : UInt64, a.toNat + 8 < 2 ^ 64 → (a.toNat + 8 ≤ l.pool.toNat + 296 ∨ l.pool.toNat + 320 ≤ a.toNat) →
      s'.readU64 a = t3.readU64 a :=
    fun a h1 h2 => rd_of h1 (fun x hx1 hx2 => Tf x (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega)))
  have f3 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 →
      (a.toNat + 8 ≤ l.lpMint.toNat + 124 ∨ l.lpMint.toNat + 132 ≤ a.toNat) →
      (a.toNat + 8 ≤ l.userLp.toNat + 152 ∨ l.userLp.toNat + 160 ≤ a.toNat) → t3.readU64 a = t2.readU64 a :=
    fun a h0 h1 h2 h3 => rd_of h1 (fun x hx1 hx2 => Mf x (Or.inr (by omega)) (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega)))
  have f2 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 →
      (a.toNat + 8 ≤ l.userB.toNat + 152 ∨ l.userB.toNat + 160 ≤ a.toNat) →
      (a.toNat + 8 ≤ l.vaultB.toNat + 152 ∨ l.vaultB.toNat + 160 ≤ a.toNat) → t2.readU64 a = t1.readU64 a :=
    fun a h0 h1 h2 h3 => rd_of h1 (fun x hx1 hx2 => X2.2.2.2.2.2 x (by omega) (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega)))
  have f1 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 →
      (a.toNat + 8 ≤ l.userA.toNat + 152 ∨ l.userA.toNat + 160 ≤ a.toNat) →
      (a.toNat + 8 ≤ l.vaultA.toNat + 152 ∨ l.vaultA.toNat + 160 ≤ a.toNat) → t1.readU64 a = t0.readU64 a :=
    fun a h0 h1 h2 h3 => rd_of h1 (fun x hx1 hx2 => X1.2.2.2.2.2 x (by omega) (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega)))
  have f0 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → t0.readU64 a = s.readU64 a :=
    fun a h0 h1 => o.rd h0 h1
  obtain ⟨-, -, -, x1s, x1d, -⟩ := X1
  obtain ⟨-, -, -, x2s, x2d, -⟩ := X2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, T208, T216, T224, ?_, ?_⟩
  · rw [f4 _ (by omega) (by omega), f3 _ (by omega) (by omega) (by omega) (by omega),
      f2 _ (by omega) (by omega) (by omega) (by omega), ← f0 _ (by omega) (by omega)]; exact x1s
  · rw [f4 _ (by omega) (by omega), f3 _ (by omega) (by omega) (by omega) (by omega),
      f2 _ (by omega) (by omega) (by omega) (by omega), x1d, f0 _ (by omega) (by omega)]
  · rw [f4 _ (by omega) (by omega), f3 _ (by omega) (by omega) (by omega) (by omega),
      ← f0 _ (by omega) (by omega), ← f1 _ (by omega) (by omega) (by omega) (by omega)]; exact x2s
  · rw [f4 _ (by omega) (by omega), f3 _ (by omega) (by omega) (by omega) (by omega), x2d,
      f1 _ (by omega) (by omega) (by omega) (by omega), f0 _ (by omega) (by omega)]
  · rw [f4 _ (by omega) (by omega), Ms, rd_of (by omega) (fun x h1 h2 => hi2 x (by omega))]
  · rw [f4 _ (by omega) (by omega), Md, rd_of (by omega) (fun x h1 h2 => hi2 x (by omega))]
  · rw [← bytes_of (by omega) (fun x h1 h2 => hi2 x (by omega)),
      ← bytes_of (s := s) (t := t2) (by omega) (fun x h1 h2 => lo2 x (by omega) (by omega))]; exact Ma
  · rw [← bytes_of (by omega) (fun x h1 h2 => hi2 x (by omega)),
      ← bytes_of (s := s) (t := t2) (p := l.lpMint + 8) (by omega) (fun x h1 h2 => hi2 x (by omega))]; exact Mk
  · intro x hx o1 o2 o3 o4 o5 o6 o7 o8 o9
    rw [Tf x o7 o8 o9, Mf x (Or.inr (by omega)) o5 o6]; exact ag2 x hx o1 o2 o3 o4
  · intro cs pid hA hn
    have bA : bytesAt t2.mem (l.auth + 8) 32 = bytesAt s.mem (l.auth + 8) 32 :=
      bytes_of (by omega) (fun x h1 h2 => lo2 x (by omega) (by omega))
    have bP : bytesAt t2.mem (l.pool + 8) 32 = bytesAt s.mem (l.pool + 8) 32 :=
      bytes_of (by omega) (fun x h1 h2 => lo2 x (by omega) (by omega))
    have := D cs pid (hh2 ▸ hA) (by rw [bA]; exact hn)
    rwa [bA, bP, ← hbump] at this


/-! ## Withdrawals -/

/-- What a withdrawal moved, seen from `s` (before) and `s'` (after): `sh` LP tokens were burned from the user's LP
account (an account of the LP mint, owned by the user, which held at least `sh`), the LP supply falling by the
same; the two vaults paid `outA` and `outB` to the user's two token accounts; the reserves and share count are now
`nA`, `nB`, `nS`; no other byte above the stack changed; and the vaults paid only on a call signed for the pool's
authority, which, unless it signed itself, is the address `["auth", pool, bump]` derives. -/
structure Withdrawn (s s' : SvmState) (l : LeanAmm.Liquidity) (sh outA outB nA nB nS : UInt64) : Prop where
  lpMintOf : bytesAt s.mem (l.userLp + 88) 32 = bytesAt s.mem (l.lpMint + 8) 32
  lpOwner : bytesAt s.mem (l.userLp + 120) 32 = bytesAt s.mem (l.user + 8) 32
  lpHeld : sh.toNat ≤ (s.readU64 (l.userLp + 152)).toNat
  userLpBurned : (s'.readU64 (l.userLp + 152)).toNat = (s.readU64 (l.userLp + 152)).toNat - sh.toNat
  lpSupply : (s'.readU64 (l.lpMint + 124)).toNat = (s.readU64 (l.lpMint + 124)).toNat - sh.toNat
  vaultAPaid : (s'.readU64 (l.vaultA + 152)).toNat + outA.toNat = (s.readU64 (l.vaultA + 152)).toNat
  userAGot : (s'.readU64 (l.userA + 152)).toNat = (s.readU64 (l.userA + 152)).toNat + outA.toNat
  vaultBPaid : (s'.readU64 (l.vaultB + 152)).toNat + outB.toNat = (s.readU64 (l.vaultB + 152)).toNat
  userBGot : (s'.readU64 (l.userB + 152)).toNat = (s.readU64 (l.userB + 152)).toNat + outB.toNat
  resA : s'.readU64 (l.pool + 88 + 208) = nA
  resB : s'.readU64 (l.pool + 88 + 216) = nB
  shares : s'.readU64 (l.pool + 88 + 224) = nS
  frame : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → Outside x (l.userA + 152) → Outside x (l.vaultA + 152) →
    Outside x (l.userB + 152) → Outside x (l.vaultB + 152) → Outside x (l.lpMint + 124) →
    Outside x (l.userLp + 152) → Outside x (l.pool + 88 + 208) → Outside x (l.pool + 88 + 216) →
    Outside x (l.pool + 88 + 224) → s'.mem x = s.mem x
  signer : ∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
    ¬ cs (bytesAt s.mem (l.auth + 8) 32) →
    createProgramAddress [tagBytes tagAuth, bytesAt s.mem (l.pool + 8) 32, ⟨#[s.readU8 (l.pool + 88 + 8)]⟩] pid =
      some (bytesAt s.mem (l.auth + 8) 32)

set_option maxHeartbeats 40000000 in
/-- A withdrawal after its arithmetic: the LP burned, the two transfers out, the record written. It begins in
`t0`, which differs from `s` only on the stack. -/
theorem withdrawCore_ok {l : LeanAmm.Liquidity} {sh oA oB nA nB nS : UInt64} {decA decB bump : UInt8}
    {s t0 s' : SvmState} {u : Unit} {QA QB : Mem → UInt64 → UInt64 → Prop}
    (o : StackOnly s t0) (hsp : 1300 ≤ t0.stackSp.toNat) (hL : LiqLayout s l)
    (hTA : TransferCheckedSpecFor QA s.cpiHandler (key s (l.progA + 8))) (hQA : MintLocal QA s l.mintA)
    (hTB : TransferCheckedSpecFor QB s.cpiHandler (key s (l.progB + 8))) (hQB : MintLocal QB s l.mintB)
    (hkT : key s (l.tokenProg + 8) = tokenProgramKey) (hB : BurnSpec s.cpiHandler tokenProgramKey)
    (hbump : s.readU8 (l.pool + 88 + 8) = bump)
    (h : (do
      tokenBurn l.tokenProg l.userLp l.lpMint l.user sh
      tokenTransferCheckedSigned l.progA l.vaultA l.mintA l.userA l.auth oA decA tagAuth (l.pool + 8) bump
      tokenTransferCheckedSigned l.progB l.vaultB l.mintB l.userB l.auth oB decB tagAuth (l.pool + 8) bump
      storeU64 (l.pool + 88) 208 nA
      storeU64 (l.pool + 88) 216 nB
      storeU64 (l.pool + 88) 224 nS : SolanaM Unit) t0 = .ok u s') :
    Withdrawn s s' l sh oA oB nA nB nS := by
  obtain ⟨hab, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, htop, ⟨pA1, pA2⟩, ⟨pB1, pB2⟩,
    lva, lvb, lua, lub, llp, lul⟩ := hL
  have q0 := o.2.1
  have P8 : (l.pool + 8).toNat = l.pool.toNat + 8 := by lin
  have P88 : (l.pool + 88).toNat = l.pool.toNat + 88 := by lin
  have W8 : (l.pool + 88 + 8).toNat = l.pool.toNat + 96 := by lin
  have W208 : (l.pool + 88 + 208).toNat = l.pool.toNat + 296 := by lin
  have W216 : (l.pool + 88 + 216).toNat = l.pool.toNat + 304 := by lin
  have W224 : (l.pool + 88 + 224).toNat = l.pool.toNat + 312 := by lin
  have U8 : (l.user + 8).toNat = l.user.toNat + 8 := by lin
  have Au8 : (l.auth + 8).toNat = l.auth.toNat + 8 := by lin
  have MA80 : (l.mintA + 80).toNat = l.mintA.toNat + 80 := by lin
  have MA88 : (l.mintA + 88).toNat = l.mintA.toNat + 88 := by lin
  have MB80 : (l.mintB + 80).toNat = l.mintB.toNat + 80 := by lin
  have MB88 : (l.mintB + 88).toNat = l.mintB.toNat + 88 := by lin
  have VA80 : (l.vaultA + 80).toNat = l.vaultA.toNat + 80 := by lin
  have VB80 : (l.vaultB + 80).toNat = l.vaultB.toNat + 80 := by lin
  have UA80 : (l.userA + 80).toNat = l.userA.toNat + 80 := by lin
  have UB80 : (l.userB + 80).toNat = l.userB.toNat + 80 := by lin
  have VA : (l.vaultA + 152).toNat = l.vaultA.toNat + 152 := by lin
  have VB : (l.vaultB + 152).toNat = l.vaultB.toNat + 152 := by lin
  have UA : (l.userA + 152).toNat = l.userA.toNat + 152 := by lin
  have UB : (l.userB + 152).toNat = l.userB.toNat + 152 := by lin
  have LM8 : (l.lpMint + 8).toNat = l.lpMint.toNat + 8 := by lin
  have LM80 : (l.lpMint + 80).toNat = l.lpMint.toNat + 80 := by lin
  have LM : (l.lpMint + 124).toNat = l.lpMint.toNat + 124 := by lin
  have UL80 : (l.userLp + 80).toNat = l.userLp.toNat + 80 := by lin
  have UL88 : (l.userLp + 88).toNat = l.userLp.toNat + 88 := by lin
  have UL120 : (l.userLp + 120).toNat = l.userLp.toNat + 120 := by lin
  have UL : (l.userLp + 152).toNat = l.userLp.toNat + 152 := by lin
  have KA : (l.progA + 8).toNat = l.progA.toNat + 8 := by lin
  have KB : (l.progB + 8).toNat = l.progB.toNat + 8 := by lin
  have KT : (l.tokenProg + 8).toNat = l.tokenProg.toNat + 8 := by lin
  have hh0 : t0.cpiHandler = s.cpiHandler := o.1.handler
  have ab0 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat + 2 ^ 24 < 2 ^ 64 → AboveStack t0.stackSp a :=
    fun a h1 h2 => ⟨by omega, h2⟩
  -- the LP tokens, burned from the user's LP account
  obtain ⟨_, t1, h1, k1⟩ := bind_ok h
  obtain ⟨Bm, Bsp, Bh⟩ := tokenBurn_ok (K := tokenProgramKey) (by omega)
    (ab0 _ (by omega) (by omega)) (ab0 _ (by omega) (by omega)) (ab0 _ (by omega) (by omega))
    (ab0 _ (by omega) (by omega)) (hh0 ▸ hB)
    (by rw [key_of (by omega) (fun x h1 h2 => o.2.2 x (by omega))]; exact hkT) (by lin)
    ⟨by rw [o.rd (by omega) (by omega)]; exact lul, by rw [o.rd (by omega) (by omega)]; exact llp⟩ h1
  have e1 : t1.stackSp.toNat + 272 = t0.stackSp.toNat := by
    rw [Bsp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  obtain ⟨Bk, Bo, Bheld, -, Bd, Bs, Bf⟩ := Bm
  have hh1 : t1.cpiHandler = s.cpiHandler := Bh.trans hh0
  have ag1 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → Outside x (l.userLp + 152) → Outside x (l.lpMint + 124) →
      t1.mem x = s.mem x := fun x hx o1 o2 => (Bf x (Or.inr (by omega)) o1 o2).trans (o.2.2 x hx)
  have lo1 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < l.lpMint.toNat → t1.mem x = s.mem x :=
    fun x h1 h2 => ag1 x h1 (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega))
  have hi1 : ∀ x : UInt64, l.userLp.toNat + 160 ≤ x.toNat → t1.mem x = s.mem x :=
    fun x h1 => ag1 x (by omega) (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega))
  have ab1 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat + 2 ^ 24 < 2 ^ 64 → AboveStack t1.stackSp a :=
    fun a h1 h2 => ⟨by omega, h2⟩
  -- side A's tokens from the vault, signed for the authority
  obtain ⟨_, t2, h2, k2⟩ := bind_ok k1
  obtain ⟨X1, D⟩ := xfer_signedFor (P := QA) (K := key s (l.progA + 8)) (by omega)
    (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega))
    (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega)) (hh1 ▸ hTA)
    (key_of (by omega) (fun x h1 h2 => hi1 x (by omega))) (by lin)
    ⟨by rw [rd_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))]; exact lva,
     by rw [rd_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))]; exact lua⟩
    (fun m hm => by
      rw [rd_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))]
      exact hQA m (fun x h1 h2 => by rw [hm x (by omega)]; exact lo1 x (by omega) (by omega))) h2
  have q2 := X1.1
  have q2' := X1.2.1
  have hh2 : t2.cpiHandler = s.cpiHandler := X1.2.2.1.trans hh1
  have ag2 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → Outside x (l.userLp + 152) → Outside x (l.lpMint + 124) →
      Outside x (l.vaultA + 152) → Outside x (l.userA + 152) → t2.mem x = s.mem x :=
    fun x hx o1 o2 o3 o4 => (X1.2.2.2.2.2 x (by omega) o3 o4).trans (ag1 x hx o1 o2)
  have lo2 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < l.vaultA.toNat → t2.mem x = s.mem x :=
    fun x h1 h2 => ag2 x h1 (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega))
  have hi2 : ∀ x : UInt64, l.userLp.toNat + 160 ≤ x.toNat → t2.mem x = s.mem x :=
    fun x h1 => ag2 x (by omega) (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega))
  have ab2 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat + 2 ^ 24 < 2 ^ 64 → AboveStack t2.stackSp a :=
    fun a h1 h2 => ⟨by omega, h2⟩
  -- side B's tokens from the vault, signed for the authority
  obtain ⟨_, t3, h3, k3⟩ := bind_ok k2
  obtain ⟨X2, -⟩ := xfer_signedFor (P := QB) (K := key s (l.progB + 8)) (by omega)
    (ab2 _ (by omega) (by omega)) (ab2 _ (by omega) (by omega)) (ab2 _ (by omega) (by omega))
    (ab2 _ (by omega) (by omega)) (ab2 _ (by omega) (by omega)) (ab2 _ (by omega) (by omega)) (hh2 ▸ hTB)
    (key_of (by omega) (fun x h1 h2 => hi2 x (by omega))) (by lin)
    ⟨by rw [rd_of (by omega) (fun x h1 h2 => ag2 x (by omega) (outside_of (by omega) (by omega))
        (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega)))]
        exact lvb,
     by rw [rd_of (by omega) (fun x h1 h2 => ag2 x (by omega) (outside_of (by omega) (by omega))
        (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega)))]
        exact lub⟩
    (fun m hm => by
      rw [rd_of (by omega) (fun x h1 h2 => lo2 x (by omega) (by omega))]
      exact hQB m (fun x h1 h2 => by rw [hm x (by omega)]; exact lo2 x (by omega) (by omega))) h3
  have q3 := X2.1
  have q3' := X2.2.1
  -- the record
  obtain ⟨T208, T216, T224, Tsp, Th, Tf⟩ := liqTail_ok (d := l.pool + 88) (by omega) k3
  have f4 : ∀ a : UInt64, a.toNat + 8 < 2 ^ 64 → (a.toNat + 8 ≤ l.pool.toNat + 296 ∨ l.pool.toNat + 320 ≤ a.toNat) →
      s'.readU64 a = t3.readU64 a :=
    fun a h1 h2 => rd_of h1 (fun x hx1 hx2 => Tf x (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega)))
  have f3 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 →
      (a.toNat + 8 ≤ l.vaultB.toNat + 152 ∨ l.vaultB.toNat + 160 ≤ a.toNat) →
      (a.toNat + 8 ≤ l.userB.toNat + 152 ∨ l.userB.toNat + 160 ≤ a.toNat) → t3.readU64 a = t2.readU64 a :=
    fun a h0 h1 h2 h3 => rd_of h1 (fun x hx1 hx2 => X2.2.2.2.2.2 x (by omega) (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega)))
  have f2 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 →
      (a.toNat + 8 ≤ l.vaultA.toNat + 152 ∨ l.vaultA.toNat + 160 ≤ a.toNat) →
      (a.toNat + 8 ≤ l.userA.toNat + 152 ∨ l.userA.toNat + 160 ≤ a.toNat) → t2.readU64 a = t1.readU64 a :=
    fun a h0 h1 h2 h3 => rd_of h1 (fun x hx1 hx2 => X1.2.2.2.2.2 x (by omega) (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega)))
  have f1 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 →
      (a.toNat + 8 ≤ l.userLp.toNat + 152 ∨ l.userLp.toNat + 160 ≤ a.toNat) →
      (a.toNat + 8 ≤ l.lpMint.toNat + 124 ∨ l.lpMint.toNat + 132 ≤ a.toNat) → t1.readU64 a = t0.readU64 a :=
    fun a h0 h1 h2 h3 => rd_of h1 (fun x hx1 hx2 => Bf x (Or.inr (by omega)) (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega)))
  have f0 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → t0.readU64 a = s.readU64 a :=
    fun a h0 h1 => o.rd h0 h1
  have b0 : ∀ p : UInt64, s.stackSp.toNat ≤ p.toNat → p.toNat + 32 < 2 ^ 64 →
      bytesAt t0.mem p 32 = bytesAt s.mem p 32 :=
    fun p h0 h1 => bytes_of h1 (fun x h2 h3 => o.2.2 x (by omega))
  obtain ⟨-, -, -, x1s, x1d, -⟩ := X1
  obtain ⟨-, -, -, x2s, x2d, x2f⟩ := X2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, T208, T216, T224, ?_, ?_⟩
  · rw [← b0 _ (by omega) (by omega), ← b0 (l.lpMint + 8) (by omega) (by omega)]; exact Bk
  · rw [← b0 _ (by omega) (by omega), ← b0 (l.user + 8) (by omega) (by omega)]; exact Bo
  · rw [← f0 _ (by omega) (by omega)]; exact Bheld
  · rw [f4 _ (by omega) (by omega), f3 _ (by omega) (by omega) (by omega) (by omega),
      f2 _ (by omega) (by omega) (by omega) (by omega), Bd, f0 _ (by omega) (by omega)]
  · rw [f4 _ (by omega) (by omega), f3 _ (by omega) (by omega) (by omega) (by omega),
      f2 _ (by omega) (by omega) (by omega) (by omega), Bs, f0 _ (by omega) (by omega)]
  · rw [f4 _ (by omega) (by omega), f3 _ (by omega) (by omega) (by omega) (by omega),
      ← f0 _ (by omega) (by omega), ← f1 _ (by omega) (by omega) (by omega) (by omega)]; exact x1s
  · rw [f4 _ (by omega) (by omega), f3 _ (by omega) (by omega) (by omega) (by omega), x1d,
      f1 _ (by omega) (by omega) (by omega) (by omega), f0 _ (by omega) (by omega)]
  · rw [f4 _ (by omega) (by omega), ← f0 _ (by omega) (by omega), ← f1 _ (by omega) (by omega) (by omega) (by omega),
      ← f2 _ (by omega) (by omega) (by omega) (by omega)]; exact x2s
  · rw [f4 _ (by omega) (by omega), x2d, f2 _ (by omega) (by omega) (by omega) (by omega),
      f1 _ (by omega) (by omega) (by omega) (by omega), f0 _ (by omega) (by omega)]
  · intro x hx o1 o2 o3 o4 o5 o6 o7 o8 o9
    rw [Tf x o7 o8 o9, x2f x (by omega) o4 o3]; exact ag2 x hx o6 o5 o2 o1
  · intro cs pid hA hn
    have bA : bytesAt t1.mem (l.auth + 8) 32 = bytesAt s.mem (l.auth + 8) 32 :=
      bytes_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))
    have bP : bytesAt t1.mem (l.pool + 8) 32 = bytesAt s.mem (l.pool + 8) 32 :=
      bytes_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))
    have := D cs pid (hh1 ▸ hA) (by rw [bA]; exact hn)
    rwa [bA, bP, ← hbump] at this


/-! ## Deposit and Withdraw, whole -/

/-- What lean-amm's `depositStep_ok` says the step computed. -/
def DepositMath (maxA maxB resA resB supply minShares shares payA payB newA newB newSupply : UInt64) : Prop :=
  shares.toNat = Math.sharesFor maxA.toNat maxB.toNat resA.toNat resB.toNat supply.toNat ∧
  payA.toNat = Math.cost shares.toNat resA.toNat supply.toNat ∧
  payB.toNat = Math.cost shares.toNat resB.toNat supply.toNat ∧
  payA.toNat ≤ maxA.toNat ∧ payB.toNat ≤ maxB.toNat ∧ minShares.toNat ≤ shares.toNat ∧
  newA.toNat = resA.toNat + payA.toNat ∧ newB.toNat = resB.toNat + payB.toNat ∧
  newSupply.toNat = supply.toNat + shares.toNat ∧
  newA.toNat * supply.toNat ≥ resA.toNat * newSupply.toNat ∧
  newB.toNat * supply.toNat ≥ resB.toNat * newSupply.toNat

/-- What lean-amm's `withdrawStep_ok` says the step computed. -/
def WithdrawMath (shares resA resB supply minA minB outA outB newA newB newSupply : UInt64) : Prop :=
  outA.toNat = Math.payout shares.toNat resA.toNat supply.toNat ∧
  outB.toNat = Math.payout shares.toNat resB.toNat supply.toNat ∧
  minA.toNat ≤ outA.toNat ∧ minB.toNat ≤ outB.toNat ∧
  outA.toNat ≤ resA.toNat ∧ outB.toNat ≤ resB.toNat ∧
  newA.toNat = resA.toNat - outA.toNat ∧ newB.toNat = resB.toNat - outB.toNat ∧
  newSupply.toNat = supply.toNat - shares.toNat ∧ Math.locked ≤ newSupply.toNat ∧
  (0 < resA.toNat → 0 < newA.toNat) ∧ (0 < resB.toNat → 0 < newB.toNat) ∧
  newA.toNat * supply.toNat ≥ resA.toNat * newSupply.toNat ∧
  newB.toNat * supply.toNat ≥ resB.toNat * newSupply.toNat

/-- The first deposit into an empty pool (no shares): both mints belong to the token programs given for them, are
initialized, and have the decimals the pool recorded; the shares `firstShares maxA maxB` are more than the 1,000
locked, and those less the locked ones at least the minimum; the maxima went in, those shares less the locked
ones were minted, and the reserves and share count are the maxima and those shares. -/
structure FirstDeposit (s s' : SvmState) (l : LeanAmm.Liquidity) (maxA maxB minShares : UInt64) : Prop where
  empty : s.readU64 (l.pool + 88 + 224) = 0
  decA : s.readU8 (l.mintA + 88 + 44) = s.readU8 (l.pool + 88 + 9)
  ownerA : key s (l.mintA + 40) = key s (l.progA + 8)
  initA : s.readU8 (l.mintA + 88 + 45) = 1
  decB : s.readU8 (l.mintB + 88 + 44) = s.readU8 (l.pool + 88 + 10)
  ownerB : key s (l.mintB + 40) = key s (l.progB + 8)
  initB : s.readU8 (l.mintB + 88 + 45) = 1
  above : 1000 < (firstShares maxA maxB).toNat
  minOk : minShares.toNat ≤ (firstShares maxA maxB).toNat - 1000
  moved : Deposited s s' l maxA maxB (firstShares maxA maxB - locked) maxA maxB (firstShares maxA maxB)

/-- A later deposit (some shares already): lean-amm's step, and what it moved. -/
structure LaterDeposit (s s' : SvmState) (l : LeanAmm.Liquidity) (maxA maxB minShares : UInt64) : Prop where
  nonEmpty : s.readU64 (l.pool + 88 + 224) ≠ 0
  step : ∃ shares payA payB newA newB newSupply,
    DepositMath maxA maxB (s.readU64 (l.pool + 88 + 208)) (s.readU64 (l.pool + 88 + 216))
      (s.readU64 (l.pool + 88 + 224)) minShares shares payA payB newA newB newSupply ∧
    Deposited s s' l payA payB shares newA newB newSupply

/-- The twelve accounts that must not be duplicates. -/
def LiqNonDup (s : SvmState) (l : LeanAmm.Liquidity) : Prop :=
  ∀ a ∈ [l.user, l.pool, l.auth, l.mintA, l.mintB, l.vaultA, l.vaultB, l.userA, l.userB, l.lpMint, l.userLp,
    l.tokenProg], s.readU8 a = 0xFF

/-- A side's token program is SPL Token (specified for every mint) or Token-2022 (specified for mints with `P`, which
the side's mint has): either way there is a property the mint has and the program's spec for it. -/
theorem sideSpec {s : SvmState} {tp mint : Ptr} {P : Mem → UInt64 → UInt64 → Prop}
    (hk : key s (tp + 8) = tokenProgramKey ∨ key s (tp + 8) = token2022Key)
    (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey)
    (hT22 : TransferCheckedSpecFor P s.cpiHandler token2022Key) (hP : MintLocal P s mint) :
    ∃ Q : Mem → UInt64 → UInt64 → Prop, TransferCheckedSpecFor Q s.cpiHandler (key s (tp + 8)) ∧
      MintLocal Q s mint := by
  rcases hk with e | e
  · exact ⟨fun _ _ _ => True, by rw [e]; exact hT, fun _ _ => trivial⟩
  · exact ⟨P, by rw [e]; exact hT22, hP⟩

set_option maxHeartbeats 8000000 in
/-- Deposit: the maxima (each more than 0) at bytes 1 and 9, the minimum shares at 17; the checks `LiqOk` of the
walk's fourteen accounts; and the deposit is the first (`FirstDeposit`) or a later one (`LaterDeposit`). Assumed:
SPL Token's `TransferChecked` and `MintTo` behave as specified, Token-2022's `TransferChecked` for the two mints,
which have `P`; the accounts are where the runtime puts them (`LiqLayout`, given they are no duplicates). -/
theorem deposit_ok {a0 progId ixPtr ixLen : Ptr} {s s' : SvmState} {u : Unit} {P : Mem → UInt64 → UInt64 → Prop}
    (hsp : 1400 ≤ s.stackSp.toNat)
    (hL : LiqNonDup s (walkLiq s a0) → LiqLayout s (walkLiq s a0))
    (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey)
    (hT22 : TransferCheckedSpecFor P s.cpiHandler token2022Key)
    (hPA : MintLocal P s (walkLiq s a0).mintA) (hPB : MintLocal P s (walkLiq s a0).mintB)
    (hM : MintToSpec s.cpiHandler tokenProgramKey)
    (h : Launchpad.deposit a0 progId ixPtr ixLen s = .ok u s') :
    25 ≤ ixLen ∧ LiqOk s progId (walkLiq s a0) ∧ 0 < s.readU64 (ixPtr + 1) ∧ 0 < s.readU64 (ixPtr + 9) ∧
    (FirstDeposit s s' (walkLiq s a0) (s.readU64 (ixPtr + 1)) (s.readU64 (ixPtr + 9)) (s.readU64 (ixPtr + 17)) ∨
     LaterDeposit s s' (walkLiq s a0) (s.readU64 (ixPtr + 1)) (s.readU64 (ixPtr + 9)) (s.readU64 (ixPtr + 17))) := by
  unfold Launchpad.deposit loadU64 loadU8 AccountView.dataPtr AccountView.keyPtr at h
  run_simp at h
  simp only [ite_err_ok] at h
  obtain ⟨hlen, h⟩ := h
  obtain ⟨l, t1, h1, k1⟩ := bind_ok h
  obtain ⟨e1, rfl, ok⟩ := liquidityAccounts_ok h1
  subst t1
  run_simp at k1
  simp only [ite_err_ok, Bool.and_eq_true, Launchpad.offResA, Launchpad.offResB, Launchpad.offShares,
    Launchpad.offBump, Launchpad.offDecA, Launchpad.offDecB] at k1
  obtain ⟨⟨g1, g2⟩, k⟩ := k1
  have L := hL ok.nonDup
  obtain ⟨QA, hTA, hQA⟩ := sideSpec ok.progA hT hT22 hPA
  obtain ⟨QB, hTB, hQB⟩ := sideSpec ok.progB hT hT22 hPB
  refine ⟨UInt64.le_iff_toNat_le.mp (by simpa using hlen), ok, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true g1),
    UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true g2), ?_⟩
  by_cases hz : s.readU64 ((walkLiq s a0).pool + 88 + 224) = 0
  · simp only [hz, ↓reduceIte] at k
    left
    obtain ⟨dA, t2, h2, k2⟩ := bind_ok k
    obtain ⟨e2, rfl, oA, iA⟩ := checkMint_ok h2
    subst t2
    obtain ⟨dB, t3, h3, k3⟩ := bind_ok k2
    obtain ⟨e3, rfl, oB, iB⟩ := checkMint_ok h3
    subst t3
    obtain ⟨_, t4, h4, k4⟩ := bind_ok k3
    obtain ⟨hdec, e4⟩ := require_ok h4
    subst t4
    obtain ⟨_, t5, h5, k5⟩ := bind_ok k4
    obtain ⟨hgt, e5⟩ := require_ok h5
    subst t5
    obtain ⟨_, t6, h6, k6⟩ := bind_ok k5
    obtain ⟨hmin, e6⟩ := require_ok h6
    subst t6
    simp only [Bool.and_eq_true, beq_iff_eq] at hdec
    have hgt' := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hgt)
    have hmin' := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hmin)
    have hl : (locked : UInt64).toNat = 1000 := rfl
    rw [hl] at hgt'
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt (of_decide_eq_true hgt)), hl] at hmin'
    exact ⟨hz, hdec.1, oA, iA, hdec.2, oB, iB, hgt', hmin',
      depositCore_ok (StackOnly.refl s) (by omega) L hTA hQA hTB hQB ok.tokenProg hM rfl k6⟩
  · simp only [hz, ↓reduceIte] at k
    right
    obtain ⟨⟨sh, pA, pB, nA, nB, nS⟩, t2, h2, k2⟩ := bind_ok k
    have W : Hold _ := LaunchpadProofs.depositStep_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) h2
    obtain ⟨o2, l2⟩ := depositStep_stack (by omega) h2
    dsimp only at k2
    exact ⟨hz, sh, pA, pB, nA, nB, nS, W,
      depositCore_ok o2 (by omega) L hTA hQA hTB hQB ok.tokenProg hM rfl k2⟩

set_option maxHeartbeats 8000000 in
/-- Withdraw: the shares at byte 1, the minima at 9 and 17; the checks `LiqOk` of the walk's fourteen accounts;
the pool's share count at least its locked shares and the shares at most the difference; lean-amm's step, and what
it moved (`Withdrawn`). Assumed: SPL Token's `TransferChecked` and `Burn` behave as specified, Token-2022's
`TransferChecked` for the two mints, which have `P`; the accounts are where the runtime puts them. -/
theorem withdraw_ok {a0 progId ixPtr ixLen : Ptr} {s s' : SvmState} {u : Unit} {P : Mem → UInt64 → UInt64 → Prop}
    (hsp : 1400 ≤ s.stackSp.toNat)
    (hL : LiqNonDup s (walkLiq s a0) → LiqLayout s (walkLiq s a0))
    (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey)
    (hT22 : TransferCheckedSpecFor P s.cpiHandler token2022Key)
    (hPA : MintLocal P s (walkLiq s a0).mintA) (hPB : MintLocal P s (walkLiq s a0).mintB)
    (hB : BurnSpec s.cpiHandler tokenProgramKey)
    (h : Launchpad.withdraw a0 progId ixPtr ixLen s = .ok u s') :
    25 ≤ ixLen ∧ LiqOk s progId (walkLiq s a0) ∧
    (s.readU64 ((walkLiq s a0).pool + 88 + 328)).toNat ≤ (s.readU64 ((walkLiq s a0).pool + 88 + 224)).toNat ∧
    (s.readU64 (ixPtr + 1)).toNat ≤
      (s.readU64 ((walkLiq s a0).pool + 88 + 224)).toNat - (s.readU64 ((walkLiq s a0).pool + 88 + 328)).toNat ∧
    ∃ outA outB newA newB newSupply,
      WithdrawMath (s.readU64 (ixPtr + 1)) (s.readU64 ((walkLiq s a0).pool + 88 + 208))
        (s.readU64 ((walkLiq s a0).pool + 88 + 216)) (s.readU64 ((walkLiq s a0).pool + 88 + 224))
        (s.readU64 (ixPtr + 9)) (s.readU64 (ixPtr + 17)) outA outB newA newB newSupply ∧
      Withdrawn s s' (walkLiq s a0) (s.readU64 (ixPtr + 1)) outA outB newA newB newSupply := by
  unfold Launchpad.withdraw loadU64 loadU8 AccountView.dataPtr AccountView.keyPtr at h
  run_simp at h
  simp only [ite_err_ok] at h
  obtain ⟨hlen, h⟩ := h
  obtain ⟨l, t1, h1, k1⟩ := bind_ok h
  obtain ⟨e1, rfl, ok⟩ := liquidityAccounts_ok h1
  subst t1
  run_simp at k1
  simp only [ite_err_ok, Bool.and_eq_true, Launchpad.offResA, Launchpad.offResB, Launchpad.offShares,
    Launchpad.offBump, Launchpad.offDecA, Launchpad.offDecB, Launchpad.offLocked] at k1
  obtain ⟨⟨g1, g2⟩, k⟩ := k1
  have L := hL ok.nonDup
  obtain ⟨QA, hTA, hQA⟩ := sideSpec ok.progA hT hT22 hPA
  obtain ⟨QB, hTB, hQB⟩ := sideSpec ok.progB hT hT22 hPB
  have g1' := UInt64.le_iff_toNat_le.mp (of_decide_eq_true g1)
  have g2' := UInt64.le_iff_toNat_le.mp (of_decide_eq_true g2)
  rw [UInt64.toNat_sub_of_le _ _ (of_decide_eq_true g1)] at g2'
  obtain ⟨⟨oA, oB, nA, nB, nS⟩, t2, h2, k2⟩ := bind_ok k
  have W : Hold _ := LaunchpadProofs.withdrawStep_ok _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) h2
  obtain ⟨o2, l2⟩ := withdrawStep_stack (by omega) h2
  dsimp only at k2
  have k2 := load8_ok k2
  have k2 := load8_ok k2
  have k2 := load8_ok k2
  have q2 := o2.2.1
  have hab := L.above
  exact ⟨UInt64.le_iff_toNat_le.mp (by simpa using hlen), ok, g1', g2', oA, oB, nA, nB, nS, W,
    withdrawCore_ok o2 (by omega) L hTA hQA hTB hQB ok.tokenProg hB
      (o2.rd8 (by
        obtain ⟨-, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, ct, -⟩ := L
        have := (walkLiq s a0).pool.toNat_lt
        lin)).symm k2⟩


/-! ## From the entrypoint -/

/-- Side A's token program is account 13 or SPL Token (account 12); side B's is account 14, SPL Token or side A's. -/
theorem walkLiq_progs (s : SvmState) :
    ((walkLiq s 0x400000008).progA = acc s 12 ∨ (walkLiq s 0x400000008).progA = acc s 11) ∧
    ((walkLiq s 0x400000008).progB = acc s 13 ∨ (walkLiq s 0x400000008).progB = acc s 12 ∨
      (walkLiq s 0x400000008).progB = acc s 11) := by
  unfold walkLiq acc
  dsimp only
  constructor
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · split
    · exact Or.inl rfl
    · split
      · exact Or.inr (Or.inr rfl)
      · split
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)

/-- `LiqLayout`, from the input's being laid out as the runtime does and the twelve accounts' being no duplicates. -/
theorem liqLayout_nd {s : SvmState} (hP' : Spec.InputLaidOut s) (hsp : s.stackSp = 0x200001000)
    (hn' : (nAcc s).toNat = 14) (nd : LiqNonDup s (walkLiq s 0x400000008)) :
    LiqLayout s (walkLiq s 0x400000008) := by
  have hpr := walkLiq_progs s
  unfold LiqNonDup at nd
  simp only [walkLiq, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at nd
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩ := nd
  have g := fun i (hi : i < 11) (hd : s.readU8 (acc s i) = 0xFF) =>
    acc_spaced hP' (i := i) (j := i + 1) (by omega) (by omega) hd
  have r0 := acc_inRegion hP' (k := 0) (by omega)
  have r11 := acc_inRegion hP' (k := 11) (by omega)
  have r12 := acc_inRegion hP' (k := 12) (by omega)
  have r13 := acc_inRegion hP' (k := 13) (by omega)
  have m12 := acc_mono hP' (i := 11) (j := 12) (by omega) (by omega)
  have m13 := acc_mono hP' (i := 11) (j := 13) (by omega) (by omega)
  have len := fun k (hk : k < 14) (hd : s.readU8 (acc s k) = 0xFF) =>
    (hP'.2 k (by unfold nAcc at hn'; omega)).2 (by unfold nAcc at hn'; omega) hd
  have gap3 := (acc_next hP' (k := 3) (by omega)).2 d3
  have gap4 := (acc_next hP' (k := 4) (by omega)).2 d4
  unfold Spec.InRegion at r0 r11 r12 r13
  obtain ⟨hA, hB⟩ := hpr
  have eT : (walkLiq s 0x400000008).tokenProg = acc s 11 := rfl
  exact ⟨by rw [hsp]; simp; exact Nat.le_trans (by decide) r0.1, g 0 (by omega) d0, g 1 (by omega) d1,
    g 2 (by omega) d2, gap3, gap4, g 5 (by omega) d5, g 6 (by omega) d6, g 7 (by omega) d7,
    g 8 (by omega) d8, g 9 (by omega) d9, g 10 (by omega) d10, r11.2,
    by rcases hA with e | e <;> rw [e, eT] <;> exact ⟨by omega, by omega⟩,
    by rcases hB with e | e | e <;> rw [e, eT] <;> exact ⟨by omega, by omega⟩,
    UInt64.le_iff_toNat_le.mpr (by have := len 5 (by omega) d5; simp only [UInt64.reduceToNat]; exact this),
    UInt64.le_iff_toNat_le.mpr (by have := len 6 (by omega) d6; simp only [UInt64.reduceToNat]; exact this),
    UInt64.le_iff_toNat_le.mpr (by have := len 7 (by omega) d7; simp only [UInt64.reduceToNat]; exact this),
    UInt64.le_iff_toNat_le.mpr (by have := len 8 (by omega) d8; simp only [UInt64.reduceToNat]; exact this),
    UInt64.le_iff_toNat_le.mpr (by have := len 9 (by omega) d9; simp only [UInt64.reduceToNat]; exact this),
    UInt64.le_iff_toNat_le.mpr (by have := len 10 (by omega) d10; simp only [UInt64.reduceToNat]; exact this)⟩

/-- The entrypoint: every successful run whose instruction is Deposit (byte 9), under `deposit_ok`'s assumptions
(the two mints, accounts 4 and 5, with `P`), the input laid out as the runtime does and the loader's stack. -/
theorem entrypoint_deposit {s s' : SvmState} {u : Unit} {P : Mem → UInt64 → UInt64 → Prop}
    (h : Launchpad.entrypoint 0x400000000 s = .ok u s') (hop : opOf s = 9)
    (hP : Spec.InputLaidOut s) (hsp : s.stackSp = 0x200001000)
    (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey)
    (hT22 : TransferCheckedSpecFor P s.cpiHandler token2022Key)
    (hPA : MintLocal P s (acc s 3)) (hPB : MintLocal P s (acc s 4))
    (hM : MintToSpec s.cpiHandler tokenProgramKey) :
    nAcc s = 14 ∧ 25 ≤ s.readU64 (ixAt s) ∧ LiqOk s (progIdOf s) (walkLiq s 0x400000008) ∧
    0 < s.readU64 (ixAt s + 8 + 1) ∧ 0 < s.readU64 (ixAt s + 8 + 9) ∧
    (FirstDeposit s s' (walkLiq s 0x400000008) (s.readU64 (ixAt s + 8 + 1)) (s.readU64 (ixAt s + 8 + 9))
        (s.readU64 (ixAt s + 8 + 17)) ∨
     LaterDeposit s s' (walkLiq s 0x400000008) (s.readU64 (ixAt s + 8 + 1)) (s.readU64 (ixAt s + 8 + 9))
        (s.readU64 (ixAt s + 8 + 17))) := by
  have hP' := hP
  entry_intro h hop s hlen hn
  have hn' : (nAcc s).toNat = 14 := by unfold nAcc; rw [hn]; rfl
  obtain ⟨g0, g1, g2, g3, g4⟩ := deposit_ok (by rw [hsp]; decide) (liqLayout_nd hP' hsp hn') hT hT22 hPA hPB hM h
  exact ⟨hn, g0, g1, g2, g3, g4⟩

/-- The entrypoint: every successful run whose instruction is Withdraw (byte 10), under `withdraw_ok`'s
assumptions (the two mints, accounts 4 and 5, with `P`), the input laid out as the runtime does and the loader's
stack. -/
theorem entrypoint_withdraw {s s' : SvmState} {u : Unit} {P : Mem → UInt64 → UInt64 → Prop}
    (h : Launchpad.entrypoint 0x400000000 s = .ok u s') (hop : opOf s = 10)
    (hP : Spec.InputLaidOut s) (hsp : s.stackSp = 0x200001000)
    (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey)
    (hT22 : TransferCheckedSpecFor P s.cpiHandler token2022Key)
    (hPA : MintLocal P s (acc s 3)) (hPB : MintLocal P s (acc s 4))
    (hB : BurnSpec s.cpiHandler tokenProgramKey) :
    nAcc s = 14 ∧ 25 ≤ s.readU64 (ixAt s) ∧ LiqOk s (progIdOf s) (walkLiq s 0x400000008) ∧
    (s.readU64 (acc s 1 + 88 + 328)).toNat ≤ (s.readU64 (acc s 1 + 88 + 224)).toNat ∧
    (s.readU64 (ixAt s + 8 + 1)).toNat ≤
      (s.readU64 (acc s 1 + 88 + 224)).toNat - (s.readU64 (acc s 1 + 88 + 328)).toNat ∧
    ∃ outA outB newA newB newSupply,
      WithdrawMath (s.readU64 (ixAt s + 8 + 1)) (s.readU64 (acc s 1 + 88 + 208))
        (s.readU64 (acc s 1 + 88 + 216)) (s.readU64 (acc s 1 + 88 + 224))
        (s.readU64 (ixAt s + 8 + 9)) (s.readU64 (ixAt s + 8 + 17)) outA outB newA newB newSupply ∧
      Withdrawn s s' (walkLiq s 0x400000008) (s.readU64 (ixAt s + 8 + 1)) outA outB newA newB newSupply := by
  have hP' := hP
  entry_intro h hop s hlen hn
  have hn' : (nAcc s).toNat = 14 := by unfold nAcc; rw [hn]; rfl
  obtain ⟨g0, g1, g2, g3, g4⟩ := withdraw_ok (by rw [hsp]; decide) (liqLayout_nd hP' hsp hn') hT hT22 hPA hPB hB h
  exact ⟨hn, g0, g1, g2, g3, g4⟩

end LaunchpadProofs
