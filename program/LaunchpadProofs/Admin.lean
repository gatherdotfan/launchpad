import LaunchpadProofs.Checks

/-!
# The admin's instructions, whole (Layer 2)

UpdateParams, SetRole and SetLeanPool: each runs only when Config's recorded admin signed, changes only
Config, and changes it exactly as stated.
-/

namespace LaunchpadProofs

open LeanSVM Kit Launchpad LeanAmm

set_option linter.unusedSimpArgs false

/-- What `adminAccounts` tests: the first account signed and is the admin Config records; the second is
Config, writable; neither is a duplicate. -/
structure AdminOk (s : SvmState) (admin progId : Ptr) : Prop where
  nonDup : s.readU8 admin = 0xFF
  cfgNonDup : s.readU8 (Spec.nextAcc s admin) = 0xFF
  signer : s.readU8 (admin + 1) ≠ 0
  writable : s.readU8 (Spec.nextAcc s admin + 2) ≠ 0
  config : ConfigOk s (Spec.nextAcc s admin) progId
  isAdmin : key s (Spec.nextAcc s admin + 88 + 16) = key s (admin + 8)

theorem adminAccounts_ok {a0 progId cfg : Ptr} {s s' : SvmState}
    (h : adminAccounts a0 progId s = .ok cfg s') : cfg = Spec.nextAcc s a0 ∧ s' = s ∧ AdminOk s a0 progId := by
  unfold adminAccounts nextDistinct AccountView.requireNonDup checkConfig AccountView.isWritable
    AccountView.isSigner AccountView.ownerPtr AccountView.dataLen AccountView.dataPtr AccountView.keyPtr loadU64 at h
  run_simp at h
  simp only [ABI.nonDupMarker, cMagic, cAdmin, UInt64.add_zero, ite_err_ok, SvmStep.ok.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, h0, h1, h2, h3, ⟨h4, h5, h6⟩, h7⟩

/-- UpdateParams' instruction data, as it must be: each parameter within its hard cap, the creator's share
of the curve fee within the fee, the graduation target and the buyback limit within their bounds. -/
structure ParamsOk (s : SvmState) (ix : Ptr) : Prop where
  curveFee : s.readU16 (ix + 1) ≤ capCurveFee
  curveCreator : s.readU16 (ix + 3) ≤ capCurveCreator
  snipeStart : s.readU16 (ix + 5) ≤ capSnipeStart
  snipeSlots : s.readU16 (ix + 7) ≤ capSnipeSlots
  devBuyCap : s.readU16 (ix + 9) ≤ capDevBuy
  ammLp : s.readU16 (ix + 11) ≤ capAmmLp
  ammProtocol : s.readU16 (ix + 13) ≤ capAmmProtocol
  ammCreator : s.readU16 (ix + 15) ≤ capAmmCreator
  creatorWithinFee : s.readU16 (ix + 3) ≤ s.readU16 (ix + 1)
  graduationMin : minGraduation ≤ s.readU64 (ix + 17)
  graduationMax : s.readU64 (ix + 17) ≤ capGraduation
  buybackPos : 0 < s.readU64 (ix + 25)
  buybackMax : s.readU64 (ix + 25) ≤ capBuyback

/-- Config's data (at `c`) after UpdateParams: the eight fee parameters, the graduation target and the
buyback limit, copied from the instruction data (at `ix`); nothing else. -/
def paramsSet (s : SvmState) (c ix : Ptr) : SvmState :=
  (((((((((s.writeU16 (c + 272) (s.readU16 (ix + 1))).writeU16 (c + 274) (s.readU16 (ix + 3))).writeU16
    (c + 276) (s.readU16 (ix + 5))).writeU16 (c + 278) (s.readU16 (ix + 7))).writeU16 (c + 280)
    (s.readU16 (ix + 9))).writeU16 (c + 282) (s.readU16 (ix + 11))).writeU16 (c + 284)
    (s.readU16 (ix + 13))).writeU16 (c + 286) (s.readU16 (ix + 15))).writeU64 (c + 288)
    (s.readU64 (ix + 17))).writeU64 (c + 296) (s.readU64 (ix + 25))

theorem updateParams_ok {a0 progId ixPtr : Ptr} {ixLen : UInt64} {s s' : SvmState} {u : Unit}
    (h : updateParams a0 progId ixPtr ixLen s = .ok u s') :
    33 ≤ ixLen ∧ AdminOk s a0 progId ∧ ParamsOk s ixPtr ∧
    s' = paramsSet s (Spec.nextAcc s a0 + 88) ixPtr := by
  unfold updateParams cappedU16 loadU16 loadU64 storeU16 storeU64 AccountView.dataPtr at h
  run_simp at h
  obtain ⟨hl, h⟩ := ite_err_ok.mp h
  obtain ⟨cfg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl, hadm⟩ := adminAccounts_ok h1
  run_simp at h
  simp only [ite_err_ok, SvmStep.ok.injEq, Bool.and_eq_true, decide_eq_true_eq, cCurveFee, cCurveCreator,
    cSnipeStart, cSnipeSlots, cDevBuyCap, cAmmLp, cAmmProtocol, cAmmCreator, cGraduation, cMaxBuyback] at h
  obtain ⟨p1, p3, p5, p7, p9, p11, p13, p15, pc, ⟨g1, g2⟩, ⟨b1, b2⟩, -, rfl⟩ := h
  exact ⟨hl, hadm, ⟨p1, p3, p5, p7, p9, p11, p13, p15, pc, g1, g2, b1, b2⟩, rfl⟩

/-- The entrypoint: every successful run whose instruction is UpdateParams (byte 1). -/
theorem entrypoint_updateParams {s s' : SvmState} {u : Unit}
    (h : Launchpad.entrypoint 0x400000000 s = .ok u s') (hop : opOf s = 1) :
    nAcc s = 2 ∧ 33 ≤ s.readU64 (ixAt s) ∧ AdminOk s (acc s 0) (progIdOf s) ∧ ParamsOk s (ixAt s + 8) ∧
    s' = paramsSet s (acc s 1 + 88) (ixAt s + 8) := by
  entry_intro h hop s hlen hn
  obtain ⟨g0, g1, g2, g3⟩ := updateParams_ok h
  have e1 : acc s 1 = Spec.nextAcc s 17179869192 := rfl
  simp only [nAcc, ixAt, acc, progIdOf, e1, UInt64.reduceAdd] at *
  exact ⟨hn, g0, g1, g2, g3⟩

/-- SetLeanPool: the admin's checks; the third account is a pool of this program's, of LEAN (the mint Config
records) against wSOL, already an AMM pool; its key is not all zeros (so the slot is filled) and not the
keeper's; Config had no LEAN pool; and the only change is the pool's address, recorded in Config. -/
theorem setLeanPool_ok {a0 progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : setLeanPool a0 progId s = .ok u s') :
    let cfg := Spec.nextAcc s a0
    let pool := Spec.nextAcc s cfg
    AdminOk s a0 progId ∧ s.readU8 pool = 0xFF ∧ PoolRead s pool progId ∧
    s.readU64 (cfg + 88 + 144) = 0 ∧ s.readU64 (cfg + 88 + 152) = 0 ∧
    s.readU64 (cfg + 88 + 160) = 0 ∧ s.readU64 (cfg + 88 + 168) = 0 ∧
    key s (pool + 88 + 16) = key s (cfg + 88 + 112) ∧ key s (pool + 88 + 48) = wsolKey ∧
    s.readU8 (pool + 88 + 257) = phaseAmm ∧ key s (pool + 8) ≠ (0, 0, 0, 0) ∧
    key s (cfg + 88 + 48) ≠ key s (pool + 8) ∧
    s' = keyCopy s (cfg + 88 + 144) (pool + 8) := by
  unfold setLeanPool at h
  obtain ⟨cfg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl, hadm⟩ := adminAccounts_ok h1
  unfold nextDistinct AccountView.requireNonDup loadU64 loadU8 AccountView.dataPtr AccountView.keyPtr at h
  run_simp at h
  simp only [ite_err_ok, ABI.nonDupMarker] at h
  obtain ⟨hnd, h⟩ := h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  obtain ⟨rfl, hp⟩ := checkPoolRead_ok h2
  unfold isWsol keyIs loadU64 at h
  run_simp at h
  simp only [ite_err_ok, SvmStep.ok.injEq, Bool.and_eq_true, beq_iff_eq, UInt64.reduceAdd, cLeanPool, cLeanMint,
    Launchpad.offMintA, Launchpad.offMintB, offPhase, cKeeper, phaseAmm, UInt64.add_zero, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨z0, z1⟩, z2⟩, z3⟩, hm, ⟨⟨⟨w0, w1⟩, w2⟩, w3⟩, hph, hz, hk, -, rfl⟩ := h
  refine ⟨hadm, hnd, hp, z0, z1, z2, z3, hm, by simp only [key, wsolKey, w0, w1, w2, w3], hph, ?_, hk, rfl⟩
  intro e
  simp only [key, Prod.mk.injEq] at e
  obtain ⟨e0, e1, e2, e3⟩ := e
  simp only [e0, e1, e2, e3, beq_self_eq_true, Bool.true_and, Bool.and_true] at hz
  simp_all


/-- SetRole: the admin's checks; a third account, not a duplicate; and, by the instruction's second byte, the
third account's address becomes Config's keeper (0, if it is not Config's LEAN pool) or admin (1), or, if it is
a wSOL token account other than Config's buyback vault, its treasury (2). Nothing else changes. -/
theorem setRole_ok {a0 progId ixPtr : Ptr} {ixLen : UInt64} {s s' : SvmState} {u : Unit}
    (h : setRole a0 progId ixPtr ixLen s = .ok u s') :
    let cfg := Spec.nextAcc s a0
    let target := Spec.nextAcc s cfg
    2 ≤ ixLen ∧ AdminOk s a0 progId ∧ s.readU8 target = 0xFF ∧
    ((s.readU8 (ixPtr + 1) = 0 ∧ key s (cfg + 88 + 144) ≠ key s (target + 8) ∧
       s' = keyCopy s (cfg + 88 + 48) (target + 8)) ∨
     (s.readU8 (ixPtr + 1) = 1 ∧ s' = keyCopy s (cfg + 88 + 16) (target + 8)) ∨
     (s.readU8 (ixPtr + 1) = 2 ∧ WsolAccount s target ∧ key s (cfg + 88 + 176) ≠ key s (target + 8) ∧
       s' = keyCopy s (cfg + 88 + 80) (target + 8))) := by
  unfold setRole at h
  simp only [require_bind, decide_eq_true_eq] at h
  obtain ⟨hl, h⟩ := ite_err_ok.mp h
  obtain ⟨cfg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl, hadm⟩ := adminAccounts_ok h1
  unfold nextDistinct AccountView.requireNonDup loadU8 AccountView.dataPtr AccountView.keyPtr at h
  set_option simprocs false in simp only [bind_bind', load8_bind, nextCursor_bind, require_bind, pure_bind',
    ite_err_ok] at h
  obtain ⟨hnd, h⟩ := h
  simp only [beq_iff_eq, ABI.nonDupMarker] at hnd
  refine ⟨hl, hadm, hnd, ?_⟩
  generalize s1.readU8 (ixPtr + 1) = w at h ⊢
  by_cases w0 : w = 0
  · subst w0; simp only [beq_self_eq_true, ite_true, pubkeyEq_bind, require_bind, pubkeyCopy_run,
      SvmStep.ok.injEq, cKeeper, cLeanPool, ite_err_ok, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact Or.inl ⟨rfl, h.1, h.2.2.symm⟩
  by_cases w1 : w = 1
  · subst w1; simp (config := { decide := true }) only [beq_self_eq_true, ite_true, ite_false, pubkeyCopy_run,
      SvmStep.ok.injEq, cAdmin] at h
    exact Or.inr (Or.inl ⟨rfl, h.2.symm⟩)
  by_cases w2 : w = 2
  · subst w2; simp (config := { decide := true }) only [beq_self_eq_true, ite_true, ite_false] at h
    obtain ⟨_, s2, h2, h⟩ := bind_ok h
    obtain ⟨rfl, hw⟩ := checkWsolAccount_ok h2
    simp only [pubkeyEq_bind, require_bind, pubkeyCopy_run, SvmStep.ok.injEq, cTreasury, cBuybackVault, ite_err_ok,
      Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact Or.inr (Or.inr ⟨rfl, hw, h.1, h.2.2.symm⟩)
  have n0 : (w == 0) = false := by simpa using w0
  have n1 : (w == 1) = false := by simpa using w1
  have n2 : (w == 2) = false := by simpa using w2
  simp only [n0, n1, n2, Bool.false_eq_true, ite_false] at h
  cases h

/-- The entrypoint: every successful run whose instruction is SetLeanPool (byte 3), for the input walk's
accounts (admin, Config, pool); the instruction data holds at least its opcode byte. -/
theorem entrypoint_setLeanPool {s s' : SvmState} {u : Unit}
    (h : Launchpad.entrypoint 0x400000000 s = .ok u s') (hop : opOf s = 3) :
    nAcc s = 3 ∧ 1 ≤ s.readU64 (ixAt s) ∧ AdminOk s (acc s 0) (progIdOf s) ∧ s.readU8 (acc s 2) = 0xFF ∧
    PoolRead s (acc s 2) (progIdOf s) ∧
    s.readU64 (acc s 1 + 88 + 144) = 0 ∧ s.readU64 (acc s 1 + 88 + 152) = 0 ∧
    s.readU64 (acc s 1 + 88 + 160) = 0 ∧ s.readU64 (acc s 1 + 88 + 168) = 0 ∧
    key s (acc s 2 + 88 + 16) = key s (acc s 1 + 88 + 112) ∧ key s (acc s 2 + 88 + 48) = wsolKey ∧
    s.readU8 (acc s 2 + 88 + 257) = phaseAmm ∧ key s (acc s 2 + 8) ≠ (0, 0, 0, 0) ∧
    key s (acc s 1 + 88 + 48) ≠ key s (acc s 2 + 8) ∧
    s' = keyCopy s (acc s 1 + 88 + 144) (acc s 2 + 8) := by
  entry_intro h hop s hlen hn
  have g := setLeanPool_ok h
  have e1 : acc s 1 = Spec.nextAcc s 17179869192 := rfl
  have e2 : acc s 2 = Spec.nextAcc s (Spec.nextAcc s 17179869192) := rfl
  simp only [nAcc, ixAt, acc, progIdOf, e1, e2, UInt64.reduceAdd] at *
  exact ⟨hn, hlen, g⟩

/-- The entrypoint: every successful run whose instruction is SetRole (byte 2), for the input walk's
accounts (admin, Config, the new holder of the role). -/
theorem entrypoint_setRole {s s' : SvmState} {u : Unit}
    (h : Launchpad.entrypoint 0x400000000 s = .ok u s') (hop : opOf s = 2) :
    nAcc s = 3 ∧ 2 ≤ s.readU64 (ixAt s) ∧ AdminOk s (acc s 0) (progIdOf s) ∧ s.readU8 (acc s 2) = 0xFF ∧
    ((s.readU8 (ixAt s + 8 + 1) = 0 ∧ key s (acc s 1 + 88 + 144) ≠ key s (acc s 2 + 8) ∧
       s' = keyCopy s (acc s 1 + 88 + 48) (acc s 2 + 8)) ∨
     (s.readU8 (ixAt s + 8 + 1) = 1 ∧ s' = keyCopy s (acc s 1 + 88 + 16) (acc s 2 + 8)) ∨
     (s.readU8 (ixAt s + 8 + 1) = 2 ∧ WsolAccount s (acc s 2) ∧ key s (acc s 1 + 88 + 176) ≠ key s (acc s 2 + 8) ∧
      s' = keyCopy s (acc s 1 + 88 + 80) (acc s 2 + 8))) := by
  entry_intro h hop s hlen hn
  have g := setRole_ok h
  have e1 : acc s 1 = Spec.nextAcc s 17179869192 := rfl
  have e2 : acc s 2 = Spec.nextAcc s (Spec.nextAcc s 17179869192) := rfl
  simp only [nAcc, ixAt, acc, progIdOf, e1, e2, UInt64.reduceAdd] at *
  exact ⟨hn, g⟩

end LaunchpadProofs
