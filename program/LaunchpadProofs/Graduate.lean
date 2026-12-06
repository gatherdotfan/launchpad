import LaunchpadProofs.Checks

/-!
# Graduate, whole (Layer 2)

`graduate_ok`: a successful Graduate was given a pool of this program's (writable, owned, a pool's size and
magic, not a duplicate) whose curve is complete with SOL in it, followed by Config (writable, owned, Config's
size and magic, not a duplicate); and it left memory exactly as `graduated` says: the pool's reserves become
the 20% kept back and the SOL taken in, its virtual reserves 0, its fee the LP fee, its shares and locked
shares `firstShares`, its phase the AMM's; Config's count of graduations one more; one event logged. Nothing
else changed: no lamports and no token moved.
-/

namespace LaunchpadProofs

open LeanSVM Kit Launchpad LeanAmm

set_option linter.unusedSimpArgs false

/-- The pool's record after graduation, written in the order the program writes it. -/
def graduatedPool (s : SvmState) (pool : Ptr) : SvmState :=
  let d := pool + 88
  let sh := firstShares ammTokens (s.readU64 (d + 216))
  let s3 := ((s.writeU64 (d + 208) ammTokens).writeU64 (d + 232) 0).writeU64 (d + 240) 0
  let s4 := s3.writeU16 (d + 12) (s3.readU16 (d + 268))
  ((s4.writeU64 (d + 224) sh).writeU64 (d + 328) sh).writeU8 (d + 257) 2

/-- The whole state after a graduation: the pool's record, Config's counter, the event. -/
def graduated (s : SvmState) (pool cfg : Ptr) : SvmState :=
  let resB := s.readU64 (pool + 88 + 216)
  let p := graduatedPool s pool
  let g := cfg + 88 + 360
  let s8 := p.writeU64 g (p.readU64 g + 1)
  { s8 with logs := s8.logs ++ [logLine 3 ammTokens resB (firstShares ammTokens resB) 0] }

theorem graduate_ok {pool progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : graduate pool progId s = .ok u s') :
    s.readU8 pool = 0xFF ∧ s.readU8 (Spec.nextAcc s pool) = 0xFF ∧
    PoolOk s pool progId ∧ s.readU8 (Spec.nextAcc s pool + 2) ≠ 0 ∧ ConfigOk s (Spec.nextAcc s pool) progId ∧
    s.readU8 (pool + 88 + 257) = phaseComplete ∧ 0 < s.readU64 (pool + 88 + 216) ∧
    1000 < firstShares ammTokens (s.readU64 (pool + 88 + 216)) ∧
    ((graduatedPool s pool).readU64 (Spec.nextAcc s pool + 88 + 360)).toNat + 1 < 2 ^ 64 ∧
    s' = graduated s pool (Spec.nextAcc s pool) := by
  unfold graduate nextDistinct AccountView.requireNonDup Launchpad.checkPool checkConfig AccountView.isWritable
    AccountView.ownerPtr AccountView.dataLen AccountView.dataPtr addAt loadU64 loadU8 loadU16 storeU64 storeU16 storeU8
    log64 at h
  run_simp at h
  simp only [ABI.nonDupMarker, Launchpad.offMagic, cMagic, offPhase, Launchpad.offResB, Launchpad.offResA, Launchpad.offVirtA,
    Launchpad.offVirtB, offAmmLp, Launchpad.offFee, Launchpad.offShares, offLocked, cGraduations, phaseComplete,
    phaseAmm, gt_iff_lt, UInt64.add_zero] at h
  simp only [ite_err_ok, SvmStep.ok.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -, rfl⟩ := h
  refine ⟨h0, h1, ⟨⟨h3, h4, h5⟩, h2⟩, h6, ⟨h7, h8, h9⟩, h10, h11, h12, h13, ?_⟩
  unfold graduated graduatedPool logLine
  rfl

end LaunchpadProofs

namespace LaunchpadProofs

open LeanSVM Kit Launchpad LeanAmm

/-- The entrypoint: every successful run whose instruction is Graduate (byte 7) was given exactly two accounts,
and is `graduate_ok` of the input walk's first and second accounts (`acc s 0`, `acc s 1`): the pool, then
Config. Stated for every input, not for accounts picked to fit. -/
theorem entrypoint_graduate {s s' : SvmState} {u : Unit}
    (h : Launchpad.entrypoint 0x400000000 s = .ok u s') (hop : opOf s = 7) :
    nAcc s = 2 ∧ 1 ≤ s.readU64 (ixAt s) ∧
    s.readU8 (acc s 0) = 0xFF ∧ s.readU8 (acc s 1) = 0xFF ∧
    PoolOk s (acc s 0) (progIdOf s) ∧ s.readU8 (acc s 1 + 2) ≠ 0 ∧ ConfigOk s (acc s 1) (progIdOf s) ∧
    s.readU8 (acc s 0 + 88 + 257) = phaseComplete ∧ 0 < s.readU64 (acc s 0 + 88 + 216) ∧
    1000 < firstShares ammTokens (s.readU64 (acc s 0 + 88 + 216)) ∧
    ((graduatedPool s (acc s 0)).readU64 (acc s 1 + 88 + 360)).toNat + 1 < 2 ^ 64 ∧
    s' = graduated s (acc s 0) (acc s 1) := by
  unfold Launchpad.entrypoint Input.parseIxOnly Input.numAccounts Input.firstAccount loadU8 at h
  have hop' : s.readU8 (Spec.skipV s (17179869184 + 8) (s.readU64 17179869184).toNat + 8) = 7 := hop
  set_option simprocs false in simp only [bind_bind', load64_bind, load8_bind, skipAccounts_bind, pure_bind', require_bind, UInt64.add_zero] at h
  generalize s.readU8 (Spec.skipV s (17179869184 + 8) (s.readU64 17179869184).toNat + 8) = b at h hop'
  subst hop'
  simp (config := { decide := true }) only [ite_false, ite_true, require_bind, ite_err_ok, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨hlen, hn, h⟩ := h
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := graduate_ok h
  have e1 : acc s 1 = Spec.nextAcc s 17179869192 := rfl
  simp only [nAcc, ixAt, acc, progIdOf, e1, UInt64.reduceAdd] at *
  exact ⟨hn, hlen, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩

end LaunchpadProofs
