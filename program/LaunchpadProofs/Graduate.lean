import LaunchpadProofs.Arith

/-!
# Graduate, whole (Layer 2)

`graduate_ok`: a successful Graduate was given a pool of this program's (writable, owned, a pool's size and
magic, not a duplicate) whose curve is complete with SOL in it, followed by Config (writable, owned, Config's
size and magic, not a duplicate), the Config the pool recorded at its launch; and it left memory exactly as
`graduated` says: the pool's reserves become
the 20% kept back and the SOL taken in, its virtual reserves 0, its fee the LP fee, its shares and locked
shares `⌊√(A·B)⌋` exactly (`sh² ≤ A·B < (sh+1)²`, with `A` the 20% and `B` the SOL), its phase the AMM's;
Config's count of graduations one more (at most `2^64 - 1`); one event logged. Nothing else changed: no lamports and no token moved.
The square root works on the stack (`sqrtProduct`), so the writes are to a state `t` that differs from the one
before only below the stack pointer (`StackOnly`).
-/

namespace LaunchpadProofs

open LeanSVM Kit Launchpad LeanAmm

set_option linter.unusedSimpArgs false

/-- The pool's record after graduation, written in the order the program writes it. -/
def graduatedPool (s : SvmState) (pool : Ptr) (sh : UInt64) : SvmState :=
  let d := pool + 88
  let s3 := ((s.writeU64 (d + 208) ammTokens).writeU64 (d + 232) 0).writeU64 (d + 240) 0
  let s4 := s3.writeU16 (d + 12) (s3.readU16 (d + 268))
  ((s4.writeU64 (d + 224) sh).writeU64 (d + 328) sh).writeU8 (d + 257) 2

/-- The whole state after a graduation: the pool's record, Config's counter, the event. -/
def graduated (s : SvmState) (pool cfg : Ptr) (resB sh : UInt64) : SvmState :=
  let p := graduatedPool s pool sh
  let g := cfg + 88 + 360
  let s8 := p.writeU64 g (satAdd (p.readU64 g) 1)
  { s8 with logs := s8.logs ++ [logLine 3 ammTokens resB sh 0] }

/-- The shares of a graduation: `⌊√(A·B)⌋`, more than the 1,000 locked. -/
def GradShares (resB sh : UInt64) : Prop :=
  sh.toNat * sh.toNat ≤ ammTokens.toNat * resB.toNat ∧ ammTokens.toNat * resB.toNat < (sh.toNat + 1) * (sh.toNat + 1) ∧
  1000 < sh

theorem graduate_ok {pool progId : Ptr} {s s' : SvmState} {u : Unit} (hsp : 656 ≤ s.stackSp.toNat)
    (h : graduate pool progId s = .ok u s') :
    s.readU8 pool = 0xFF ∧ s.readU8 (Spec.nextAcc s pool) = 0xFF ∧
    PoolOk s pool progId ∧ s.readU8 (Spec.nextAcc s pool + 2) ≠ 0 ∧ ConfigOk s (Spec.nextAcc s pool) progId ∧
    key s (pool + 88 + 400) = key s (Spec.nextAcc s pool + 8) ∧
    s.readU8 (pool + 88 + 257) = phaseComplete ∧ 0 < s.readU64 (pool + 88 + 216) ∧
    ∃ sh t, GradShares (s.readU64 (pool + 88 + 216)) sh ∧ StackOnly s t ∧
      s' = graduated t pool (Spec.nextAcc s pool) (s.readU64 (pool + 88 + 216)) sh := by
  unfold graduate nextDistinct AccountView.requireNonDup Launchpad.checkPool checkConfig requireConfigOf
    AccountView.isWritable AccountView.ownerPtr AccountView.dataLen AccountView.dataPtr AccountView.keyPtr loadU64 loadU8
    loadU16 storeU64 storeU16 storeU8 log64 at h
  run_simp at h
  simp only [ABI.nonDupMarker, Launchpad.offMagic, cMagic, offPhase, Launchpad.offResB, Launchpad.offResA, Launchpad.offVirtA,
    Launchpad.offVirtB, offAmmLp, Launchpad.offFee, Launchpad.offShares, offLocked, cGraduations, phaseComplete,
    phaseAmm, gt_iff_lt, UInt64.add_zero, offConfig] at h
  simp only [ite_err_ok, SvmStep.ok.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc, h10, h11, h⟩ := h
  obtain ⟨sh, t, hq, k⟩ := bind_ok h
  have hS := sqrtProduct_ok hsp hq
  have hO := (sqrtProduct_stack hsp hq).1
  run_simp at k
  simp only [ite_err_ok, SvmStep.ok.injEq, gt_iff_lt] at k
  obtain ⟨k1, k⟩ := k
  rw [addStat_bind] at k
  run_simp at k
  simp only [SvmStep.ok.injEq] at k
  obtain ⟨-, rfl⟩ := k
  refine ⟨h0, h1, ⟨⟨h3, h4, h5⟩, h2⟩, h6, ⟨h7, h8, h9⟩, hc, h10, h11, sh, t, ⟨hS.1, hS.2, k1⟩, hO, ?_⟩
  unfold graduated graduatedPool logLine
  rfl

end LaunchpadProofs

namespace LaunchpadProofs

open LeanSVM Kit Launchpad LeanAmm

/-- The entrypoint: every successful run whose instruction is Graduate (byte 7) was given exactly two accounts,
and is `graduate_ok` of the input walk's first and second accounts (`acc s 0`, `acc s 1`): the pool, then
Config. Stated for every input, not for accounts picked to fit. -/
theorem entrypoint_graduate {s s' : SvmState} {u : Unit} (hsp : s.stackSp = 0x200001000)
    (h : Launchpad.entrypoint 0x400000000 s = .ok u s') (hop : opOf s = 7) :
    nAcc s = 2 ∧ 1 ≤ s.readU64 (ixAt s) ∧
    s.readU8 (acc s 0) = 0xFF ∧ s.readU8 (acc s 1) = 0xFF ∧
    PoolOk s (acc s 0) (progIdOf s) ∧ s.readU8 (acc s 1 + 2) ≠ 0 ∧ ConfigOk s (acc s 1) (progIdOf s) ∧
    key s (acc s 0 + 88 + 400) = key s (acc s 1 + 8) ∧
    s.readU8 (acc s 0 + 88 + 257) = phaseComplete ∧ 0 < s.readU64 (acc s 0 + 88 + 216) ∧
    ∃ sh t, GradShares (s.readU64 (acc s 0 + 88 + 216)) sh ∧ StackOnly s t ∧
      s' = graduated t (acc s 0) (acc s 1) (s.readU64 (acc s 0 + 88 + 216)) sh := by
  entry_intro h hop s hlen hn
  obtain ⟨g0, g1, g2, g3, g4, gc, g5, g6, g7, g8⟩ := graduate_ok (by rw [hsp]; decide) h
  have e1 : acc s 1 = Spec.nextAcc s 17179869192 := rfl
  simp only [nAcc, ixAt, acc, progIdOf, e1, UInt64.reduceAdd] at *
  exact ⟨hn, hlen, g0, g1, g2, g3, g4, gc, g5, g6, g7, g8⟩

end LaunchpadProofs
