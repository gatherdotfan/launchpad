import Kit

/-!
# A lamport escrow, proven

A program-owned account holds lamports between a maker and a taker. Anyone may pay into it (a plain system
transfer). Lamports leave it only to the taker with the maker's signature, or back to the maker with the
taker's signature: each side can only give the funds to the other.

Accounts: 0 the escrow (writable, owned by this program, 64 bytes of data: the maker's key, then the
          taker's); 1 the maker; 2 the taker.

Instruction data: `0` Init: store accounts 1 and 2 as maker and taker. The escrow and the maker must sign,
and the escrow's data must still be all zero (so it cannot be initialised twice).
`1` + u64 amount: Release that many lamports to the taker; the maker signs.
`2` + u64 amount: Refund that many lamports to the maker; the taker signs.
-/

namespace RefProgs.Escrow

open LeanSVM Kit

@[inline] def checkEscrow (escrow : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireWritable escrow
  requireOwner escrow progId Err.illegalOwner
  let len ← AccountView.dataLen escrow
  SolanaM.require (len == 64) Err.invalidAccountData

@[inline] def init (escrow maker taker : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireSigner escrow
  requireSigner maker
  checkEscrow escrow progId
  let w0 ← AccountView.readDataU64 escrow 0
  let w1 ← AccountView.readDataU64 escrow 8
  let w2 ← AccountView.readDataU64 escrow 16
  let w3 ← AccountView.readDataU64 escrow 24
  let w4 ← AccountView.readDataU64 escrow 32
  let w5 ← AccountView.readDataU64 escrow 40
  let w6 ← AccountView.readDataU64 escrow 48
  let w7 ← AccountView.readDataU64 escrow 56
  SolanaM.require ((w0 ||| w1 ||| w2 ||| w3 ||| w4 ||| w5 ||| w6 ||| w7) == 0) Err.accountAlreadyInitialized
  copyKey (AccountView.dataPtr escrow) (AccountView.keyPtr maker)
  copyKey (AccountView.dataPtr escrow + 32) (AccountView.keyPtr taker)

/-- Pay `amt` from the escrow to `payee`, with `approver`'s signature; both stored keys must match. -/
@[inline] def settle (escrow maker taker approver payee : AccountView) (progId : Ptr) (amt : UInt64) :
    SolanaM Unit := do
  requireSigner approver
  checkEscrow escrow progId
  requireKey maker (AccountView.dataPtr escrow) Err.illegalOwner
  requireKey taker (AccountView.dataPtr escrow + 32) Err.illegalOwner
  requireWritable payee
  moveLamports escrow payee amt

@[inline] def process (escrow maker taker : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) :
    SolanaM Unit := do
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    init escrow maker taker progId
  else if op == 1 then
    SolanaM.require (ix.len >= 9) Err.invalidInstructionData
    let amt ← loadU64 ix.ptr 1
    settle escrow maker taker maker taker progId amt
  else if op == 2 then
    SolanaM.require (ix.len >= 9) Err.invalidInstructionData
    let amt ← loadU64 ix.ptr 1
    settle escrow maker taker taker maker progId amt
  else
    SolanaM.fail Err.invalidInstructionData

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (escrow, maker, taker, ix, progId) ← Input.parseStrict3 input
  process escrow maker taker ix progId

/-! ## Proofs

What each instruction does when it succeeds, on the program's state just after parsing. `Layout` is the one
assumption, about where the loader put the three accounts (see `Kit.Lamports`): the escrow's balance is
apart from the maker's and the taker's, the taker's key is apart from the first 32 bytes of the escrow's
data, and nothing runs past the end of memory. -/

def Layout (escrow maker taker : AccountView) : Prop :=
  Apart (escrow + 72) (maker + 72) ∧ Apart (escrow + 72) (taker + 72) ∧ escrow + 88 ≤ 0xFFFFFFFFFFFFFFBF ∧
  (taker + 8 + 32 ≤ escrow + 88 ∨ escrow + 88 + 32 ≤ taker + 8) ∧ taker + 8 ≤ 0xFFFFFFFFFFFFFFDF

/-- Init succeeded: the escrow and the maker signed, the escrow is this program's and was all zero, and now
holds the maker's key then the taker's; no byte outside those 64 changed, nor anything else. -/
def InitDone (escrow maker taker : AccountView) (progId : Ptr) (s s' : SvmState) : Prop :=
  s.readU8 (escrow + 1) ≠ 0 ∧ s.readU8 (maker + 1) ≠ 0 ∧ key s (escrow + 40) = key s progId ∧
  key s (escrow + 88) = (0, 0, 0, 0) ∧ key s (escrow + 88 + 32) = (0, 0, 0, 0) ∧
  key s' (escrow + 88) = key s (maker + 8) ∧ key s' (escrow + 88 + 32) = key s (taker + 8) ∧
  (∀ x, x < escrow + 88 ∨ escrow + 88 + 64 ≤ x → s'.mem x = s.mem x) ∧ { s' with mem := s.mem } = s

/-- A payment succeeded: `approver` signed, the maker and taker are the ones the escrow stores, the escrow is
this program's, exactly `amt` moved from the escrow to `payee`, the two balances' total is unchanged, and
nothing else changed. -/
def SettleDone (escrow maker taker approver payee : AccountView) (progId : Ptr) (amt : UInt64)
    (s s' : SvmState) : Prop :=
  s.readU8 (approver + 1) ≠ 0 ∧ key s (maker + 8) = key s (escrow + 88) ∧
  key s (taker + 8) = key s (escrow + 88 + 32) ∧ key s (escrow + 40) = key s progId ∧
  (bal s' escrow).toNat = (bal s escrow).toNat - amt.toNat ∧
  (bal s' payee).toNat = (bal s payee).toNat + amt.toNat ∧
  (bal s' escrow).toNat + (bal s' payee).toNat = (bal s escrow).toNat + (bal s payee).toNat ∧
  (∀ x, Outside x (escrow + 72) → Outside x (payee + 72) → s'.mem x = s.mem x) ∧ { s' with mem := s.mem } = s

theorem checkEscrow_ok {escrow : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : checkEscrow escrow progId s = .ok u s') : key s (escrow + 40) = key s progId ∧ s' = s := by
  unfold checkEscrow at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hown, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  exact ⟨hown, (require_ok h).2⟩

theorem checkEscrow_readOnly (escrow : AccountView) (progId : Ptr) : ReadOnly (checkEscrow escrow progId) :=
  fun _ _ _ h => (checkEscrow_ok h).2

theorem checkEscrow_atomic (escrow : AccountView) (progId : Ptr) : Atomic (checkEscrow escrow progId) := by
  unfold checkEscrow
  refine Atomic.bind (requireWritable_readOnly _ _) (requireWritable_atomic _ _) fun _ => ?_
  refine Atomic.bind (requireOwner_readOnly _ _ _) (requireOwner_atomic _ _ _) fun _ => ?_
  exact Atomic.bind (readOnly_rawLoadU64 _) (atomic_rawLoadU64 _) fun _ => atomic_require _ _

theorem init_ok {escrow maker taker : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (hl : Layout escrow maker taker) (h : init escrow maker taker progId s = .ok u s') :
    InitDone escrow maker taker progId s s' := by
  obtain ⟨_, _, he, htk, ht⟩ := hl
  unfold init at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hse, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsm, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hown, hs⟩ := checkEscrow_ok h1; rw [hs] at h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hz, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  have hd1 : escrow + 88 ≤ 0xFFFFFFFFFFFFFFDF := by addr_omega
  have hd2 : escrow + 88 + 32 ≤ 0xFFFFFFFFFFFFFFDF := by addr_omega
  obtain ⟨hk1, hf1, hr1⟩ := copyKey_ok hd1 h1
  obtain ⟨hk2, hf2, hr2⟩ := copyKey_ok hd2 h
  refine ⟨hse, hsm, hown, ?_, ?_, ?_, ?_, fun x hx => ?_, ?_⟩
  · simp only [ABI.accDataOffset, UInt64.reduceAdd, beq_iff_eq, UInt64.or_eq_zero_iff,
      UInt64.add_zero] at hz
    simp only [key, UInt64.add_assoc, UInt64.reduceAdd, hz]
  · simp only [ABI.accDataOffset, UInt64.reduceAdd, beq_iff_eq, UInt64.or_eq_zero_iff,
      UInt64.add_zero] at hz
    simp only [key, UInt64.add_assoc, UInt64.reduceAdd, hz]
  · rw [key_congr hf2 (Or.inl (Std.le_refl _)) hd1 hd2]; exact hk1
  · rw [hk2]; exact key_congr hf1 htk ht hd1
  · have o2 : Outside32 x (escrow + 88 + 32) := by unfold Outside32; addr_omega
    have o1 : Outside32 x (escrow + 88) := by unfold Outside32; addr_omega
    rw [hf2 x o2, hf1 x o1]
  · calc { s' with mem := s.mem } = { ({ s' with mem := s1.mem }) with mem := s.mem } := rfl
      _ = s := by rw [hr2]; exact hr1

theorem settle_ok {escrow maker taker approver payee : AccountView} {progId : Ptr} {amt : UInt64}
    {s s' : SvmState} {u : Unit} (hap : Apart (escrow + 72) (payee + 72))
    (h : settle escrow maker taker approver payee progId amt s = .ok u s') :
    SettleDone escrow maker taker approver payee progId amt s s' := by
  unfold settle at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsig, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hown, hs⟩ := checkEscrow_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hm, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨ht, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨h1, _, h2, h3, h4, h5⟩ := moveLamports_ok hap h
  exact ⟨hsig, hm, ht, hown, h1, h2, h3, h4, h5⟩

theorem settle_atomic (escrow maker taker approver payee : AccountView) (progId : Ptr) (amt : UInt64) :
    Atomic (settle escrow maker taker approver payee progId amt) := by
  unfold settle
  refine Atomic.bind (requireSigner_readOnly _ _) (requireSigner_atomic _ _) fun _ => ?_
  refine Atomic.bind (checkEscrow_readOnly _ _) (checkEscrow_atomic _ _) fun _ => ?_
  refine Atomic.bind (requireKey_readOnly _ _ _) (requireKey_atomic _ _ _) fun _ => ?_
  refine Atomic.bind (requireKey_readOnly _ _ _) (requireKey_atomic _ _ _) fun _ => ?_
  refine Atomic.bind (requireWritable_readOnly _ _) (requireWritable_atomic _ _) fun _ => ?_
  exact moveLamports_atomic _ _ _

/-- Every successful run of the program, after parsing: Init, or a Release of the instruction's amount to
the taker that the maker signed, or a Refund of it to the maker that the taker signed; each did exactly
that. -/
def Outcome (escrow maker taker : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s s' : SvmState) :
    Prop :=
  (s.readU8 ix.ptr = 0 ∧ InitDone escrow maker taker progId s s') ∨
  (s.readU8 ix.ptr = 1 ∧ 9 ≤ ix.len ∧
    SettleDone escrow maker taker maker taker progId (s.readU64 (ix.ptr + 1)) s s') ∨
  (s.readU8 ix.ptr = 2 ∧ 9 ≤ ix.len ∧
    SettleDone escrow maker taker taker maker progId (s.readU64 (ix.ptr + 1)) s s')

theorem process_ok {escrow maker taker : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {s s' : SvmState} {u : Unit} (hl : Layout escrow maker taker)
    (h : process escrow maker taker ix progId s = .ok u s') : Outcome escrow maker taker ix progId s s' := by
  unfold process at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := require_ok h1; rw [hs] at h
  have h := load8_ok h
  rw [UInt64.add_zero] at h
  split at h
  · exact Or.inl ⟨by simpa using (by assumption : (s.readU8 ix.ptr == 0) = true), init_ok hl h⟩
  · split at h
    · obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨h9, hs⟩ := require_ok h1; rw [hs] at h
      have h := load64_ok h
      exact Or.inr (Or.inl ⟨by simpa using (by assumption : (s.readU8 ix.ptr == 1) = true),
        by simpa using h9, settle_ok hl.2.1 h⟩)
    · split at h
      · obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨h9, hs⟩ := require_ok h1; rw [hs] at h
        have h := load64_ok h
        exact Or.inr (Or.inr ⟨by simpa using (by assumption : (s.readU8 ix.ptr == 2) = true),
          by simpa using h9, settle_ok hl.1 h⟩)
      · cases h

/-- A failed run, after parsing, leaves the state as it was: the program does all its writes or none. -/
theorem process_atomic (escrow maker taker : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) :
    Atomic (process escrow maker taker ix progId) := by
  unfold process init
  refine Atomic.bind (readOnly_require _ _) (atomic_require _ _) fun _ => ?_
  refine Atomic.bind (readOnly_rawLoadU8 _) (atomic_rawLoadU8 _) fun _ => ?_
  refine Atomic.ite ?_ (Atomic.ite ?_ (Atomic.ite ?_ (atomic_fail _)))
  · refine Atomic.bind (requireSigner_readOnly _ _) (requireSigner_atomic _ _) fun _ => ?_
    refine Atomic.bind (requireSigner_readOnly _ _) (requireSigner_atomic _ _) fun _ => ?_
    refine Atomic.bind (checkEscrow_readOnly _ _) (checkEscrow_atomic _ _) fun _ => ?_
    iterate 8 refine Atomic.bind (readOnly_rawLoadU64 _) (atomic_rawLoadU64 _) fun _ => ?_
    refine Atomic.bind (readOnly_require _ _) (atomic_require _ _) fun _ => ?_
    -- the first copy never fails, so whatever the second does, a failure returns the state given
    intro s0 c s2 hc
    simp only [bind_apply, copyKey_eq] at hc
    cases hc
  · refine Atomic.bind (readOnly_require _ _) (atomic_require _ _) fun _ => ?_
    exact Atomic.bind (readOnly_rawLoadU64 _) (atomic_rawLoadU64 _) fun _ => settle_atomic _ _ _ _ _ _ _
  · refine Atomic.bind (readOnly_require _ _) (atomic_require _ _) fun _ => ?_
    exact Atomic.bind (readOnly_rawLoadU64 _) (atomic_rawLoadU64 _) fun _ => settle_atomic _ _ _ _ _ _ _

/-- The whole program: a successful run parsed three non-duplicate accounts and an instruction without
changing anything, and then, given where the loader put the accounts, did exactly what `Outcome` says. -/
theorem entrypoint_ok {input : Ptr} {s s' : SvmState} {u : Unit} (h : entrypoint input s = .ok u s') :
    ∃ escrow maker taker ix progId,
      Input.parseStrict3 input Err.invalidAccountData s = .ok (escrow, maker, taker, ix, progId) s ∧
      s.mem escrow = ABI.nonDupMarker ∧ s.mem maker = ABI.nonDupMarker ∧ s.mem taker = ABI.nonDupMarker ∧
      (Layout escrow maker taker → Outcome escrow maker taker ix progId s s') := by
  unfold entrypoint at h
  obtain ⟨⟨escrow, maker, taker, ix, progId⟩, s1, h1, hp⟩ := bind_ok h
  obtain ⟨hs, _, he, hm, ht⟩ := Input.parseStrict3_sound input _ s s1 escrow maker taker ix progId h1
  rw [hs] at h1 hp
  exact ⟨escrow, maker, taker, ix, progId, h1, he, hm, ht, fun hl => process_ok hl hp⟩

end RefProgs.Escrow
