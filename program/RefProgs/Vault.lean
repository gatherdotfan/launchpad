import Kit

/-!
# A lamport vault, proven

A program-owned account holds lamports for one owner. Anyone may pay into it (a plain system transfer, no
instruction of this program); only the owner can take lamports out.

Accounts: 0 the vault (writable, owned by this program, 32 bytes of data: the owner's key);
          1 the owner (signer; writable for Withdraw, where it receives the lamports).

Instruction data: `0` Init: store account 1's key as the owner. The vault must sign (so only whoever created
it can initialise it) and its data must still be all zero (so it cannot be initialised twice).
`1` + u64 amount: Withdraw that many lamports from the vault to the owner.
-/

namespace RefProgs.Vault

open LeanSVM Kit

@[inline] def init (vault owner : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireSigner owner
  requireSigner vault
  requireWritable vault
  requireOwner vault progId Err.illegalOwner
  let len ← AccountView.dataLen vault
  SolanaM.require (len == 32) Err.invalidAccountData
  let w0 ← AccountView.readDataU64 vault 0
  let w1 ← AccountView.readDataU64 vault 8
  let w2 ← AccountView.readDataU64 vault 16
  let w3 ← AccountView.readDataU64 vault 24
  SolanaM.require ((w0 ||| w1 ||| w2 ||| w3) == 0) Err.accountAlreadyInitialized
  copyKey (AccountView.dataPtr vault) (AccountView.keyPtr owner)

@[inline] def withdraw (vault owner : AccountView) (progId : Ptr) (amt : UInt64) : SolanaM Unit := do
  requireSigner owner
  requireWritable vault
  requireWritable owner
  requireOwner vault progId Err.illegalOwner
  let len ← AccountView.dataLen vault
  SolanaM.require (len == 32) Err.invalidAccountData
  requireKey owner (AccountView.dataPtr vault) Err.illegalOwner
  moveLamports vault owner amt

@[inline] def process (vault owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    init vault owner progId
  else if op == 1 then
    SolanaM.require (ix.len >= 9) Err.invalidInstructionData
    let amt ← loadU64 ix.ptr 1
    withdraw vault owner progId amt
  else
    SolanaM.fail Err.invalidInstructionData

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (vault, owner, ix, progId) ← Input.parseStrict2 input
  process vault owner ix progId

/-! ## Proofs

What each instruction does when it succeeds, on the program's state just after parsing. `Layout` is the one
assumption, a fact about where the loader put the two accounts (see `Kit.Lamports`): their balances do not
overlap, and the vault's 32 data bytes do not wrap past the end of memory. -/

def Layout (vault owner : AccountView) : Prop :=
  Apart (vault + 72) (owner + 72) ∧ vault + 88 ≤ 0xFFFFFFFFFFFFFFDF

/-- Init succeeded: the owner and the vault signed, the vault is this program's and was all zero, and now
holds the owner's key; nothing else changed. -/
def InitDone (vault owner : AccountView) (progId : Ptr) (s s' : SvmState) : Prop :=
  s.readU8 (owner + 1) ≠ 0 ∧ s.readU8 (vault + 1) ≠ 0 ∧ key s (vault + 40) = key s progId ∧
  key s (vault + 88) = (0, 0, 0, 0) ∧ key s' (vault + 88) = key s (owner + 8) ∧
  (∀ x, Outside32 x (vault + 88) → s'.mem x = s.mem x) ∧ { s' with mem := s.mem } = s

/-- Withdraw succeeded: the account that signed is the owner the vault stores, the vault is this program's,
exactly `amt` moved from the vault to the owner, the two balances' total is unchanged, and nothing else
changed. -/
def WithdrawDone (vault owner : AccountView) (progId : Ptr) (amt : UInt64) (s s' : SvmState) : Prop :=
  s.readU8 (owner + 1) ≠ 0 ∧ key s (owner + 8) = key s (vault + 88) ∧ key s (vault + 40) = key s progId ∧
  (bal s' vault).toNat = (bal s vault).toNat - amt.toNat ∧
  (bal s' owner).toNat = (bal s owner).toNat + amt.toNat ∧
  (bal s' vault).toNat + (bal s' owner).toNat = (bal s vault).toNat + (bal s owner).toNat ∧
  (∀ x, Outside x (vault + 72) → Outside x (owner + 72) → s'.mem x = s.mem x) ∧ { s' with mem := s.mem } = s

theorem init_ok {vault owner : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (hd : vault + 88 ≤ 0xFFFFFFFFFFFFFFDF) (h : init vault owner progId s = .ok u s') :
    InitDone vault owner progId s s' := by
  unfold init at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hso, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hsv, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hown, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := require_ok h1; rw [hs] at h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hz, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨hk, hfr, hst⟩ := copyKey_ok hd h
  refine ⟨hso, hsv, hown, ?_, hk, hfr, hst⟩
  have e0 : vault + (88 + 0) = vault + 88 := by simp
  have e1 : vault + (88 + 8) = vault + 88 + 8 := by rw [UInt64.add_assoc]
  have e2 : vault + (88 + 16) = vault + 88 + 16 := by rw [UInt64.add_assoc]
  have e3 : vault + (88 + 24) = vault + 88 + 24 := by rw [UInt64.add_assoc]
  simp only [ABI.accDataOffset, e0, e1, e2, e3, beq_iff_eq] at hz
  unfold key
  generalize s.readU64 (vault + 88) = a at hz ⊢
  generalize s.readU64 (vault + 88 + 8) = b at hz ⊢
  generalize s.readU64 (vault + 88 + 16) = c at hz ⊢
  generalize s.readU64 (vault + 88 + 24) = d at hz ⊢
  have : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by simp [UInt64.or_eq_zero_iff] at hz; exact ⟨hz.1.1.1, hz.1.1.2, hz.1.2, hz.2⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := this; rfl

theorem withdraw_ok {vault owner : AccountView} {progId : Ptr} {amt : UInt64} {s s' : SvmState} {u : Unit}
    (hap : Apart (vault + 72) (owner + 72)) (h : withdraw vault owner progId amt s = .ok u s') :
    WithdrawDone vault owner progId amt s s' := by
  unfold withdraw at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hso, hs⟩ := requireSigner_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hown, hs⟩ := requireOwner_ok h1; rw [hs] at h
  have h := load64_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := require_ok h1; rw [hs] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hkey, hs⟩ := requireKey_ok h1; rw [hs] at h
  obtain ⟨h1, _, h2, h3, h4, h5⟩ := moveLamports_ok hap h
  exact ⟨hso, hkey, hown, h1, h2, h3, h4, h5⟩

/-- Every successful run of the program, after parsing: it was Init and did exactly that, or it was Withdraw
of the amount in the instruction and did exactly that. -/
def Outcome (vault owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s s' : SvmState) : Prop :=
  (s.readU8 ix.ptr = 0 ∧ InitDone vault owner progId s s') ∨
  (s.readU8 ix.ptr = 1 ∧ 9 ≤ ix.len ∧ WithdrawDone vault owner progId (s.readU64 (ix.ptr + 1)) s s')

theorem process_ok {vault owner : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s s' : SvmState}
    {u : Unit} (hl : Layout vault owner) (h : process vault owner ix progId s = .ok u s') :
    Outcome vault owner ix progId s s' := by
  unfold process at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨_, hs⟩ := require_ok h1; rw [hs] at h
  have h := load8_ok h
  have p0 : ix.ptr + 0 = ix.ptr := UInt64.add_zero _
  rw [p0] at h
  split at h
  · exact Or.inl ⟨by simpa using (by assumption : (s.readU8 ix.ptr == 0) = true), init_ok hl.2 h⟩
  · split at h
    · obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨h9, hs⟩ := require_ok h1; rw [hs] at h
      have h := load64_ok h
      exact Or.inr ⟨by simpa using (by assumption : (s.readU8 ix.ptr == 1) = true), by simpa using h9,
        withdraw_ok hl.1 h⟩
    · cases h

/-- A failed run, after parsing, leaves the state as it was: the program does all its writes or none. -/
theorem process_atomic (vault owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) :
    Atomic (process vault owner ix progId) := by
  unfold process init withdraw
  refine Atomic.bind (readOnly_require _ _) (atomic_require _ _) fun _ => ?_
  refine Atomic.bind (readOnly_rawLoadU8 _) (atomic_rawLoadU8 _) fun _ => ?_
  refine Atomic.ite ?_ (Atomic.ite ?_ (atomic_fail _))
  · refine Atomic.bind (requireSigner_readOnly _ _) (requireSigner_atomic _ _) fun _ => ?_
    refine Atomic.bind (requireSigner_readOnly _ _) (requireSigner_atomic _ _) fun _ => ?_
    refine Atomic.bind (requireWritable_readOnly _ _) (requireWritable_atomic _ _) fun _ => ?_
    refine Atomic.bind (requireOwner_readOnly _ _ _) (requireOwner_atomic _ _ _) fun _ => ?_
    refine Atomic.bind (readOnly_rawLoadU64 _) (atomic_rawLoadU64 _) fun _ => ?_
    refine Atomic.bind (readOnly_require _ _) (atomic_require _ _) fun _ => ?_
    refine Atomic.bind (readOnly_rawLoadU64 _) (atomic_rawLoadU64 _) fun _ => ?_
    refine Atomic.bind (readOnly_rawLoadU64 _) (atomic_rawLoadU64 _) fun _ => ?_
    refine Atomic.bind (readOnly_rawLoadU64 _) (atomic_rawLoadU64 _) fun _ => ?_
    refine Atomic.bind (readOnly_rawLoadU64 _) (atomic_rawLoadU64 _) fun _ => ?_
    refine Atomic.bind (readOnly_require _ _) (atomic_require _ _) fun _ => ?_
    exact copyKey_atomic _ _
  · refine Atomic.bind (readOnly_require _ _) (atomic_require _ _) fun _ => ?_
    refine Atomic.bind (readOnly_rawLoadU64 _) (atomic_rawLoadU64 _) fun _ => ?_
    refine Atomic.bind (requireSigner_readOnly _ _) (requireSigner_atomic _ _) fun _ => ?_
    refine Atomic.bind (requireWritable_readOnly _ _) (requireWritable_atomic _ _) fun _ => ?_
    refine Atomic.bind (requireWritable_readOnly _ _) (requireWritable_atomic _ _) fun _ => ?_
    refine Atomic.bind (requireOwner_readOnly _ _ _) (requireOwner_atomic _ _ _) fun _ => ?_
    refine Atomic.bind (readOnly_rawLoadU64 _) (atomic_rawLoadU64 _) fun _ => ?_
    refine Atomic.bind (readOnly_require _ _) (atomic_require _ _) fun _ => ?_
    refine Atomic.bind (requireKey_readOnly _ _ _) (requireKey_atomic _ _ _) fun _ => ?_
    exact moveLamports_atomic _ _ _

/-- The whole program: a successful run parsed two non-duplicate accounts and an instruction without
changing anything, and then, given where the loader put the two accounts, did exactly what `Outcome` says. -/
theorem entrypoint_ok {input : Ptr} {s s' : SvmState} {u : Unit} (h : entrypoint input s = .ok u s') :
    ∃ vault owner ix progId,
      Input.parseStrict2 input Err.invalidAccountData s = .ok (vault, owner, ix, progId) s ∧
      s.mem vault = ABI.nonDupMarker ∧ s.mem owner = ABI.nonDupMarker ∧
      (Layout vault owner → Outcome vault owner ix progId s s') := by
  unfold entrypoint at h
  obtain ⟨⟨vault, owner, ix, progId⟩, s1, h1, hp⟩ := bind_ok h
  obtain ⟨hs, _, hv, ho⟩ := Input.parseStrict2_sound input _ s s1 vault owner ix progId h1
  rw [hs] at h1 hp
  exact ⟨vault, owner, ix, progId, h1, hv, ho, fun hl => process_ok hl hp⟩

end RefProgs.Vault
