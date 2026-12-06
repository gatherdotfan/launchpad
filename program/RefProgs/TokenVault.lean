import Kit

/-!
# A token vault, proven

An SPL token account owned by a program derived address holds tokens for one owner. Anyone may deposit; only
the owner can withdraw, and the program signs for the vault only with its own seeds.

Accounts: 0 the state (owned by this program, 40 bytes of data: the owner's key, then the bump of the vault
          authority); 1 the user (signer); 2 the user's token account; 3 the mint; 4 the vault's token account;
          5 the token program; 6 the vault authority, the address `["vaul", state key, bump]` derive with
          this program's id (the vault token account's owner).

Instruction data: `0` + bump: Init: store account 1's key as owner and the bump. The state and the user sign,
and the state's data must still be all zero.
`1` + u64 amount + u8 decimals: Deposit from the user's token account into the vault (the user signs).
`2` + u64 amount + u8 decimals: Withdraw from the vault to the user's token account; the user must be the
stored owner and sign; the program signs for the vault authority with its seeds.
-/

namespace RefProgs.TokenVault

open LeanSVM Kit

/-- The first seed, "vaul". -/
abbrev TAG : UInt32 := 0x6c756176

@[inline] def checkState (state : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireOwner state progId Err.illegalOwner
  let len ← AccountView.dataLen state
  SolanaM.require (len == 40) Err.invalidAccountData

@[inline] def init (state user : AccountView) (progId : Ptr) (bump : UInt8) : SolanaM Unit := do
  requireSigner state
  requireSigner user
  requireWritable state
  checkState state progId
  let w0 ← AccountView.readDataU64 state 0
  let w1 ← AccountView.readDataU64 state 8
  let w2 ← AccountView.readDataU64 state 16
  let w3 ← AccountView.readDataU64 state 24
  let w4 ← AccountView.readDataU64 state 32
  SolanaM.require ((w0 ||| w1 ||| w2 ||| w3 ||| w4) == 0) Err.accountAlreadyInitialized
  copyKey (AccountView.dataPtr state) (AccountView.keyPtr user)
  AccountView.writeDataU8 state 32 bump

@[inline] def deposit (state user userTok mint vaultTok tokProg : AccountView) (progId : Ptr) (amount : UInt64)
    (decimals : UInt8) : SolanaM Unit := do
  requireSigner user
  checkState state progId
  transferTokens tokProg userTok mint vaultTok user amount decimals

@[inline] def withdraw (state user userTok mint vaultTok tokProg vaultAuth : AccountView) (progId : Ptr)
    (amount : UInt64) (decimals : UInt8) : SolanaM Unit := do
  requireSigner user
  checkState state progId
  requireKey user (AccountView.dataPtr state) Err.illegalOwner
  let bump ← AccountView.readDataU8 state 32
  transferTokensSigned tokProg vaultTok mint userTok vaultAuth amount decimals TAG (AccountView.keyPtr state) bump

@[inline] def process (state user userTok mint vaultTok tokProg vaultAuth : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    let bump ← loadU8 ix.ptr 1
    init state user progId bump
  else
    SolanaM.require (ix.len >= 10) Err.invalidInstructionData
    let amount ← loadU64 ix.ptr 1
    let decimals ← loadU8 ix.ptr 9
    if op == 1 then
      deposit state user userTok mint vaultTok tokProg progId amount decimals
    else if op == 2 then
      withdraw state user userTok mint vaultTok tokProg vaultAuth progId amount decimals
    else
      SolanaM.fail Err.invalidInstructionData

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (state, user, userTok, mint, vaultTok, tokProg, vaultAuth, ix, progId) ← Input.parseStrict7 input
  process state user userTok mint vaultTok tokProg vaultAuth ix progId

/-! ## Proofs

What each instruction does when it succeeds, on the state just after parsing, under the token program's
spec (`TransferCheckedSpec` for the SPL Token id) and, for who may sign, Agave's signer rule (`AgaveSigners`).
`Layout` is where the loader puts things: the accounts above the stack (with the 448 bytes the signed call
uses below it), the two token balances apart, and the token accounts' data within Solana's limit. -/

def Layout (s : SvmState) (state user userTok mint vaultTok tokProg vaultAuth : AccountView) : Prop :=
  448 ≤ s.stackSp.toNat ∧ AboveStack s.stackSp state ∧ AboveStack s.stackSp (state + 8) ∧
  AboveStack s.stackSp user ∧ AboveStack s.stackSp userTok ∧ AboveStack s.stackSp mint ∧
  AboveStack s.stackSp vaultTok ∧ AboveStack s.stackSp tokProg ∧ AboveStack s.stackSp vaultAuth ∧
  Apart (userTok + 152) (vaultTok + 152) ∧
  s.readU64 (userTok + 80) ≤ 10485760 ∧ s.readU64 (vaultTok + 80) ≤ 10485760

/-- Init succeeded: the state and the user signed, the state is this program's and was all zero, and now holds
the user's key and the bump; no byte outside those 40 changed, nor anything else. -/
def InitDone (state user : AccountView) (progId : Ptr) (bump : UInt8) (s s' : SvmState) : Prop :=
  s.readU8 (state + 1) ≠ 0 ∧ s.readU8 (user + 1) ≠ 0 ∧ key s (state + 40) = key s progId ∧
  key s (state + 88) = (0, 0, 0, 0) ∧ s.readU64 (state + 120) = 0 ∧
  key s' (state + 88) = key s (user + 8) ∧ s'.mem (state + 120) = bump ∧
  (∀ x : UInt64, x < state + 88 ∨ state + 128 ≤ x → s'.mem x = s.mem x) ∧ { s' with mem := s.mem } = s

/-- A deposit succeeded: the user signed, the state is this program's, and `amt` tokens moved from the user's
token account to the vault's as `TokenMoved` says. -/
def DepositDone (state user userTok mint vaultTok : AccountView) (progId : Ptr) (amt : UInt64) (dec : UInt8)
    (s s' : SvmState) : Prop :=
  s.readU8 (user + 1) ≠ 0 ∧ key s (state + 40) = key s progId ∧
  TokenMoved s s' (s.stackSp - 376) s.stackSp userTok mint vaultTok user amt dec

/-- A withdrawal succeeded: the user signed and is the owner the state stores, the state is this program's,
`amt` tokens moved from the vault's token account to the user's as `TokenMoved` says, and, unless the vault
authority itself signed the transaction (no key controls a derived address), the authority is the address
`["vaul", state key, stored bump]` derive with the program's id. -/
def WithdrawDone (state user userTok mint vaultTok vaultAuth : AccountView) (progId : Ptr) (amt : UInt64)
    (dec : UInt8) (s s' : SvmState) : Prop :=
  s.readU8 (user + 1) ≠ 0 ∧ key s (user + 8) = key s (state + 88) ∧ key s (state + 40) = key s progId ∧
  TokenMoved s s' (s.stackSp - 448) s.stackSp vaultTok mint userTok vaultAuth amt dec ∧
  ∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
    ¬ cs (bytesAt s.mem (vaultAuth + 8) 32) →
    createProgramAddress [tagBytes TAG, bytesAt s.mem (state + 8) 32, ⟨#[s.mem (state + 120)]⟩] pid =
      some (bytesAt s.mem (vaultAuth + 8) 32)

theorem checkState_ok {state : AccountView} {progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : checkState state progId s = .ok u s') : key s (state + 40) = key s progId ∧ s' = s := by
  unfold checkState at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h; obtain ⟨hown, hs⟩ := requireOwner_ok h1; rw [hs] at h2
  have h3 := load64_ok h2
  exact ⟨hown, (require_ok h3).2⟩

theorem init_ok {state user : AccountView} {progId : Ptr} {bump : UInt8} {s s' : SvmState} {u : Unit}
    (hst : state.toNat + 2 ^ 24 < 2 ^ 64) (h : init state user progId bump s = .ok u s') :
    InitDone state user progId bump s s' := by
  unfold init at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h; obtain ⟨hss, hs⟩ := requireSigner_ok h1; rw [hs] at h2
  obtain ⟨_, s1, h1, h3⟩ := bind_ok h2; obtain ⟨hsu, hs⟩ := requireSigner_ok h1; rw [hs] at h3
  obtain ⟨_, s1, h1, h4⟩ := bind_ok h3; obtain ⟨_, hs⟩ := requireWritable_ok h1; rw [hs] at h4
  obtain ⟨_, s1, h1, h5⟩ := bind_ok h4; obtain ⟨hown, hs⟩ := checkState_ok h1; rw [hs] at h5
  have h6 := load64_ok h5
  have h6 := load64_ok h6
  have h6 := load64_ok h6
  have h6 := load64_ok h6
  have h6 := load64_ok h6
  obtain ⟨_, s1, h1, h7⟩ := bind_ok h6; obtain ⟨hz, hs⟩ := require_ok h1; rw [hs] at h7
  obtain ⟨_, s2, h1, h8⟩ := bind_ok h7
  have hd : state + 88 ≤ 0xFFFFFFFFFFFFFFDF := by addr_omega
  obtain ⟨hk, hfr, hrest⟩ := copyKey_ok hd h1
  unfold AccountView.writeDataU8 rawStoreU8 at h8
  simp only [SvmStep.ok.injEq, ABI.accDataOffset, UInt64.reduceAdd] at h8
  obtain ⟨-, rfl⟩ := h8
  simp only [ABI.accDataOffset, UInt64.reduceAdd, beq_iff_eq, UInt64.or_eq_zero_iff, UInt64.add_zero] at hz
  have hfr8 : ∀ x, Outside32 x (state + 120) → (s2.writeU8 (state + 120) bump).mem x = s2.mem x := fun x hx =>
    mem_writeU8_ne _ _ _ _ (fun he => by subst he; unfold Outside32 at hx; addr_omega)
  refine ⟨hss, hsu, hown, ?_, ?_, ?_, mem_writeU8_self _ _ _, fun x hx => ?_, ?_⟩
  · simp only [key, UInt64.add_assoc, UInt64.reduceAdd, hz]
  · exact hz.2
  · rw [key_congr hfr8 (by left; addr_omega) hd (by addr_omega)]; exact hk
  · rw [mem_writeU8_ne _ _ _ _ (fun he => by subst he; addr_omega), hfr x (by unfold Outside32; addr_omega)]
  · calc { s2.writeU8 (state + 120) bump with mem := s.mem } = { s2 with mem := s.mem } := rfl
      _ = s := hrest

theorem deposit_ok {state user userTok mint vaultTok tokProg vaultAuth : AccountView} {progId : Ptr}
    {amt : UInt64} {dec : UInt8} {s s' : SvmState} {u : Unit}
    (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey)
    (hl : Layout s state user userTok mint vaultTok tokProg vaultAuth)
    (h : deposit state user userTok mint vaultTok tokProg progId amt dec s = .ok u s') :
    DepositDone state user userTok mint vaultTok progId amt dec s s' := by
  obtain ⟨hsp, -, -, hu, hut, hm, hvt, htp, -, hap, hm1, hm2⟩ := hl
  unfold deposit at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h; obtain ⟨hsu, hs⟩ := requireSigner_ok h1; rw [hs] at h2
  obtain ⟨_, s1, h1, h3⟩ := bind_ok h2; obtain ⟨hown, hs⟩ := checkState_ok h1; rw [hs] at h3
  exact ⟨hsu, hown, (transferTokens_ok (by omega) htp hut hm hvt hu hT hap ⟨hm1, hm2⟩ (fun _ _ => trivial) h3).1⟩

theorem withdraw_ok {state user userTok mint vaultTok tokProg vaultAuth : AccountView} {progId : Ptr}
    {amt : UInt64} {dec : UInt8} {s s' : SvmState} {u : Unit}
    (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey)
    (hl : Layout s state user userTok mint vaultTok tokProg vaultAuth)
    (h : withdraw state user userTok mint vaultTok tokProg vaultAuth progId amt dec s = .ok u s') :
    WithdrawDone state user userTok mint vaultTok vaultAuth progId amt dec s s' := by
  obtain ⟨hsp, -, hks, -, hut, hm, hvt, htp, hva, hap, hm1, hm2⟩ := hl
  unfold withdraw at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h; obtain ⟨hsu, hs⟩ := requireSigner_ok h1; rw [hs] at h2
  obtain ⟨_, s1, h1, h3⟩ := bind_ok h2; obtain ⟨hown, hs⟩ := checkState_ok h1; rw [hs] at h3
  obtain ⟨_, s1, h1, h4⟩ := bind_ok h3; obtain ⟨hkey, hs⟩ := requireKey_ok h1; rw [hs] at h4
  have h5 := load8_ok h4
  obtain ⟨hmv, hpda, -⟩ := transferTokensSigned_ok (by omega) htp hvt hm hut hva hks hT
    (by unfold Apart at hap ⊢; exact ⟨hap.1.symm, hap.2.2, hap.2.1⟩) ⟨hm2, hm1⟩ (fun _ _ => trivial) h5
  exact ⟨hsu, hkey, hown, hmv, hpda⟩

/-- Every successful run, after parsing: an Init, a Deposit or a Withdraw with the instruction's arguments,
each doing exactly what its `…Done` says. -/
def Outcome (state user userTok mint vaultTok vaultAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (s s' : SvmState) : Prop :=
  (s.readU8 ix.ptr = 0 ∧ InitDone state user progId (s.readU8 (ix.ptr + 1)) s s') ∨
  (s.readU8 ix.ptr = 1 ∧ 10 ≤ ix.len ∧
    DepositDone state user userTok mint vaultTok progId (s.readU64 (ix.ptr + 1)) (s.readU8 (ix.ptr + 9)) s s') ∨
  (s.readU8 ix.ptr = 2 ∧ 10 ≤ ix.len ∧
    WithdrawDone state user userTok mint vaultTok vaultAuth progId (s.readU64 (ix.ptr + 1))
      (s.readU8 (ix.ptr + 9)) s s')

theorem process_ok {state user userTok mint vaultTok tokProg vaultAuth : AccountView} {ix : LeanSVM.ByteSlice}
    {progId : Ptr} {s s' : SvmState} {u : Unit}
    (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey)
    (hl : Layout s state user userTok mint vaultTok tokProg vaultAuth)
    (h : process state user userTok mint vaultTok tokProg vaultAuth ix progId s = .ok u s') :
    Outcome state user userTok mint vaultTok vaultAuth ix progId s s' := by
  unfold process at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h; obtain ⟨_, hs⟩ := require_ok h1; rw [hs] at h2
  have h3 := load8_ok h2
  rw [UInt64.add_zero] at h3
  split at h3
  · have h4 := load8_ok h3
    exact Or.inl ⟨by simpa using (by assumption : (s.readU8 ix.ptr == 0) = true), init_ok hl.2.1.2 h4⟩
  · obtain ⟨_, s1, h1, h4⟩ := bind_ok h3; obtain ⟨h10, hs⟩ := require_ok h1; rw [hs] at h4
    have h5 := load64_ok h4
    have h5 := load8_ok h5
    split at h5
    · exact Or.inr (Or.inl ⟨by simpa using (by assumption : (s.readU8 ix.ptr == 1) = true), by simpa using h10,
        deposit_ok hT hl h5⟩)
    · split at h5
      · exact Or.inr (Or.inr ⟨by simpa using (by assumption : (s.readU8 ix.ptr == 2) = true),
          by simpa using h10, withdraw_ok hT hl h5⟩)
      · cases h5

/-- The whole program: a successful run parsed seven non-duplicate accounts and an instruction without
changing anything, and then, under the token program's spec and given where the loader put the accounts,
did exactly what `Outcome` says. -/
theorem entrypoint_ok {input : Ptr} {s s' : SvmState} {u : Unit}
    (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey) (h : entrypoint input s = .ok u s') :
    ∃ state user userTok mint vaultTok tokProg vaultAuth ix progId,
      Input.parseStrict7 input Err.invalidAccountData s =
        .ok (state, user, userTok, mint, vaultTok, tokProg, vaultAuth, ix, progId) s ∧
      (Layout s state user userTok mint vaultTok tokProg vaultAuth →
        Outcome state user userTok mint vaultTok vaultAuth ix progId s s') := by
  unfold entrypoint at h
  obtain ⟨⟨state, user, userTok, mint, vaultTok, tokProg, vaultAuth, ix, progId⟩, s1, h1, hp⟩ := bind_ok h
  obtain ⟨hs, -⟩ := Input.parseStrict7_sound input _ s s1 state user userTok mint vaultTok tokProg vaultAuth ix
    progId h1
  rw [hs] at h1 hp
  exact ⟨state, user, userTok, mint, vaultTok, tokProg, vaultAuth, ix, progId, h1, fun hl => process_ok hT hl hp⟩

end RefProgs.TokenVault
