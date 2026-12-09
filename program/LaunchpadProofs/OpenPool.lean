import LaunchpadProofs.Liquidity

set_option launchpad.aomega true

/-!
# OpenPool, whole (Layer 2)

`openPool_ok`, for the accounts the input walk gives (`walkOpen`: the pool, its authority, mints A and B, their
vaults, the LP mint, the System program, SPL Token, side A's token program, Config). A successful opening checked
`OpenOk`, in the state it began in: none of the accounts is a duplicate; the pool signed, is writable, this
program's, a pool's size and not yet initialized; the System program and SPL Token are those; side A's token
program is SPL Token or Token-2022; Config is this program's; mint B is wSOL and mint A is not; the authority did
not sign; mint A belongs to side A's program, is initialized and has no freeze authority; mint B belongs to SPL
Token and is initialized; both passed `checkMint`'s extension policy (`AmmProofs.MintHarmless`: an 82-byte mint, or
an extended one of account type `Mint` whose extension entries the walk accepted); each vault is a token account of its side's program, for its mint, belonging to the
authority, empty, with no delegate and no close authority (`VaultOk`); the LP mint is an SPL Token mint whose mint
authority is the authority, with no supply and no freeze authority (`LpMintOk`).

The authority is the address `["auth", pool, bump]` derives, unless it signed (Agave's signer rule), from the
zero-byte `Allocate` the program signs for it (`Kit.systemAllocateSigned_ok`). The state after is exactly
`openedPool` of the state that allocation left, which differs from the state before only in the 200 bytes below
the stack: the record holds the magic, the bump, the two decimals, Config's LP fee, the six addresses, the AMM
phase, the kind (opened), Config's LP and protocol fees, no creator fee, and the 1,000 locked shares. No lamports
and no tokens move.

Assumed: the System program's zero-byte `Allocate` changes nothing but its account's record
(`Kit.AllocateZeroSpec`); the input laid out as the runtime does (`OpenLayout`, which `entrypoint_openPool`
derives from `Spec.InputLaidOut`). Not stated: the logs and clock of the state the allocation left (Kit's
theorem gives its memory, stack pointer and call handler).
-/

namespace LaunchpadProofs

open LeanSVM LeanSVM.CPI Kit Launchpad LeanAmm

set_option linter.unusedSimpArgs false

@[simp] theorem pubkeyCopy_bind {β : Type} {s : SvmState} (d q : Ptr) (f : Unit → SolanaM β) :
    (pubkeyCopy d q >>= f) s = f () (keyCopy s d q) := rfl

/-- What `checkVault` tests of a vault: a token account of the token program given, at least 165 bytes, of the
mint, belonging to the authority, empty (its public amount; Token-2022 keeps confidential balances in extensions
not read here), with no delegate (its option tag 0), initialized (state 1), and no close
authority (its option tag 0). -/
structure VaultOk (s : SvmState) (vault mint tp auth : Ptr) : Prop where
  owner : key s (vault + 40) = key s (tp + 8)
  len : 165 ≤ s.readU64 (vault + 80)
  mint : key s (vault + 88) = key s (mint + 8)
  auth : key s (vault + 88 + 32) = key s (auth + 8)
  empty : s.readU64 (vault + 88 + 64) = 0
  noDelegate : s.readU32 (vault + 88 + 72) = 0
  initialized : s.readU8 (vault + 88 + 108) = 1
  noCloser : s.readU32 (vault + 88 + 129) = 0

theorem checkVault_ok {vault mint tp auth : Ptr} {s s' : SvmState} {u : Unit}
    (h : checkVault vault mint tp auth s = .ok u s') : s' = s ∧ VaultOk s vault mint tp auth := by
  unfold checkVault AccountView.ownerPtr AccountView.keyPtr AccountView.dataLen AccountView.dataPtr loadU64 loadU32
    loadU8 at h
  run_simp at h
  simp only [load32_bind] at h
  run_simp at h
  ok_split h
  rename_i h0 h1 h2 h3 h4 h5 h6
  simp only [load32_bind] at h
  obtain ⟨h7, rfl⟩ := require_ok h
  simp only [beq_iff_eq] at h7
  exact ⟨rfl, h0, h1, h2, h3, h4, h5, h6, h7⟩

/-- What `checkLpMint` tests of the LP mint: an SPL Token mint of 82 bytes whose mint authority is set (tag 1) and
is the pool's authority, with no supply, initialized, and no freeze authority (tag 0). -/
structure LpMintOk (s : SvmState) (lp tp auth : Ptr) : Prop where
  owner : key s (lp + 40) = key s (tp + 8)
  len : s.readU64 (lp + 80) = 82
  hasAuth : s.readU32 (lp + 88) = 1
  auth : key s (lp + 88 + 4) = key s (auth + 8)
  supply : s.readU64 (lp + 88 + 36) = 0
  initialized : s.readU8 (lp + 88 + 45) = 1
  noFreeze : s.readU32 (lp + 88 + 46) = 0

theorem checkLpMint_ok {lp tp auth : Ptr} {s s' : SvmState} {u : Unit}
    (h : checkLpMint lp tp auth s = .ok u s') : s' = s ∧ LpMintOk s lp tp auth := by
  unfold checkLpMint AccountView.ownerPtr AccountView.keyPtr AccountView.dataLen AccountView.dataPtr loadU64 loadU32
    loadU8 at h
  run_simp at h
  simp only [load32_bind] at h
  run_simp at h
  ok_split h
  rename_i h0 h1 h2 h3 h4 h5
  simp only [load32_bind] at h
  obtain ⟨h6, rfl⟩ := require_ok h
  simp only [beq_iff_eq] at h6
  exact ⟨rfl, h0, h1, h2, h3, h4, h5, h6⟩

/-! ## Reading through the allocation -/

/-- `t`'s memory agrees with `s`'s at and above `s`'s stack pointer. -/
def AgreeAbove (s t : SvmState) : Prop := ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x

theorem AgreeAbove.key' {s t : SvmState} (A : AgreeAbove s t) {p : UInt64} (h1 : s.stackSp.toNat ≤ p.toNat)
    (h2 : p.toNat + 32 < 2 ^ 64) : key t p = key s p := key_of h2 fun x a _ => A x (by omega)

theorem AgreeAbove.rd {s t : SvmState} (A : AgreeAbove s t) {p : UInt64} (h1 : s.stackSp.toNat ≤ p.toNat)
    (h2 : p.toNat + 8 < 2 ^ 64) : t.readU64 p = s.readU64 p := rd_of h2 fun x a _ => A x (by omega)

theorem AgreeAbove.rd32 {s t : SvmState} (A : AgreeAbove s t) {p : UInt64} (h1 : s.stackSp.toNat ≤ p.toNat)
    (h2 : p.toNat + 8 < 2 ^ 64) : t.readU32 p = s.readU32 p := by
  unfold SvmState.readU32
  rw [A p h1, A (p + 1) (by lin), A (p + 2) (by lin), A (p + 3) (by lin)]

theorem AgreeAbove.rd8 {s t : SvmState} (A : AgreeAbove s t) {p : UInt64} (h1 : s.stackSp.toNat ≤ p.toNat) :
    t.readU8 p = s.readU8 p := A p h1

theorem VaultOk.back {s t : SvmState} (A : AgreeAbove s t) {v m tp a : Ptr} (hv : AboveStack s.stackSp v)
    (hm : AboveStack s.stackSp m) (htp : AboveStack s.stackSp tp) (ha : AboveStack s.stackSp a)
    (V : VaultOk t v m tp a) : VaultOk s v m tp a := by
  obtain ⟨v1, v2⟩ := hv; obtain ⟨m1, m2⟩ := hm; obtain ⟨tp1, tp2⟩ := htp; obtain ⟨a1, a2⟩ := ha
  obtain ⟨o, l, mi, au, e, d, i, c⟩ := V
  rw [A.key' (p := v + 40) (by lin) (by lin), A.key' (p := tp + 8) (by lin) (by lin)] at o
  rw [A.rd (p := v + 80) (by lin) (by lin)] at l
  rw [A.key' (p := v + 88) (by lin) (by lin), A.key' (p := m + 8) (by lin) (by lin)] at mi
  rw [A.key' (p := v + 88 + 32) (by lin) (by lin), A.key' (p := a + 8) (by lin) (by lin)] at au
  rw [A.rd (p := v + 88 + 64) (by lin) (by lin)] at e
  rw [A.rd32 (p := v + 88 + 72) (by lin) (by lin)] at d
  rw [A.rd8 (p := v + 88 + 108) (by lin)] at i
  rw [A.rd32 (p := v + 88 + 129) (by lin) (by lin)] at c
  exact ⟨o, l, mi, au, e, d, i, c⟩

theorem LpMintOk.back {s t : SvmState} (A : AgreeAbove s t) {lp tp a : Ptr} (hl : AboveStack s.stackSp lp)
    (htp : AboveStack s.stackSp tp) (ha : AboveStack s.stackSp a)
    (V : LpMintOk t lp tp a) : LpMintOk s lp tp a := by
  obtain ⟨l1, l2⟩ := hl; obtain ⟨tp1, tp2⟩ := htp; obtain ⟨a1, a2⟩ := ha
  obtain ⟨o, l, h, au, su, i, f⟩ := V
  rw [A.key' (p := lp + 40) (by lin) (by lin), A.key' (p := tp + 8) (by lin) (by lin)] at o
  rw [A.rd (p := lp + 80) (by lin) (by lin)] at l
  rw [A.rd32 (p := lp + 88) (by lin) (by lin)] at h
  rw [A.key' (p := lp + 88 + 4) (by lin) (by lin), A.key' (p := a + 8) (by lin) (by lin)] at au
  rw [A.rd (p := lp + 88 + 36) (by lin) (by lin)] at su
  rw [A.rd8 (p := lp + 88 + 45) (by lin)] at i
  rw [A.rd32 (p := lp + 88 + 46) (by lin) (by lin)] at f
  exact ⟨o, l, h, au, su, i, f⟩

/-! ## OpenPool -/

/-- The accounts OpenPool is given, in order; `progA` is side A's token program. -/
structure OpenAccounts where
  pool : Ptr
  auth : Ptr
  mintA : Ptr
  mintB : Ptr
  vaultA : Ptr
  vaultB : Ptr
  lpMint : Ptr
  sysProg : Ptr
  tokenProg : Ptr
  progA : Ptr
  cfg : Ptr

/-- The accounts the input walk gives, from the first (the pool): the first nine in order; side A's token
program the 10th if it is not a duplicate, else SPL Token (the 9th, the only account its marker may name); Config
the 11th. -/
def walkOpen (s : SvmState) (pool : Ptr) : OpenAccounts :=
  let w := Spec.skipV s pool
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, if s.readU8 (w 9) = 0xFF then w 9 else w 8, w 10⟩

/-- The duplicate marker OpenPool accepts for side A's token program (the 10th account): none, or the 9th's
(SPL Token, index 8). Every other account is no duplicate (`OpenOk.nonDup`). -/
def OpenMarker (s : SvmState) (pool : Ptr) : Prop :=
  s.readU8 (Spec.skipV s pool 9) = 0xFF ∨ s.readU8 (Spec.skipV s pool 9) = 8

/-- What OpenPool checks of its accounts, all in the state it began in. -/
structure OpenOk (s : SvmState) (progId : Ptr) (w : OpenAccounts) : Prop where
  nonDup : ∀ a ∈ [w.pool, w.auth, w.mintA, w.mintB, w.vaultA, w.vaultB, w.lpMint, w.sysProg, w.tokenProg, w.cfg],
    s.readU8 a = 0xFF
  signed : s.readU8 (w.pool + 1) ≠ 0
  writable : s.readU8 (w.pool + 2) ≠ 0
  owner : key s (w.pool + 40) = key s progId
  len : s.readU64 (w.pool + 80) = Launchpad.poolSize
  fresh : s.readU64 (w.pool + 88) = 0
  sysProg : key s (w.sysProg + 8) = (0, 0, 0, 0)
  tokenProg : key s (w.tokenProg + 8) = tokenProgramKey
  progA : key s (w.progA + 8) = tokenProgramKey ∨ key s (w.progA + 8) = token2022Key
  config : ConfigOk s w.cfg progId
  mintBWsol : key s (w.mintB + 8) = wsolKey
  mintANotWsol : key s (w.mintA + 8) ≠ wsolKey
  authNotSigner : s.readU8 (w.auth + 1) = 0
  mintAOwner : key s (w.mintA + 40) = key s (w.progA + 8)
  mintAInit : s.readU8 (w.mintA + 88 + 45) = 1
  mintANoFreeze : s.readU32 (w.mintA + 88 + 46) = 0
  mintBOwner : key s (w.mintB + 40) = key s (w.tokenProg + 8)
  mintBInit : s.readU8 (w.mintB + 88 + 45) = 1
  vaultA : VaultOk s w.vaultA w.mintA w.progA w.auth
  vaultB : VaultOk s w.vaultB w.mintB w.tokenProg w.auth
  lpMint : LpMintOk s w.lpMint w.tokenProg w.auth
  /-- Mint A passed `checkMint`'s extension policy (`AmmProofs.MintHarmless`): a plain 82-byte mint, or an
  extended one whose account type is `Mint` and whose extension entries the walk accepted. -/
  mintAHarmless : AmmProofs.MintHarmless s.mem (w.mintA + 88) (s.readU64 (w.mintA + 80))
  /-- The same of mint B. -/
  mintBHarmless : AmmProofs.MintHarmless s.mem (w.mintB + 88) (s.readU64 (w.mintB + 80))

/-- Where the runtime puts OpenPool's eleven accounts: above a stack with the 200 bytes the authority's
allocation uses, each with 16 MiB to spare before the end of memory, the second at least 8 bytes after the first. -/
def OpenLayout (s : SvmState) (pool : Ptr) : Prop :=
  200 ≤ s.stackSp.toNat ∧ (∀ k ≤ 10, AboveStack s.stackSp (Spec.skipV s pool k)) ∧
    pool.toNat + 8 ≤ (Spec.skipV s pool 1).toNat ∧
    (∀ k ≤ 10, s.readU8 (Spec.skipV s pool k) = 0xFF → (s.readU64 (Spec.skipV s pool k + 80)).toNat ≤ 10485760)

/-- The pool's record after an opening, from the state `t` the authority's allocation left, written in the order
the program writes it: all of the record zero first (`zeroFill`, so every byte the list below leaves out is 0:
the reserves, shares, fee ledgers and volume among them), then the magic, bump, the two decimals, the LP fee from Config, the six addresses, the layout
version, the AMM phase, the kind (opened, not graduated), the LP and protocol fees from Config, no creator fee,
the locked shares, and Config's address (the only Config Sweep, Graduate and Claim will take with the pool). -/
def openedPool (t : SvmState) (w : OpenAccounts) (bump decA decB : UInt8) : SvmState :=
  let d := w.pool + 88
  let t0 := zeroFill t d Launchpad.poolSize
  let t1 := (((t0.writeU64 d poolMagic).writeU8 (d + 8) bump).writeU8 (d + 9) decA).writeU8 (d + 10) decB
  let lp := t1.readU16 (w.cfg + 88 + 282)
  let t2 := t1.writeU16 (d + 12) lp
  let t3 := keyCopy (keyCopy (keyCopy (keyCopy (keyCopy (keyCopy t2 (d + 16) (w.mintA + 8)) (d + 48) (w.mintB + 8))
    (d + 80) (w.vaultA + 8)) (d + 112) (w.vaultB + 8)) (d + 144) (w.lpMint + 8)) (d + 176) (w.auth + 8)
  let t4 := (((t3.writeU8 (d + 256) 1).writeU8 (d + 257) 2).writeU8 (d + 258) 1).writeU16 (d + 268) lp
  let t5 := t4.writeU16 (d + 270) (t4.readU16 (w.cfg + 88 + 284))
  keyCopy ((t5.writeU16 (d + 272) 0).writeU64 (d + 328) locked) (d + 400) (w.cfg + 8)

/-- What a successful OpenPool did, from the state `s` before to `s'` after (`openPool_ok`). -/
def OpenRun (s s' : SvmState) (a0 progId ixPtr ixLen : UInt64) : Prop :=
    2 ≤ ixLen ∧ (OpenOk s progId (walkOpen s a0) ∧ OpenMarker s a0) ∧
    (∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
      ¬ cs (bytesAt s.mem ((walkOpen s a0).auth + 8) 32) →
      createProgramAddress [tagBytes tagAuth, bytesAt s.mem (a0 + 8) 32, ⟨#[s.mem (ixPtr + 1)]⟩] pid =
        some (bytesAt s.mem ((walkOpen s a0).auth + 8) 32)) ∧
    ∃ t : SvmState, t.stackSp = s.stackSp - 200 ∧ t.cpiHandler = s.cpiHandler ∧
      (∀ x : UInt64, x.toNat < (s.stackSp - 200).toNat ∨ s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
      s' = openedPool t (walkOpen s a0) (s.mem (ixPtr + 1)) (s.readU8 ((walkOpen s a0).mintA + 88 + 44))
        (s.readU8 ((walkOpen s a0).mintB + 88 + 44))

/-- What a successful OpenPool did (`openPool_ok`): `OpenRun`, and nothing changed but memory and the stack pointer. -/
def OpenDone (s s' : SvmState) (a0 progId ixPtr ixLen : UInt64) : Prop :=
  OpenRun s s' a0 progId ixPtr ixLen ∧ Ends s s' []

set_option maxHeartbeats 8000000 in
/-- OpenPool, whole: for the accounts the input walk gives, a successful opening checked `OpenOk`; the authority
is the address `["auth", pool, bump]` derives, unless it signed (Agave's rule); and the state after is exactly
`openedPool` of the state the zero-byte allocation of the authority left, which differs from the state before
only in the 200 bytes below the stack. -/
theorem openPool_run {a0 progId ixPtr : Ptr} {ixLen : UInt64} {s s' : SvmState} {u : Unit}
    (L : OpenLayout s a0) (hA0 : AllocateZeroSpec s.cpiHandler)
    (h : Launchpad.openPool a0 progId ixPtr ixLen s = .ok u s') :
    OpenRun s s' a0 progId ixPtr ixLen := by
  unfold OpenRun
  obtain ⟨hsp, Ab, hk, Ln⟩ := L
  have A0 : AboveStack s.stackSp a0 := Ab 0 (by omega)
  have A1 : AboveStack s.stackSp (Spec.nextAcc s a0) := Ab 1 (by omega)
  have A2 : AboveStack s.stackSp (Spec.nextAcc s (Spec.nextAcc s a0)) := Ab 2 (by omega)
  have A3 : AboveStack s.stackSp (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))) := Ab 3 (by omega)
  have A4 : AboveStack s.stackSp (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))) := Ab 4 (by omega)
  have A5 : AboveStack s.stackSp (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))) := Ab 5 (by omega)
  have A6 : AboveStack s.stackSp (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))) := Ab 6 (by omega)
  have A7 : AboveStack s.stackSp (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))) := Ab 7 (by omega)
  have A8 : AboveStack s.stackSp (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))))) := Ab 8 (by omega)
  have A9 : AboveStack s.stackSp (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))) := Ab 9 (by omega)
  have A10 : AboveStack s.stackSp (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))))))) := Ab 10 (by omega)
  have hk' : a0.toNat + 8 ≤ (Spec.nextAcc s a0).toNat := hk
  have L2 : s.readU8 (Spec.nextAcc s (Spec.nextAcc s a0)) = 0xFF →
      (s.readU64 (Spec.nextAcc s (Spec.nextAcc s a0) + 80)).toNat ≤ 10485760 := Ln 2 (by omega)
  have L3 : s.readU8 (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))) = 0xFF →
      (s.readU64 (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)) + 80)).toNat ≤ 10485760 := Ln 3 (by omega)
  clear Ab hk Ln
  have hw : walkOpen s a0 = ⟨a0, (Spec.nextAcc s a0), (Spec.nextAcc s (Spec.nextAcc s a0)), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))))), (if s.readU8 (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))) = 0xFF then (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))) else (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))))⟩ := rfl
  rw [hw]
  unfold Launchpad.openPool nextDistinct AccountView.requireNonDup checkSystemProg checkTokenProg checkConfig
    checkWsolMint isWsol keyIs AccountView.isWritable AccountView.isSigner AccountView.ownerPtr
    AccountView.dataLen AccountView.dataPtr AccountView.keyPtr loadU64 loadU8 at h
  run_simp at h
  simp only [ite_err_ok, SvmStep.ok.injEq, ABI.nonDupMarker, UInt64.add_zero, Bool.and_eq_true] at h
  obtain ⟨hlen, n0, n1, n2, n3, n4, n5, n6, n7, n8, h⟩ := h
  obtain ⟨pA, t1, h1, k1⟩ := bind_ok h
  obtain ⟨et1, hA⟩ := tokenProgramAt_ok h1
  have mk : OpenMarker s a0 := by
    rcases hA with ⟨b1, -, -⟩ | ⟨-, b2, -⟩ | ⟨-, -, b3, -⟩
    · exact Or.inl b1
    · exact Or.inr b2
    · exact Or.inr b3
  subst t1
  run_simp at k1
  simp only [ite_err_ok, SvmStep.ok.injEq, ABI.nonDupMarker, UInt64.add_zero, Bool.and_eq_true,
    Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at k1
  generalize e1 : Spec.nextAcc s a0 = a1 at *
  generalize e2 : Spec.nextAcc s a1 = a2 at *
  generalize e3 : Spec.nextAcc s a2 = a3 at *
  generalize e4 : Spec.nextAcc s a3 = a4 at *
  generalize e5 : Spec.nextAcc s a4 = a5 at *
  generalize e6 : Spec.nextAcc s a5 = a6 at *
  generalize e7 : Spec.nextAcc s a6 = a7 at *
  generalize e8 : Spec.nextAcc s a7 = a8 at *
  generalize e9 : Spec.nextAcc s a8 = a9 at *
  generalize e10 : Spec.nextAcc s a9 = a10 at *
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, k1⟩ := k1
  clear h h1
  -- the authority's allocation
  have hsys : key s (a7 + 8) = (0, 0, 0, 0) := by
    simp only [UInt64.or_eq_zero_iff] at c6
    obtain ⟨⟨⟨z0, z1⟩, z2⟩, z3⟩ := c6
    simp only [key, UInt64.add_assoc, UInt64.reduceAdd] at z0 z1 z2 z3 ⊢
    rw [z0, z1, z2, z3]
  have Aks : AboveStack s.stackSp (a0 + 8) := by obtain ⟨p1, p2⟩ := A0; obtain ⟨q1, q2⟩ := A1; constructor <;> lin
  obtain ⟨_, t, hal, k2⟩ := bind_ok k1
  obtain ⟨Asp, Ah, Afr, Apda⟩ := Kit.systemAllocateSigned_ok hsp A7 A1 Aks hA0 hsys hal
  have AG : AgreeAbove s t := fun x hx => Afr x (Or.inr hx)
  have AP : AboveStack s.stackSp pA := by
    rcases hA with ⟨-, rfl, -⟩ | ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> assumption
  -- the checks after it, in `t`, read back in `s`
  obtain ⟨decA, t2, h2, k3⟩ := bind_ok k2
  have HA := AmmProofs.checkMint_harmless h2
  obtain ⟨et, hdA, hoA, hiA⟩ := checkMint_ok h2; subst t2
  unfold AccountView.readDataU32 at k3
  simp only [load32_bind] at k3
  obtain ⟨_, t3, h3, k4⟩ := bind_ok k3
  obtain ⟨hfz, et⟩ := require_ok h3; subst t3
  obtain ⟨decB, t4, h4, k5⟩ := bind_ok k4
  have HB := AmmProofs.checkMint_harmless h4
  obtain ⟨et, hdB, hoB, hiB⟩ := checkMint_ok h4; subst t4
  obtain ⟨_, t5, h5, k6⟩ := bind_ok k5
  obtain ⟨et, VA⟩ := checkVault_ok h5; subst t5
  obtain ⟨_, t6, h6, k7⟩ := bind_ok k6
  obtain ⟨et, VB⟩ := checkVault_ok h6; subst t6
  obtain ⟨_, t7, h7, k8⟩ := bind_ok k7
  obtain ⟨et, VL⟩ := checkLpMint_ok h7; subst t7
  -- the record
  unfold storeU64 storeU8 storeU16 loadU16 at k8
  simp only [memset_bind] at k8
  run_simp at k8
  simp only [pubkeyCopy_bind] at k8
  run_simp at k8
  simp only [SvmStep.ok.injEq] at k8
  obtain ⟨-, rfl⟩ := k8
  have hpA : (if s.readU8 a9 = 255 then a9 else a8) = pA := by
    rcases hA with ⟨e, rfl, -⟩ | ⟨e, -, rfl⟩ | ⟨e, -, -, rfl⟩
    · simp [e]
    · simp [e]
    · simp [e]
  have kT : key s (a8 + 8) = tokenProgramKey := by
    obtain ⟨⟨⟨z0, z1⟩, z2⟩, z3⟩ := c7
    simp only [key, tokenProgramKey, z0, z1, z2, z3]
  have kA : key s (pA + 8) = tokenProgramKey ∨ key s (pA + 8) = token2022Key := by
    rcases hA with ⟨-, rfl, k⟩ | ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩
    · exact k
    · exact Or.inl kT
    · exact Or.inl kT
  rw [hpA]
  obtain ⟨p1, p2⟩ := A0; obtain ⟨q1, q2⟩ := A2; obtain ⟨r1, r2⟩ := A3; obtain ⟨u1, u2⟩ := AP
  obtain ⟨v1, v2⟩ := A8
  rw [AG.key' (p := a2 + 40) (by lin) (by lin), AG.key' (p := pA + 8) (by lin) (by lin)] at hoA
  rw [AG.key' (p := a3 + 40) (by lin) (by lin), AG.key' (p := a8 + 8) (by lin) (by lin)] at hoB
  rw [AG.rd8 (p := a2 + 88 + 45) (by lin)] at hiA
  rw [AG.rd8 (p := a3 + 88 + 45) (by lin)] at hiB
  have harm : ∀ {a : UInt64}, s.stackSp.toNat ≤ a.toNat → a.toNat + 2 ^ 24 < 2 ^ 64 →
      (s.readU64 (a + 80)).toNat ≤ 10485760 →
      AmmProofs.MintHarmless t.mem (a + 88) (t.readU64 (a + 80)) →
      AmmProofs.MintHarmless s.mem (a + 88) (s.readU64 (a + 80)) := by
    intro a h1 h2 hl H
    have e80 : (a + 80).toNat = a.toNat + 80 := by lin
    have e88 : (a + 88).toNat = a.toNat + 88 := by lin
    rw [AG.rd (p := a + 80) (by omega) (by omega)] at H
    exact AmmProofs.MintHarmless_congr (fun x hx _ => (AG x (by omega)).symm) (by omega) H
  have hHA := harm q1 q2 (L2 n2) HA
  have hHB := harm r1 r2 (L3 n3) HB
  have hfz' : s.readU32 (a2 + 88 + 46) = 0 := by
    rw [← AG.rd32 (p := a2 + 88 + 46) (by lin) (by lin)]
    simpa [UInt64.add_assoc, ABI.accDataOffset] using hfz
  refine ⟨hlen, ⟨⟨?_, c1, c2, c3, c4, c5, hsys, kT, kA, ⟨c8, c9, c10⟩, ?_, ?_, ?_, hoA, hiA, hfz', hoB, hiB,
    VA.back AG A4 ⟨q1, q2⟩ ⟨u1, u2⟩ A1, VB.back AG A5 ⟨r1, r2⟩ ⟨v1, v2⟩ A1,
    VL.back AG A6 ⟨v1, v2⟩ A1, hHA, hHB⟩, mk⟩, Apda, t, Asp, Ah, Afr, ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, c0⟩
  · obtain ⟨⟨⟨z0, z1⟩, z2⟩, z3⟩ := c11
    simp only [key, wsolKey, z0, z1, z2, z3]
  · intro e
    simp only [key, wsolKey, Prod.mk.injEq] at e
    obtain ⟨z0, z1, z2, z3⟩ := e
    simp [z0, z1, z2, z3] at c12
  · exact (by simpa using c13 : s.mem (a1 + 1) = 0)
  · rw [hdA, hdB, AG.rd8 (p := a2 + 88 + 44) (by lin), AG.rd8 (p := a3 + 88 + 44) (by lin)]
    simp only [openedPool, Launchpad.offBump, Launchpad.offDecA, Launchpad.offDecB, Launchpad.offFee,
      Launchpad.offMintA, Launchpad.offMintB, Launchpad.offVaultA, Launchpad.offVaultB, Launchpad.offLpMint,
      Launchpad.offAuth, offVersion, offPhase, offKind, offAmmLp, offAmmProtocol, offAmmCreator, offLocked, cAmmLp,
      cAmmProtocol, layoutVersion, phaseAmm, kindOpen, offConfig]


/-- The same, and only memory and the stack pointer changed: the CPI handler, the clock, the epoch and the logs
are as they were (nothing is logged). -/
theorem openPool_ok {a0 progId ixPtr : Ptr} {ixLen : UInt64} {s s' : SvmState} {u : Unit}
    (L : OpenLayout s a0) (hA0 : AllocateZeroSpec s.cpiHandler)
    (h : Launchpad.openPool a0 progId ixPtr ixLen s = .ok u s') : OpenDone s s' a0 progId ixPtr ixLen :=
  ⟨openPool_run L hA0 h, Logs.ends0 (ko_openPool _ _ _ _) h⟩

/-- `OpenLayout`, from the input's being laid out as the runtime does with eleven accounts and the loader's stack. -/
theorem openLayout_of {s : SvmState} (hP : Spec.InputLaidOut s) (hsp : s.stackSp = 0x200001000)
    (hn : (nAcc s).toNat = 11) : OpenLayout s 0x400000008 :=
  ⟨by rw [hsp]; decide, fun k hk => acc_aboveStack hP hsp (k := k) (by omega),
    (acc_next hP (k := 0) (by omega)).1, fun k hk hd => (hP.2 k (by unfold nAcc at hn; omega)).2 (by unfold nAcc at hn; omega) hd⟩

/-- The entrypoint: every successful run whose instruction is OpenPool (byte 8) was given eleven accounts and is
`openPool_ok` of the input walk's accounts, under `Kit.AllocateZeroSpec` (the System program's zero-byte
`Allocate` changes nothing but its account's record), the input laid out as the runtime does and the loader's
stack. -/
theorem entrypoint_openPool {s s' : SvmState} {u : Unit}
    (h : Launchpad.entrypoint 0x400000000 s = .ok u s') (hop : opOf s = 8)
    (hP : Spec.InputLaidOut s) (hsp : s.stackSp = 0x200001000) (hA0 : AllocateZeroSpec s.cpiHandler) :
    nAcc s = 11 ∧ 1 ≤ s.readU64 (ixAt s) ∧
    OpenDone s s' (acc s 0) (progIdOf s) (ixAt s + 8) (s.readU64 (ixAt s)) := by
  have hP' := hP
  entry_intro h hop s hlen hn
  have hn' : (nAcc s).toNat = 11 := by unfold nAcc; rw [hn]; rfl
  exact ⟨hn, hlen, openPool_ok (openLayout_of hP' hsp hn') hA0 h⟩

end LaunchpadProofs
