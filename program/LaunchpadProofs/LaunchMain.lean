import LaunchpadProofs.Launch
import LaunchpadProofs.MintWritable

set_option launchpad.aomega true

/-!
# Layer 2: Launch, whole

A launch, from the entrypoint: its fourteen accounts, what it checks of them, the authority it derives, the Token-2022
calls (the metadata, its freezing, the supply minted to the token vault, the minting authority revoked), the pool's
record, Config's count of launches, and the creator's buy.
-/

namespace LaunchpadProofs

open LeanSVM LeanSVM.CPI Kit Launchpad LeanAmm

set_option linter.unusedSimpArgs false

/-- A launch's fourteen accounts, in its order. -/
structure Launch where
  creator : Ptr
  mint : Ptr
  pool : Ptr
  auth : Ptr
  vaultA : Ptr
  vaultB : Ptr
  lpMint : Ptr
  cfg : Ptr
  wsolMint : Ptr
  sysProg : Ptr
  tokenProg : Ptr
  tok22 : Ptr
  /-- The token account the creator names for a creator buy's tokens: of the mint (checked by the transfer), its
  owner not checked. -/
  creatorA : Ptr
  /-- The creator's wSOL account, which pays a creator buy. -/
  creatorB : Ptr

/-- The launch accounts the walk gives, from the first (the creator). -/
def walkLaunch (s : SvmState) (creator : Ptr) : Launch :=
  let w := Spec.skipV s creator
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, w 12, w 13⟩

/-- The creator buy's eleven accounts, as the program passes them to `curveBuy`. -/
def Launch.trade (l : Launch) : Trade :=
  ⟨l.creator, l.pool, l.auth, l.mint, l.wsolMint, l.vaultA, l.vaultB, l.creatorA, l.creatorB, l.tok22, l.tokenProg⟩

/-- Where the fourteen accounts lie (in the state `s` before): above the stack, in order, each at least 10,336 bytes
after the one before (the mint, plus its data), below the end of memory, and the instruction data at `ixPtr` after
them; the vaults, the creator's token accounts and the wSOL mint at most 10 MiB long. What the loader's serialization gives for distinct accounts (`launchLayout_nd`). -/
structure LaunchLayout (s : SvmState) (ixPtr : Ptr) (l : Launch) : Prop where
  above : s.stackSp.toNat ≤ l.creator.toNat
  s1 : l.creator.toNat + 10336 ≤ l.mint.toNat
  s2 : l.mint.toNat + (s.readU64 (l.mint + 80)).toNat + 10336 ≤ l.pool.toNat
  s3 : l.pool.toNat + 10336 ≤ l.auth.toNat
  s4 : l.auth.toNat + 10336 ≤ l.vaultA.toNat
  s5 : l.vaultA.toNat + 10336 ≤ l.vaultB.toNat
  s6 : l.vaultB.toNat + 10336 ≤ l.lpMint.toNat
  s7 : l.lpMint.toNat + 10336 ≤ l.cfg.toNat
  s8 : l.cfg.toNat + 10336 ≤ l.wsolMint.toNat
  s9 : l.wsolMint.toNat + 10336 ≤ l.sysProg.toNat
  s10 : l.sysProg.toNat + 10336 ≤ l.tokenProg.toNat
  s11 : l.tokenProg.toNat + 10336 ≤ l.tok22.toNat
  s12 : l.tok22.toNat + 10336 ≤ l.creatorA.toNat
  s13 : l.creatorA.toNat + 10336 ≤ l.creatorB.toNat
  top : l.creatorB.toNat + 2 ^ 24 < 2 ^ 64
  ix : l.creatorB.toNat + 10336 ≤ ixPtr.toNat
  ixTop : ixPtr.toNat + 2 ^ 20 < 2 ^ 64
  lenVA : s.readU64 (l.vaultA + 80) ≤ 10485760
  lenVB : s.readU64 (l.vaultB + 80) ≤ 10485760
  lenCA : s.readU64 (l.creatorA + 80) ≤ 10485760
  lenCB : s.readU64 (l.creatorB + 80) ≤ 10485760
  lenW : (s.readU64 (l.wsolMint + 80)).toNat ≤ 10485760

/-- What Launch checks, all in the state it began in: the instruction data at least 21 bytes, with the name (1 to
32 bytes), symbol (1 to 10) and URI (at most 200) after them; the fourteen accounts no duplicates; the creator and
the pool signed; the pool writable, this program's, a pool's size and not yet a pool; Config writable and this
program's; the System program, SPL Token, Token-2022 and the wSOL mint what they must be; the authority not a signer;
the mint as `LaunchMintOk` says; the two vaults the authority's empty accounts of the mint and of wSOL; the LP mint
the authority's, empty. And, though Launch does not check it, the mint and token vault A writable: Token-2022's
`MintTo` requires both. -/
structure LaunchOk (s : SvmState) (progId ixPtr ixLen : Ptr) (l : Launch) : Prop where
  nonDup : ∀ a ∈ [l.creator, l.mint, l.pool, l.auth, l.vaultA, l.vaultB, l.lpMint, l.cfg, l.wsolMint, l.sysProg,
    l.tokenProg, l.tok22, l.creatorA, l.creatorB], s.readU8 a = 0xFF
  nameLen : 0 < s.mem (ixPtr + 18) ∧ s.mem (ixPtr + 18) ≤ 32
  symbolLen : 0 < s.mem (ixPtr + 19) ∧ s.mem (ixPtr + 19) ≤ 10
  uriLen : s.mem (ixPtr + 20) ≤ 200
  ixLen : 21 + (s.mem (ixPtr + 18)).toNat + (s.mem (ixPtr + 19)).toNat + (s.mem (ixPtr + 20)).toNat ≤ ixLen.toNat
  creatorSigned : s.readU8 (l.creator + 1) ≠ 0
  poolSigned : s.readU8 (l.pool + 1) ≠ 0
  poolWritable : s.readU8 (l.pool + 2) ≠ 0
  poolOwner : key s (l.pool + 40) = key s progId
  poolLen : s.readU64 (l.pool + 80) = Launchpad.poolSize
  poolFresh : s.readU64 (l.pool + 88) = 0
  cfgWritable : s.readU8 (l.cfg + 2) ≠ 0
  cfgOk : ConfigOk s l.cfg progId
  sysProg : key s (l.sysProg + 8) = (0, 0, 0, 0)
  tokenProg : key s (l.tokenProg + 8) = tokenProgramKey
  tok22 : key s (l.tok22 + 8) = token2022Key
  wsolMint : key s (l.wsolMint + 8) = wsolKey
  authNotSigner : s.readU8 (l.auth + 1) = 0
  mintOk : LaunchMintOk s l.mint l.auth
  vaultA : VaultOk s l.vaultA l.mint l.tok22 l.auth
  vaultB : VaultOk s l.vaultB l.wsolMint l.tokenProg l.auth
  lpMint : LpMintOk s l.lpMint l.tokenProg l.auth
  /-- The mint was writable. Launch does not check it: Token-2022's `MintTo` requires it (`MintToSpec`), so every
  successful launch had it (`tokenMintToSigned_writable`). -/
  mintWritable : s.readU8 (l.mint + 2) ≠ 0
  /-- Token vault A was writable, for the same reason. -/
  vaultAWritable : s.readU8 (l.vaultA + 2) ≠ 0

/-- What a launch did before the creator's buy, from the state `s` before to `t`: the pool's record (`PoolRecord`,
at the slot the launch ran in); the mint's supply, all in the token vault; the mint's minting authority revoked
(its 36 bytes zero); the rest of the mint's first 234 bytes (decimals, no freezing authority, the metadata pointer to
itself) as they were; Config's count of launches up by one (stopping at `2^64 - 1`); nothing else above the stack changed, outside the
mint's account and the 10 KiB after its data (the metadata, which Token-2022 wrote there); the clock, and the
handler, as they were. -/
structure Launched (s t : SvmState) (l : Launch) (bump : UInt8) : Prop where
  record : PoolRecord s t (l.pool + 88) (l.cfg + 88) bump l.mint l.wsolMint l.vaultA l.vaultB l.lpMint l.auth
    l.creator l.cfg s.slot
  minted : t.readU64 (l.mint + 88 + 36) = Launchpad.supply
  vaultGot : t.readU64 (l.vaultA + 88 + 64) = Launchpad.supply
  revoked : ∀ x : UInt64, (l.mint + 88).toNat ≤ x.toNat → x.toNat < (l.mint + 88).toNat + 36 → t.mem x = 0
  mintKept : ∀ x : UInt64, (l.mint + 88).toNat + 44 ≤ x.toNat → x.toNat < (l.mint + 88).toNat + 234 →
    t.mem x = s.mem x
  launches : t.readU64 (l.cfg + 88 + 352) = satAdd (s.readU64 (l.cfg + 88 + 352)) 1
  frame : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
    (x.toNat < l.mint.toNat + 80 ∨ l.mint.toNat + 88 + 560 ≤ x.toNat) →
    (x.toNat < l.pool.toNat + 88 ∨ l.pool.toNat + 88 + 512 ≤ x.toNat) →
    Outside x (l.vaultA + 152) → Outside x (l.cfg + 88 + 352) → t.mem x = s.mem x
  clock : t.unixTimestamp = s.unixTimestamp ∧ t.slot = s.slot
  handler : t.cpiHandler = s.cpiHandler
  stack : s.stackSp.toNat ≤ t.stackSp.toNat + 2400 ∧ t.stackSp.toNat ≤ s.stackSp.toNat

theorem sub_toNat' {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat + b.toNat = a.toNat := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)]; omega

/-- A curve buy's result carries over the event the launch logs after it: only the logs change. -/
theorem Bought.logs {s s1 : SvmState} {t : Trade} {g m e o n l f c b r : UInt64} {lg : List String}
    (B : Bought s s1 t g m e o n l f c b r) : Bought s { s1 with logs := lg } t g m e o n l f c b r :=
  { phase0 := B.phase0, xOk := B.xOk, yOk := B.yOk, step := B.step, split := B.split, paidOk := B.paidOk,
    resBOk := B.resBOk, userPaid := B.userPaid, vaultGot := B.vaultGot, vaultPaid := B.vaultPaid,
    userGot := B.userGot, paidChecked := B.paidChecked, gotChecked := B.gotChecked, lamportsB := B.lamportsB,
    lamportsA := B.lamportsA, resA := B.resA, resB := B.resB, creatorOwed := B.creatorOwed,
    buybackOwed := B.buybackOwed, treasuryOwed := B.treasuryOwed, fees := B.fees, volume := B.volume,
    phase := B.phase, frame := B.frame, signer := B.signer, stack := B.stack, handler := B.handler }

/-- The strings a launch's instruction gives, as token metadata stores them: the name, the symbol, the URI, each its
length (bytes 18, 19 and 20) in 4 bytes and then its bytes (one after another from byte 21). -/
def launchStrings (s : SvmState) (ixPtr : Ptr) : ByteArray :=
  le32 (s.mem (ixPtr + 18)).toNat ++ bytesAt s.mem (ixPtr + 21) (s.mem (ixPtr + 18)).toNat ++
    le32 (s.mem (ixPtr + 19)).toNat ++
    bytesAt s.mem (ixPtr + 21 + (s.mem (ixPtr + 18)).toUInt64) (s.mem (ixPtr + 19)).toNat ++
    le32 (s.mem (ixPtr + 20)).toNat ++
    bytesAt s.mem (ixPtr + 21 + (s.mem (ixPtr + 18)).toUInt64 + (s.mem (ixPtr + 19)).toUInt64)
      (s.mem (ixPtr + 20)).toNat

/-- The token metadata a launch leaves on its mint, in the state `t` (the instruction and the mint's address read in
the state `s` before): the mint's data ends with its metadata entry (after its first 234 bytes, `metaEntry`); its
update authority none (32 zero bytes), so it can never change; the mint, its own address; the name, symbol and URI
the instruction gave (`launchStrings`); no additional fields; the length Token-2022 gives it (`acctLen`), the rest
zero. -/
def LaunchMetadata (s t : SvmState) (mint ixPtr : Ptr) : Prop :=
  (t.readU64 (mint + 80)).toNat = acctLen (306 + (launchStrings s ixPtr).size) ∧
  bytesAt t.mem (mint + 88 + 234) ((t.readU64 (mint + 80)).toNat - 234) =
    metaEntry (zeros 32) (bytesAt s.mem (mint + 8) 32) (launchStrings s ixPtr) ++
    zeros (acctLen (306 + (launchStrings s ixPtr).size) - (306 + (launchStrings s ixPtr).size))

/-- `LaunchMetadata` depends only on the mint's data length and data up to 560 bytes, when that is its length. -/
theorem LaunchMetadata.congr {s t t' : SvmState} {mint ixPtr : Ptr} (hm : mint.toNat + 88 + 560 < 2 ^ 64)
    (hn : (t.readU64 (mint + 80)).toNat ≤ 560)
    (h : ∀ x : UInt64, mint.toNat + 80 ≤ x.toNat → x.toNat < mint.toNat + 88 + 560 → t'.mem x = t.mem x)
    (M : LaunchMetadata s t mint ixPtr) : LaunchMetadata s t' mint ixPtr := by
  have e80 : (mint + 80).toNat = mint.toNat + 80 := by lin
  have e234 : (mint + 88 + 234).toNat = mint.toNat + 322 := by lin
  have r : t'.readU64 (mint + 80) = t.readU64 (mint + 80) :=
    rd_of (by omega) fun x h1 h2 => h x (by omega) (by omega)
  obtain ⟨M1, M2⟩ := M
  refine ⟨by rw [r]; exact M1, ?_⟩
  rw [r, ← M2]
  exact bytesAt_frame (by omega) fun x h1 h2 => h x (by omega) (by omega)

/-- Launch's result, from the state `s` before to `s'` after (`launch_ok`): the checks, the authority's address,
the launch itself (`Launched`, to a state `t`); with no creator buy, nothing else changed in memory; with one, for
any property `P` of a mint's bytes: if SPL Token meets its transfer contract, Token-2022 meets it for mints with `P`,
and the mint as the launch left it (in `t`) has `P`, the buy is `Bought`, of at most the cap Config allows. The
transfer contracts are asked of the creator buy alone, and the mint policy of the mint the launch made. Either way
only memory and the stack pointer changed besides the logs (`Ends`), and the lines logged are the launch's event
`1 slot bought 0 0` (with the slot the launch ran in), after the buy's own event `2 1 paid out fee` if there was
one. -/
def LaunchDone (s s' : SvmState) (l : Launch) (progId ixPtr ixLen : Ptr) : Prop :=
  21 ≤ ixLen ∧ LaunchOk s progId ixPtr ixLen l ∧
  (∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
    ¬ cs (bytesAt s.mem (l.auth + 8) 32) →
    createProgramAddress [tagBytes tagAuth, bytesAt s.mem (l.pool + 8) 32, ⟨#[s.mem (ixPtr + 1)]⟩] pid =
      some (bytesAt s.mem (l.auth + 8) 32)) ∧
  ∃ t : SvmState, Launched s t l (s.mem (ixPtr + 1)) ∧ LaunchMetadata s t l.mint ixPtr ∧
    (s.readU64 (ixPtr + 2) = 0 → s'.mem = t.mem ∧ Ends s s' (event 1 s.slot 0 0 0)) ∧
    (0 < s.readU64 (ixPtr + 2) →
      165 ≤ s.readU64 (l.creatorA + 80) ∧ key s (l.creatorA + 88 + 32) = key s (l.creator + 8) ∧
      ∀ P : ByteArray → Prop, TransferSpecAll s.cpiHandler tokenProgramKey →
      TransferSpec P s.cpiHandler token2022Key → MintLocal P t l.mint → ∃ out net leg fee cr bb tr,
      Bought t s' l.trade (s.readU64 (ixPtr + 2)) (s.readU64 (ixPtr + 10)) 0 out net leg fee cr bb tr ∧
      out ≤ Launchpad.supply / 10000 * (s.readU16 (l.cfg + 88 + 280)).toUInt64 ∧
      LaunchMetadata s s' l.mint ixPtr ∧
      Ends s s' (event 2 1 (net + fee) out fee ++ event 1 s.slot out 0 0))

/-- Away from what a launch writes before its count: the mint's data length and its data up to 560 bytes; the pool's
record; the token vault's balance. -/
def LFar (mint pool vaultA x : Ptr) : Prop :=
  (x.toNat < mint.toNat + 80 ∨ mint.toNat + 88 + 560 ≤ x.toNat) ∧
  (x.toNat < pool.toNat + 88 ∨ pool.toNat + 88 + 512 ≤ x.toNat) ∧
  (x.toNat < vaultA.toNat + 152 ∨ vaultA.toNat + 160 ≤ x.toNat)

/-- Bytes above the stack, where two states agree. -/
theorem bytesAt_above {s t : SvmState} (A : AgreeAbove s t) {p : UInt64} {n : Nat} (h1 : s.stackSp.toNat ≤ p.toNat)
    (h2 : p.toNat + n < 2 ^ 64) : bytesAt t.mem p n = bytesAt s.mem p n :=
  bytesAt_frame h2 fun x a _ => A x (by omega)

/-- The mint's bytes from its decimals to the end of its first 234: a launch leaves them as they were. -/
def LKept (mint x : Ptr) : Prop := mint.toNat + 88 + 44 ≤ x.toNat ∧ x.toNat < mint.toNat + 88 + 234

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
/-- Launch, whole: for the accounts the input walk gives, a successful launch checked `LaunchOk`; the authority is
the address `["auth", pool, bump]` derives, unless it signed (Agave's rule); the launch is `Launched`; and then, if
the instruction asked for a creator buy (more than 0 at byte 2), it is `Bought` (no surcharge, at least the amount at
byte 10), of at most the cap Config allows, under the transfer contracts and the mint policy `LaunchDone` names; if
not, nothing else changed. The System program and Token-2022 are assumed to behave as specified for the calls the
launch itself makes. -/
theorem launch_ok {a0 progId ixPtr ixLen : Ptr} {s s' : SvmState} {u : Unit}
    (hsp : 4096 ≤ s.stackSp.toNat)
    (hL : (∀ a ∈ [(walkLaunch s a0).creator, (walkLaunch s a0).mint, (walkLaunch s a0).pool, (walkLaunch s a0).auth,
      (walkLaunch s a0).vaultA, (walkLaunch s a0).vaultB, (walkLaunch s a0).lpMint, (walkLaunch s a0).cfg,
      (walkLaunch s a0).wsolMint, (walkLaunch s a0).sysProg, (walkLaunch s a0).tokenProg, (walkLaunch s a0).tok22,
      (walkLaunch s a0).creatorA, (walkLaunch s a0).creatorB], s.readU8 a = 0xFF) →
      LaunchLayout s ixPtr (walkLaunch s a0))
    (hA0 : AllocateZeroSpec s.cpiHandler)
    (hMI : MetadataInitSpec s.cpiHandler token2022Key) (hMU : MetadataUpdateSpec s.cpiHandler token2022Key)
    (hMT : MintToSpec s.cpiHandler token2022Key) (hRv : RevokeSpec s.cpiHandler token2022Key)
    (h : launch a0 progId ixPtr ixLen s = .ok u s') : LaunchDone s s' (walkLaunch s a0) progId ixPtr ixLen := by
  unfold LaunchDone
  unfold launch nextDistinct AccountView.requireNonDup checkSystemProg checkTokenProg checkToken2022 checkConfig
    checkWsolMint isWsol keyIs AccountView.isWritable AccountView.isSigner AccountView.ownerPtr
    AccountView.dataLen AccountView.dataPtr AccountView.keyPtr loadU64 loadU8 at h
  run_simp at h
  simp only [ite_err_ok, SvmStep.ok.injEq, ABI.nonDupMarker, UInt64.add_zero, Bool.and_eq_true,
    Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have ew : walkLaunch s a0 = ⟨a0, Spec.nextAcc s a0, Spec.nextAcc s (Spec.nextAcc s a0),
      Spec.skipV s a0 3, Spec.skipV s a0 4, Spec.skipV s a0 5, Spec.skipV s a0 6, Spec.skipV s a0 7,
      Spec.skipV s a0 8, Spec.skipV s a0 9, Spec.skipV s a0 10, Spec.skipV s a0 11, Spec.skipV s a0 12,
      Spec.skipV s a0 13⟩ := rfl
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
  generalize e11 : Spec.nextAcc s a10 = a11 at *
  generalize e12 : Spec.nextAcc s a11 = a12 at *
  generalize e13 : Spec.nextAcc s a12 = a13 at *
  have ew' : walkLaunch s a0 = ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := by rw [ew]; subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13; rfl
  clear ew
  rw [ew'] at hL ⊢
  obtain ⟨hlen, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, sg0, sg2, wr2, po, pl, pm, cw, co, cl, cm, csys, cT, c22, cW,
    ⟨⟨⟨⟨nl0, nl1⟩, sl0⟩, sl1⟩, ul⟩, hix, ans, h⟩ := h
  have nd : ∀ a ∈ [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13], s.readU8 a = 0xFF := by
    intro a ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact n0 | exact n1 | exact n2 | exact n3 | exact n4 | exact n5 | exact n6 | exact n7 | exact n8 | exact n9 | exact n10 | exact n11 | exact n12 | exact n13
  obtain ⟨hab, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, htop, ixa, ixt, lva, lvb, lca, lcb, lw⟩ := hL nd
  simp only at hab l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 htop ixa lva lvb lca lcb lw
  have ans' : s.mem (a3 + 1) = 0 := by simpa using ans
  have hsys : key s (a9 + 8) = (0, 0, 0, 0) := by
    simp only [UInt64.or_eq_zero_iff] at csys
    obtain ⟨⟨⟨z0, z1⟩, z2⟩, z3⟩ := csys
    simp only [key, UInt64.add_assoc, UInt64.reduceAdd] at z0 z1 z2 z3 ⊢
    rw [z0, z1, z2, z3]
  have kT : key s (a10 + 8) = tokenProgramKey := by
    obtain ⟨⟨⟨z0, z1⟩, z2⟩, z3⟩ := cT
    simp only [key, tokenProgramKey, UInt64.add_assoc, UInt64.reduceAdd] at z0 z1 z2 z3 ⊢
    simp only [z0, z1, z2, z3]
  have k22 : key s (a11 + 8) = token2022Key := by
    obtain ⟨⟨⟨z0, z1⟩, z2⟩, z3⟩ := c22
    simp only [key, token2022Key, UInt64.add_assoc, UInt64.reduceAdd] at z0 z1 z2 z3 ⊢
    simp only [z0, z1, z2, z3]
  have kW : key s (a8 + 8) = wsolKey := by
    obtain ⟨⟨⟨z0, z1⟩, z2⟩, z3⟩ := cW
    simp only [key, wsolKey, UInt64.add_assoc, UInt64.reduceAdd] at z0 z1 z2 z3 ⊢
    simp only [z0, z1, z2, z3]
  clear csys cT c22 cW ans ew'
  have ab : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ a13.toNat → AboveStack s.stackSp a :=
    fun a h1 h2 => ⟨h1, by omega⟩
  -- the authority's allocation, and the checks after it, read back in `s`
  obtain ⟨_, t1, hal, k⟩ := bind_ok h
  have o1 : Only s t1 := Only.of_run hal
  obtain ⟨Asp, Ah, Afr, Apda⟩ := Kit.systemAllocateSigned_ok (by omega) (ab a9 (by omega) (by omega))
    (ab a3 (by omega) (by omega)) (ab (a2 + 8) (by lin) (by lin)) hA0 hsys hal
  have AG : AgreeAbove s t1 := fun x hx => Afr x (Or.inr hx)
  have kc1 := kc_sysAlloc _ _ _ _ _ _ _ _ _ hal
  have q1 : t1.stackSp.toNat + 200 = s.stackSp.toNat := by
    rw [Asp]; exact sub_toNat' (b := 200) (by simp; omega)
  obtain ⟨_, t2, h2, k2⟩ := bind_ok k
  obtain ⟨e2, MO⟩ := checkLaunchMint_ok h2
  subst t2
  obtain ⟨_, t2, h2, k3⟩ := bind_ok k2
  obtain ⟨e2, VA⟩ := checkVault_ok h2
  subst t2
  obtain ⟨_, t2, h2, k4⟩ := bind_ok k3
  obtain ⟨e2, VB⟩ := checkVault_ok h2
  subst t2
  obtain ⟨_, t2, h2, k⟩ := bind_ok k4
  obtain ⟨e2, VL⟩ := checkLpMint_ok h2
  subst t2
  clear k2 k3 k4
  have MO' := MO.back AG (ab a1 (by omega) (by omega)) (ab a3 (by omega) (by omega))
  have VA' := VA.back AG (ab a4 (by omega) (by omega)) (ab a1 (by omega) (by omega)) (ab a11 (by omega) (by omega))
    (ab a3 (by omega) (by omega))
  have VB' := VB.back AG (ab a5 (by omega) (by omega)) (ab a8 (by omega) (by omega)) (ab a10 (by omega) (by omega))
    (ab a3 (by omega) (by omega))
  have VL' := VL.back AG (ab a6 (by omega) (by omega)) (ab a10 (by omega) (by omega)) (ab a3 (by omega) (by omega))
  have m80 : t1.readU64 (a1 + 80) = 234 := MO.len
  -- the metadata
  have ab1 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ a13.toNat → AboveStack t1.stackSp a :=
    fun a h1 h2 => ⟨by omega, by omega⟩
  have hb18 := (s.mem (ixPtr + 18)).toNat_lt
  have hb19 := (s.mem (ixPtr + 19)).toNat_lt
  have hb20 := (s.mem (ixPtr + 20)).toNat_lt
  have nl1' := UInt64.le_iff_toNat_le.mp (of_decide_eq_true nl1)
  have sl1' := UInt64.le_iff_toNat_le.mp (of_decide_eq_true sl1)
  have ul' := UInt64.le_iff_toNat_le.mp (of_decide_eq_true ul)
  simp only [UInt8.toNat_toUInt64, UInt64.reduceToNat] at nl1' sl1' ul'
  have u18 : (s.mem (ixPtr + 18)).toUInt64.toNat = (s.mem (ixPtr + 18)).toNat := UInt8.toNat_toUInt64 _
  have u19 : (s.mem (ixPtr + 19)).toUInt64.toNat = (s.mem (ixPtr + 19)).toNat := UInt8.toNat_toUInt64 _
  have u20 : (s.mem (ixPtr + 20)).toUInt64.toNat = (s.mem (ixPtr + 20)).toNat := UInt8.toNat_toUInt64 _
  have e88 : (a1 + 88).toNat = a1.toNat + 88 := by lin
  have e254 : (a1 + 88 + 166).toNat = a1.toNat + 254 := by lin
  have EXT : bytesAt t1.mem (a1 + 88 + 166) 4 = le16 18 ++ le16 64 := by
    rw [show (4 : Nat) = 2 + 2 from rfl, bytesAt_split (a' := a1 + 88 + 168) (by lin),
      readU16_bytes (m := t1.mem) MO.extType, readU16_bytes (m := t1.mem) MO.extLen]; rfl
  obtain ⟨_, t3, h3, k⟩ := bind_ok k
  have o3 : Only s t3 := o1.trans (Only.of_run h3)
  obtain ⟨sp3, H3, len3, B3, ML3, F3⟩ := metadataInit_ok (by omega) (ab1 a11 (by omega) (by omega))
    (ab1 a1 (by omega) (by omega)) (ab1 a3 (by omega) (by omega)) ⟨by lin, by lin⟩ ⟨by lin, by lin⟩ ⟨by lin, by lin⟩
    (by rw [Ah]; exact hMI) (by rw [AG.key' (by lin) (by lin)]; exact k22) (by simp only [UInt8.toNat_toUInt64]; omega)
    m80 EXT h3
  have kc3 := kc_metadataInit _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3
  have q3 : t3.stackSp.toNat + 768 = t1.stackSp.toNat := by
    rw [sp3]; exact sub_toNat' (b := 768) (by simp only [UInt64.reduceToNat]; omega)
  simp only [UInt8.toNat_toUInt64] at len3 B3 F3
  generalize hN : acctLen (318 + (s.mem (ixPtr + 18)).toNat + (s.mem (ixPtr + 19)).toNat +
    (s.mem (ixPtr + 20)).toNat) = N at len3 B3 F3
  have hN1 : 318 + (s.mem (ixPtr + 18)).toNat + (s.mem (ixPtr + 19)).toNat + (s.mem (ixPtr + 20)).toNat ≤ N := by
    rw [← hN]; unfold acctLen; split <;> omega
  have hN2 : N ≤ 560 := by rw [← hN]; unfold acctLen; split <;> omega
  have G3 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (x.toNat < a1.toNat + 80 ∨
      (a1.toNat + 88 ≤ x.toNat ∧ x.toNat < a1.toNat + 88 + 234) ∨ a1.toNat + 88 + N ≤ x.toNat) →
      t3.mem x = s.mem x := fun x hx hm =>
    (F3 x (by omega) hm).trans (AG x hx)
  have ab3 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ a13.toNat → AboveStack t3.stackSp a :=
    fun a h1 h2 => ⟨by omega, by omega⟩
  have e80 : (a1 + 80).toNat = a1.toNat + 80 := by lin
  have lenM3 : t3.readU64 (a1 + 80) ≤ 10485760 := UInt64.le_iff_toNat_le.mpr (by rw [len3]; simp; omega)
  obtain ⟨_, t4, h4, k⟩ := bind_ok k
  have o4 : Only s t4 := o3.trans (Only.of_run h4)
  obtain ⟨sp4, H4, Z4, F4⟩ := metadataFreeze_ok (by omega) (ab3 a11 (by omega) (by omega))
    (ab3 a1 (by omega) (by omega)) (ab3 a3 (by omega) (by omega)) (by rw [H3, Ah]; exact hMU)
    (by rw [key_frame (p := a11 + 8) (by lin) fun x h1 h2 => by
      have e : (a11 + 8).toNat = a11.toNat + 8 := by lin
      exact G3 x (by omega) (Or.inr (Or.inr (by omega)))]; exact k22) lenM3 ML3 h4
  have kc4 := kc_metadataFreeze _ _ _ _ _ _ _ _ h4
  have q4 : t4.stackSp.toNat + 488 = t3.stackSp.toNat := by
    rw [sp4]; exact sub_toNat' (b := 488) (by simp only [UInt64.reduceToNat]; omega)
  have m4 : t4.readU64 (a1 + 80) = t3.readU64 (a1 + 80) :=
    rd_of (a := a1 + 80) (by lin) fun x h1 h2 => F4 x (by omega) (Or.inl (by omega))
  have G4 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (x.toNat < a1.toNat + 80 ∨ a1.toNat + 88 + 560 ≤ x.toNat ∨
      (a1.toNat + 88 ≤ x.toNat ∧ x.toNat < a1.toNat + 88 + 234)) → t4.mem x = s.mem x := fun x hx hm =>
    (F4 x (by omega) (by omega)).trans (G3 x hx (by omega))
  have G4' : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (LFar a1 a2 a4 x ∨ LKept a1 x) → t4.mem x = s.mem x :=
    fun x hx hf => G4 x hx (by unfold LFar LKept at hf; omega)
  -- the metadata, its update authority none
  have e234 : (a1 + 88 + 234).toNat = a1.toNat + 322 := by lin
  have e238 : (a1 + 88 + 238).toNat = a1.toNat + 326 := by lin
  have META4 := metaEntry_freeze (m' := t4.mem) (q := a1 + 88 + 238) (by simp) (by lin) (by omega) (by omega) B3
    Z4 fun x h1 h2 h3 => F4 x (by omega) (by omega)
  clear G3 F3 F4 B3 ML3 Z4
  -- the supply, minted to the token vault
  have e_m : (a1 + 124).toNat = a1.toNat + 124 := by lin
  have e_v : (a4 + 152).toNat = a4.toNat + 152 := by lin
  have e_d : (a2 + 88).toNat = a2.toNat + 88 := by lin
  have e_c : (a7 + 88).toNat = a7.toNat + 88 := by lin
  have ab4 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ a13.toNat → AboveStack t4.stackSp a :=
    fun a h1 h2 => ⟨by omega, by omega⟩
  have lenM4 : t4.readU64 (a1 + 80) ≤ 10485760 := by rw [m4]; exact lenM3
  have lenV4 : t4.readU64 (a4 + 80) ≤ 10485760 := by
    have e : (a4 + 80).toNat = a4.toNat + 80 := by lin
    rw [rd_of (a := a4 + 80) (by lin) fun x h1 h2 =>
      G4' x (by omega) (Or.inl (by unfold LFar; omega))]
    exact lva
  have k22_4 : key t4 (a11 + 8) = token2022Key := by
    have e : (a11 + 8).toNat = a11.toNat + 8 := by lin
    rw [key_frame (p := a11 + 8) (by lin) fun x h1 h2 => G4' x (by omega) (Or.inl (by unfold LFar; omega))]
    exact k22
  obtain ⟨_, t5, h5, k⟩ := bind_ok k
  have o5 : Only s t5 := o4.trans (Only.of_run h5)
  have W5 := tokenMintToSigned_writable (K := token2022Key) (by omega)
    (ab4 a11 (by omega) (by omega)) (ab4 a1 (by omega) (by omega)) (ab4 a4 (by omega) (by omega))
    (ab4 a3 (by omega) (by omega)) (by rw [H4, H3, Ah]; exact hMT) k22_4 h5
  have mw : s.readU8 (a1 + 2) ≠ 0 := by
    have e : (a1 + 2).toNat = a1.toNat + 2 := by lin
    show s.mem _ ≠ 0; rw [← G4' (a1 + 2) (by omega) (Or.inl (by unfold LFar; omega))]; exact W5.1
  have vw : s.readU8 (a4 + 2) ≠ 0 := by
    have e : (a4 + 2).toNat = a4.toNat + 2 := by lin
    show s.mem _ ≠ 0; rw [← G4' (a4 + 2) (by omega) (Or.inl (by unfold LFar; omega))]; exact W5.2
  clear W5
  obtain ⟨M, -, Msp, Mh⟩ := tokenMintToSigned_ok (K := token2022Key) (by omega)
    (ab4 a11 (by omega) (by omega)) (ab4 a1 (by omega) (by omega)) (ab4 a4 (by omega) (by omega))
    (ab4 a3 (by omega) (by omega)) (ab4 (a2 + 8) (by lin) (by lin)) (by rw [H4, H3, Ah]; exact hMT)
    k22_4 (by lin) ⟨lenM4, lenV4⟩ h5
  obtain ⟨-, -, -, Ms, Md, Mf⟩ := M
  have kc5 := kc_mintToSigned _ _ _ _ _ _ _ _ _ _ _ h5
  have q5 : t5.stackSp.toNat + 368 = t4.stackSp.toNat := by
    rw [Msp]; exact sub_toNat' (b := 368) (by simp only [UInt64.reduceToNat]; omega)
  have F5 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (x.toNat < a1.toNat + 124 ∨ a1.toNat + 132 ≤ x.toNat) →
      (x.toNat < a4.toNat + 152 ∨ a4.toNat + 160 ≤ x.toNat) → t5.mem x = t4.mem x := fun x hx h1 h2 =>
    Mf x (Or.inr (by omega)) (outside_of (by rw [e_m]; omega) (by lin)) (outside_of (by rw [e_v]; omega) (by lin))
  have G5 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (LFar a1 a2 a4 x ∨ LKept a1 x) → t5.mem x = s.mem x :=
    fun x hx hf => (F5 x hx (by unfold LFar LKept at hf; omega) (by unfold LFar LKept at hf; omega)).trans (G4' x hx hf)
  -- the minting authority, revoked
  have ab5 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ a13.toNat → AboveStack t5.stackSp a :=
    fun a h1 h2 => ⟨by omega, by omega⟩
  have lenM5 : t5.readU64 (a1 + 80) ≤ 10485760 := by
    have e : (a1 + 80).toNat = a1.toNat + 80 := by lin
    rw [rd_of (a := a1 + 80) (by lin) fun x h1 h2 => F5 x (by omega) (by omega) (by omega)]
    exact lenM4
  have k22_5 : key t5 (a11 + 8) = token2022Key := by
    have e : (a11 + 8).toNat = a11.toNat + 8 := by lin
    rw [key_frame (p := a11 + 8) (by lin) fun x h1 h2 => F5 x (by omega) (by omega) (by omega)]
    exact k22_4
  obtain ⟨_, t6, h6, k⟩ := bind_ok k
  have o6 : Only s t6 := o5.trans (Only.of_run h6)
  obtain ⟨sp6, H6, -, -, R6⟩ := revokeMint_ok (K := token2022Key) (by omega) (ab5 a11 (by omega) (by omega))
    (ab5 a1 (by omega) (by omega)) (ab5 a3 (by omega) (by omega)) (by rw [Mh, H4, H3, Ah]; exact hRv) k22_5
    lenM5 h6
  have kc6 := kc_revokeMint _ _ _ _ _ _ _ _ h6
  have q6 : t6.stackSp.toNat + 448 = t5.stackSp.toNat := by
    rw [sp6]; exact sub_toNat' (b := 448) (by simp only [UInt64.reduceToNat]; omega)
  have G6 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (LFar a1 a2 a4 x ∨ LKept a1 x) → t6.mem x = s.mem x :=
    fun x hx hf => by
      rw [R6 x (by omega), ite_eq_right_iff.mpr (fun hh => absurd hh (by unfold LFar LKept at hf; omega))]; exact G5 x hx hf
  -- the slot, the record, the count
  obtain ⟨slot, t7, h7, k⟩ := bind_ok k
  have o7 : Only s t7 := o6.trans (Only.of_run h7)
  obtain ⟨rfl, SO7, q7⟩ := currentSlot_ok (by omega) h7
  have G7 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (LFar a1 a2 a4 x ∨ LKept a1 x) → t7.mem x = s.mem x :=
    fun x hx hf => (SO7.2.2 x (by omega)).trans (G6 x hx hf)
  obtain ⟨_, t8, h8, k⟩ := bind_ok k
  have o8 : Only s t8 := o7.trans (Only.of_run h8)
  have PW := writeLaunchPool_ok (by lin) (by lin) (by lin) (by lin) (by lin) (by lin) (by lin) (by lin)
    (by lin) (by lin) (by lin) (by lin) (by lin) (by lin) (by lin) (by lin) h8
  have G8 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (LFar a1 a2 a4 x ∨ LKept a1 x) → t8.mem x = s.mem x :=
    fun x hx hf => (PW.frame x (by rw [e_d]; unfold LFar LKept at hf; omega)).trans (G7 x hx hf)
  obtain ⟨_, t9, h9, k⟩ := bind_ok k
  obtain ⟨w, hw, hwo, rfl⟩ := addStat_ok' h9
  simp only [cLaunches] at hw
  have o9 := o8.trans (Only.writeU64 t8 (a7 + 88 + 352) (satAdd w 1))
  generalize eT9 : t8.writeU64 (a7 + 88 + 352) (satAdd w 1) = t9 at k
  rw [eT9] at o9
  clear h9
  have e_cl : (a7 + 88 + 352).toNat = a7.toNat + 440 := by lin
  have F9 : ∀ x : UInt64, (x.toNat < a7.toNat + 440 ∨ a7.toNat + 448 ≤ x.toNat) → t9.mem x = t8.mem x :=
    fun x hx => by rw [← eT9]; exact mw64 (by rw [e_cl]; exact hx) (by lin)
  have F69 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (x.toNat < a2.toNat + 88 ∨ a2.toNat + 600 ≤ x.toNat) →
      (x.toNat < a7.toNat + 440 ∨ a7.toNat + 448 ≤ x.toNat) → t9.mem x = t6.mem x := fun x hx h1 h2 =>
    (F9 x h2).trans ((PW.frame x (by rw [e_d]; omega)).trans (SO7.2.2 x (by omega)))
  have F59 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (x.toNat < a1.toNat + 88 ∨ a1.toNat + 124 ≤ x.toNat) →
      (x.toNat < a2.toNat + 88 ∨ a2.toNat + 600 ≤ x.toNat) →
      (x.toNat < a7.toNat + 440 ∨ a7.toNat + 448 ≤ x.toNat) → t9.mem x = t5.mem x := fun x hx h0 h1 h2 => by
    rw [F69 x hx h1 h2, R6 x (by omega)]; exact ite_eq_right_iff.mpr (fun hh => absurd hh (by omega))
  have G9 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (LFar a1 a2 a4 x ∨ LKept a1 x) →
      (x.toNat < a7.toNat + 440 ∨ a7.toNat + 448 ≤ x.toNat) → t9.mem x = s.mem x := fun x hx hf hc =>
    (F9 x hc).trans (G8 x hx hf)
  -- the clock, the handler, the stack
  have sl6 : t6.slot = s.slot := by rw [kc6.2, kc5.2, kc4.2, kc3.2, kc1.2]
  have un6 : t6.unixTimestamp = s.unixTimestamp := by rw [kc6.1, kc5.1, kc4.1, kc3.1, kc1.1]
  have ck9 : t9.unixTimestamp = s.unixTimestamp ∧ t9.slot = s.slot := by
    obtain ⟨m, sp, e8⟩ := PW.only; obtain ⟨m', sp', e7⟩ := SO7.1
    rw [← eT9, e8, e7]; exact ⟨un6, sl6⟩
  have hd9 : t9.cpiHandler = s.cpiHandler := by
    rw [← eT9]; exact PW.only.handler.trans (SO7.1.handler.trans (H6.trans (Mh.trans (H4.trans (H3.trans Ah)))))
  have sp9 : t9.stackSp = t7.stackSp := by rw [← eT9]; exact PW.sp
  have sp9n : t9.stackSp.toNat = t7.stackSp.toNat := by rw [sp9]
  rw [sl6] at PW
  -- the record, as read in `s`
  have REC : PoolRecord s t9 (a2 + 88) (a7 + 88) (s.mem (ixPtr + 1)) a1 a8 a4 a5 a6 a3 a0 a7 s.slot := by
    refine PoolRecord.transport (by rw [e_d]; omega) (by rw [e_c]; omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ PW.record
    · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x h1 h2 <;>
        exact (G7 x (by omega) (Or.inl (by unfold LFar; omega))).symm
    · intro x h1 h2; rw [e_c] at h1 h2; exact (G7 x (by omega) (Or.inl (by unfold LFar; omega))).symm
    · intro x h1 h2; rw [e_d] at h1 h2; exact F9 x (by omega)
  -- the supply, minted to the vault
  have e124 : a1 + 88 + 36 = a1 + 124 := by simp only [UInt64.add_assoc, UInt64.reduceAdd]
  have e152 : a4 + 88 + 64 = a4 + 152 := by simp only [UInt64.add_assoc, UInt64.reduceAdd]
  have mint5 : t5.readU64 (a1 + 124) = supply := by
    have h4s : t4.readU64 (a1 + 124) = 0 := by
      rw [rd_of (a := a1 + 124) (by lin) fun x h1 h2 => G4 x (by omega) (Or.inr (Or.inr ⟨by omega, by omega⟩))]
      have := MO'.supply; rwa [e124] at this
    apply UInt64.toNat_inj.mp; rw [Ms, h4s]; simp
  have vault5 : t5.readU64 (a4 + 152) = supply := by
    have h4s : t4.readU64 (a4 + 152) = 0 := by
      rw [rd_of (a := a4 + 152) (by lin) fun x h1 h2 => G4 x (by omega) (Or.inr (Or.inl (by omega)))]
      have := VA'.empty; rwa [e152] at this
    apply UInt64.toNat_inj.mp; rw [Md, h4s]; simp
  have L : Launched s t9 ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ (s.mem (ixPtr + 1)) := by
    refine ⟨REC, ?_, ?_, ?_, ?_, ?_, ?_, ck9, hd9, ?_⟩
    · show t9.readU64 (a1 + 88 + 36) = supply
      rw [e124, rd_of (a := a1 + 124) (by lin) fun x h1 h2 => F59 x (by omega) (by omega) (by omega) (by omega)]
      exact mint5
    · show t9.readU64 (a4 + 88 + 64) = supply
      rw [e152, rd_of (a := a4 + 152) (by lin) fun x h1 h2 => F59 x (by omega) (by omega) (by omega) (by omega)]
      exact vault5
    · intro x h1 h2
      dsimp only at h1 h2
      have e88 : (a1 + 88).toNat = a1.toNat + 88 := by lin
      show t9.mem x = 0
      rw [F69 x (by omega) (by omega) (by omega), R6 x (by omega)]
      exact ite_eq_left_iff.mpr (fun hh => absurd ⟨by omega, by omega⟩ hh)
    · intro x h1 h2
      dsimp only at h1 h2
      have e88 : (a1 + 88).toNat = a1.toNat + 88 := by lin
      exact G9 x (by omega) (Or.inr ⟨by omega, by omega⟩) (by omega)
    · show t9.readU64 (a7 + 88 + 352) = satAdd (s.readU64 (a7 + 88 + 352)) 1
      have hs : s.readU64 (a7 + 88 + 352) = w := by
        rw [← hw, rd_of (a := a7 + 88 + 352) (by lin) fun x h1 h2 =>
          G8 x (by omega) (Or.inl (by unfold LFar; omega))]
      rw [← eT9, rd_same, hs]
    · intro x hx hm hp ho hc
      dsimp only at hx hm hp ho hc
      have ho' : x.toNat < a4.toNat + 152 ∨ a4.toNat + 160 ≤ x.toNat := by
        revert ho; simp only [Outside, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_add,
          UInt64.reduceToNat]; omega
      have hc' : x.toNat < a7.toNat + 440 ∨ a7.toNat + 448 ≤ x.toNat := by
        revert hc; simp only [Outside, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_add,
          UInt64.reduceToNat]; omega
      exact G9 x hx (Or.inl ⟨hm, hp, ho'⟩) hc'
    · rw [sp9]; constructor <;> omega
  -- the metadata, as the launch left it
  have T94 : ∀ x : UInt64, (a1.toNat + 80 ≤ x.toNat ∧ x.toNat < a1.toNat + 88) ∨
      (a1.toNat + 88 + 234 ≤ x.toNat ∧ x.toNat < a1.toNat + 88 + 560) → t9.mem x = t4.mem x := fun x hx =>
    (F59 x (by omega) (by omega) (by omega) (by omega)).trans (F5 x (by omega) (by omega) (by omega))
  have r9 : t9.readU64 (a1 + 80) = t3.readU64 (a1 + 80) := by
    rw [← m4]; exact rd_of (by lin) fun x h1 h2 => T94 x (Or.inl ⟨by omega, by omega⟩)
  have MD9 : LaunchMetadata s t9 a1 ixPtr := by
    have hsz : (launchStrings s ixPtr).size = 12 + (s.mem (ixPtr + 18)).toNat + (s.mem (ixPtr + 19)).toNat +
        (s.mem (ixPtr + 20)).toNat := by
      simp only [launchStrings, ByteArray.size_append, le32_size, bytesAt_size]; omega
    have eN : 306 + (launchStrings s ixPtr).size = 318 + (s.mem (ixPtr + 18)).toNat + (s.mem (ixPtr + 19)).toNat +
        (s.mem (ixPtr + 20)).toNat := by rw [hsz]; omega
    refine ⟨by rw [r9, len3, eN, hN], ?_⟩
    rw [r9, len3, eN, hN, bytesAt_frame (m := t4.mem) (by omega) fun x h1 h2 => T94 x (Or.inr ⟨by omega, by omega⟩),
      META4]
    simp (disch := lin) only [bytesAt_above AG]
    simp only [launchStrings, UInt64.add_assoc]
  -- what was checked
  have LOK : LaunchOk s progId ixPtr ixLen ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := by
    have hn0 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true nl0)
    have hs0 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true sl0)
    have hx := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hix)
    simp only [UInt8.toNat_toUInt64, UInt64.reduceToNat, UInt64.toNat_add] at hn0 hs0 hx
    exact { nonDup := nd
            nameLen := ⟨UInt8.lt_iff_toNat_lt.mpr (by simp; omega), UInt8.le_iff_toNat_le.mpr (by simp; omega)⟩
            symbolLen := ⟨UInt8.lt_iff_toNat_lt.mpr (by simp; omega), UInt8.le_iff_toNat_le.mpr (by simp; omega)⟩
            uriLen := UInt8.le_iff_toNat_le.mpr (by simp; omega)
            ixLen := by omega
            creatorSigned := sg0, poolSigned := sg2, poolWritable := wr2, poolOwner := po, poolLen := pl,
            poolFresh := pm, cfgWritable := cw, cfgOk := ⟨co, cl, cm⟩, sysProg := hsys, tokenProg := kT,
            tok22 := k22, wsolMint := kW, authNotSigner := ans', mintOk := MO', vaultA := VA', vaultB := VB',
            lpMint := VL', mintWritable := mw, vaultAWritable := vw }
  -- the creator's buy, read as it was
  have eix2 : (ixPtr + 2).toNat = ixPtr.toNat + 2 := by lin
  have eix10 : (ixPtr + 10).toNat = ixPtr.toNat + 10 := by lin
  have e280 : (a7 + 88 + 280).toNat = a7.toNat + 368 := by lin
  have hdb : t9.readU64 (ixPtr + 2) = s.readU64 (ixPtr + 2) :=
    rd_of (by omega) fun x h1 h2 => G9 x (by omega) (Or.inl (by unfold LFar; omega)) (by omega)
  have hdm : t9.readU64 (ixPtr + 10) = s.readU64 (ixPtr + 10) :=
    rd_of (by omega) fun x h1 h2 => G9 x (by omega) (Or.inl (by unfold LFar; omega)) (by omega)
  have hcap : t9.readU16 (a7 + 88 + 280) = s.readU16 (a7 + 88 + 280) :=
    rd16_of (by omega) fun x h1 h2 => G9 x (by omega) (Or.inl (by unfold LFar; omega)) (by omega)
  refine ⟨hlen, LOK, Apda, t9, L, MD9, ?_, ?_⟩
  all_goals
    unfold loadU16 at k
    simp only [load64_bind, load16_bind, cDevBuyCap] at k
    rw [hdb, hdm, hcap] at k
  · intro h0
    simp only [show ¬ (s.readU64 (ixPtr + 2) > 0) by rw [h0]; decide, ↓reduceIte, pure_bind'] at k
    obtain ⟨_, s2, hr, kb2⟩ := bind_ok k
    obtain ⟨-, e2⟩ := require_ok hr
    rw [e2] at kb2
    simp only [log64, log64_run, SvmStep.ok.injEq] at kb2
    obtain ⟨-, hs'⟩ := kb2
    rw [← hs']
    refine ⟨rfl, ?_⟩
    rw [show t6.slot = s.slot from o6.slot]
    exact Ends.of_only o9 (ends_log64 _ _ _ _ _ _)
  · intro h0
    simp only [show s.readU64 (ixPtr + 2) > 0 from h0, ↓reduceIte] at k
    -- the destination of the tokens: a token account of the creator's
    obtain ⟨dl, s1a, hl1, k⟩ := bind_ok k
    simp only [rawLoadU64_apply, SvmStep.ok.injEq] at hl1; obtain ⟨hdl, hs1a⟩ := hl1; rw [← hs1a] at k
    obtain ⟨_, s1b, hr1, k⟩ := bind_ok k
    obtain ⟨fa, hs1b⟩ := require_ok hr1; rw [hs1b] at k
    obtain ⟨pe, s1c, hp1, k⟩ := bind_ok k
    rw [Kit.pubkeyEq_eq] at hp1; simp only [SvmStep.ok.injEq] at hp1; obtain ⟨hpe, hs1c⟩ := hp1; rw [← hs1c] at k
    obtain ⟨_, s1d, hr2, k⟩ := bind_ok k
    obtain ⟨fb, hs1d⟩ := require_ok hr2; rw [hs1d] at k
    rw [← hdl] at fa; rw [← hpe] at fb
    simp only [decide_eq_true_eq, ge_iff_le] at fa fb
    obtain ⟨r, s1, hb1, kb1⟩ := bind_ok k
    obtain ⟨_, s2, hr, kb2⟩ := bind_ok kb1
    obtain ⟨hc, e2⟩ := require_ok hr
    rw [e2] at kb2
    simp only [log64, log64_run, SvmStep.ok.injEq] at kb2
    obtain ⟨-, hs'⟩ := kb2
    have rdF : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → LFar a1 a2 a4 a → LFar a1 a2 a4 (a + 7) →
        a.toNat + 8 ≤ a7.toNat + 440 ∨ a7.toNat + 448 ≤ a.toNat → t9.readU64 a = s.readU64 a :=
      fun a h0 h1 f0 f7 hc => rd_of h1 fun x x1 x2 => G9 x (by omega) (Or.inl (by
        have e7 : (a + 7).toNat = a.toNat + 7 := by lin
        unfold LFar at f0 f7 ⊢; omega)) (by omega)
    have e80 : (a1 + 80).toNat = a1.toNat + 80 := by lin
    have len9 : t9.readU64 (a1 + 80) = t3.readU64 (a1 + 80) := by
      rw [← m4]
      exact rd_of (a := a1 + 80) (by lin) fun x h1 h2 =>
        (F59 x (by omega) (by omega) (by omega) (by omega)).trans (F5 x (by omega) (by omega) (by omega))
    have lenS := congrArg UInt64.toNat MO'.len
    simp only [UInt64.reduceToNat] at lenS
    have hLT : LaunchTradeLayout t9 (Launch.trade ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩) := by
      refine ⟨?_, by simp only [Launch.trade]; omega, by simp only [Launch.trade]; omega, ?_,
        by simp only [Launch.trade]; omega, by simp only [Launch.trade]; omega, by simp only [Launch.trade]; omega,
        by simp only [Launch.trade]; omega, by simp only [Launch.trade]; omega, by simp only [Launch.trade]; omega,
        by simp only [Launch.trade]; omega, by simp only [Launch.trade]; omega, by simp only [Launch.trade]; omega,
        ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Launch.trade]
      · rw [len9]; omega
      · rw [len9]; omega
      · have e : (a4 + 80).toNat = a4.toNat + 80 := by lin
        rw [rdF (a4 + 80) (by omega) (by omega) (by unfold LFar; omega) (by unfold LFar; lin) (by omega)]; exact lva
      · have e : (a5 + 80).toNat = a5.toNat + 80 := by lin
        rw [rdF (a5 + 80) (by omega) (by omega) (by unfold LFar; omega) (by unfold LFar; lin) (by omega)]; exact lvb
      · have e : (a12 + 80).toNat = a12.toNat + 80 := by lin
        rw [rdF (a12 + 80) (by omega) (by omega) (by unfold LFar; omega) (by unfold LFar; lin) (by omega)]; exact lca
      · have e : (a13 + 80).toNat = a13.toNat + 80 := by lin
        rw [rdF (a13 + 80) (by omega) (by omega) (by unfold LFar; omega) (by unfold LFar; lin) (by omega)]; exact lcb
      · have e : (a8 + 80).toNat = a8.toNat + 80 := by lin
        rw [rdF (a8 + 80) (by omega) (by omega) (by unfold LFar; omega) (by unfold LFar; lin) (by omega)]; exact lw
    have kk : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat + 2 ^ 20 < 2 ^ 64 → a4.toNat + 160 ≤ a.toNat →
        a.toNat + 40 ≤ a7.toNat + 440 ∨ a7.toNat + 448 ≤ a.toNat → key t9 (a + 8) = key s (a + 8) :=
      fun a h0 h1 h2 h3 => by
        have e : (a + 8).toNat = a.toNat + 8 := by lin
        exact key_frame (by omega) fun x x1 x2 => G9 x (by omega) (Or.inl (by unfold LFar; omega)) (by omega)
    have fa' : 165 ≤ s.readU64 (a12 + 80) := by
      have e : (a12 + 80).toNat = a12.toNat + 80 := by lin
      rwa [rdF (a12 + 80) (by omega) (by omega) (by unfold LFar; omega) (by unfold LFar; lin) (by omega)] at fa
    have fb' : key s (a12 + 88 + 32) = key s (a0 + 8) := by
      have e : (a12 + 88 + 32).toNat = a12.toNat + 120 := by lin
      have e0 : (a0 + 8).toNat = a0.toNat + 8 := by lin
      rwa [key_frame (p := a12 + 88 + 32) (by omega) fun x x1 x2 => G9 x (by omega) (Or.inl (by unfold LFar; omega))
          (by omega),
        key_frame (p := a0 + 8) (by omega) fun x x1 x2 => G9 x (by omega) (Or.inl (by unfold LFar; omega))
          (by omega)] at fb
    refine ⟨fa', fb', fun P hT hT22 hPm => ?_⟩
    obtain ⟨net, leg, fee, cr, bb, tr, B, hl⟩ := curveBuyL_ok (s0 := t9) (StackOnly.refl t9) (by omega) (by omega) hLT
      (by simp only [Launch.trade]; rw [kk a10 (by omega) (by omega) (by omega) (by omega)]; exact kT)
      (by simp only [Launch.trade]; rw [kk a11 (by omega) (by omega) (by omega) (by omega)]; exact k22)
      (by rw [hd9]; exact hT) (by rw [hd9]; exact hT22) hPm hb1
    have E1 : Ends t9 s1 (event 2 1 (net + fee) r fee) := Logs.ends' (logs_curveBuy _ _ _ _) hb1 hl
    rw [← hs', show t6.slot = s.slot from o6.slot]
    have sp9' : t9.stackSp.toNat ≤ s.stackSp.toNat := by omega
    have MDs : LaunchMetadata s s1 a1 ixPtr := by
      refine MD9.congr (by omega) (by rw [r9, len3]; exact hN2) fun x h1 h2 => ?_
      have nm : ∀ a b : Ptr, a1.toNat + 10336 ≤ a.toNat → a.toNat ≤ a13.toNat → a1.toNat + 10336 ≤ b.toNat →
          b.toNat ≤ a13.toNat → ¬ MayAt t9.mem a b x := fun a b ha ha' hb hb' hm => by
        unfold MayAt In at hm
        simp only [UInt64.toNat_add, UInt64.reduceToNat] at hm
        rcases hm with h | h | ⟨-, h | h⟩ | h | h <;> omega
      have ne : x ≠ a2 + 88 + 257 := fun e => by
        have := congrArg UInt64.toNat e; simp only [UInt64.toNat_add, UInt64.reduceToNat] at this; omega
      exact B.frame x (by omega) (nm _ _ (by simp only [Launch.trade]; omega) (by simp only [Launch.trade]; omega)
        (by simp only [Launch.trade]; omega) (by simp only [Launch.trade]; omega))
        (nm _ _ (by simp only [Launch.trade]; omega) (by simp only [Launch.trade]; omega)
        (by simp only [Launch.trade]; omega) (by simp only [Launch.trade]; omega))
        (by simp only [Launch.trade]; lin) (by simp only [Launch.trade]; lin) (by simp only [Launch.trade]; lin)
        (by simp only [Launch.trade]; lin) (by simp only [Launch.trade]; lin) (by simp only [Launch.trade]; lin)
        (by simp only [Launch.trade]; lin) (by simp only [Launch.trade]; exact ne)
    exact ⟨r, net, leg, fee, cr, bb, tr, B.logs, of_decide_eq_true hc, MDs,
      (Ends.of_only o9 E1).then_log 1 s.slot r 0 0⟩

/-- `LaunchLayout` of the walk from the input's first account, the instruction data after the fourteenth, from the
fourteen being no duplicates alone. -/
theorem launchLayout_nd {s : SvmState} (hP' : Spec.InputLaidOut s) (hsp : s.stackSp = 0x200001000)
    (hn' : (nAcc s).toNat = 14)
    (nd : ∀ a ∈ [(walkLaunch s 0x400000008).creator, (walkLaunch s 0x400000008).mint,
      (walkLaunch s 0x400000008).pool, (walkLaunch s 0x400000008).auth, (walkLaunch s 0x400000008).vaultA,
      (walkLaunch s 0x400000008).vaultB, (walkLaunch s 0x400000008).lpMint, (walkLaunch s 0x400000008).cfg,
      (walkLaunch s 0x400000008).wsolMint, (walkLaunch s 0x400000008).sysProg,
      (walkLaunch s 0x400000008).tokenProg, (walkLaunch s 0x400000008).tok22,
      (walkLaunch s 0x400000008).creatorA, (walkLaunch s 0x400000008).creatorB], s.readU8 a = 0xFF) :
    LaunchLayout s (ixAt s + 8) (walkLaunch s 0x400000008) := by
  simp only [walkLaunch, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at nd
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13⟩ := nd
  have g := fun i (hi : i < 14) (hd : s.readU8 (acc s i) = 0xFF) =>
    acc_spaced hP' (i := i) (j := i + 1) (by omega) (by omega) hd
  have r0 := acc_inRegion hP' (k := 0) (by omega)
  have r13 := acc_inRegion hP' (k := 13) (by omega)
  have r14 := acc_inRegion hP' (k := 14) (by omega)
  have len := fun k (hk : k < 14) (hd : s.readU8 (acc s k) = 0xFF) =>
    (hP'.2 k (by unfold nAcc at hn'; omega)).2 (by unfold nAcc at hn'; omega) hd
  have gap := (acc_next hP' (k := 1) (by omega)).2 d1
  have g13 : (acc s 13).toNat + 10336 ≤ (acc s 14).toNat := g 13 (by omega) d13
  unfold Spec.InRegion at r0 r13 r14
  have ix8 : (ixAt s + 8).toNat = (acc s 14).toNat + 8 := by
    unfold ixAt; rw [hn', UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  exact ⟨by rw [hsp]; simp; exact Nat.le_trans (by decide) r0.1, g 0 (by omega) d0, gap, g 2 (by omega) d2,
    g 3 (by omega) d3, g 4 (by omega) d4, g 5 (by omega) d5, g 6 (by omega) d6, g 7 (by omega) d7,
    g 8 (by omega) d8, g 9 (by omega) d9, g 10 (by omega) d10, g 11 (by omega) d11, g 12 (by omega) d12, r13.2,
    by show (acc s 13).toNat + 10336 ≤ (ixAt s + 8).toNat; rw [ix8]; omega,
    by show (ixAt s + 8).toNat + 2 ^ 20 < 2 ^ 64; rw [ix8]; omega,
    UInt64.le_iff_toNat_le.mpr (by have := len 4 (by omega) d4; simp only [UInt64.reduceToNat]; exact this),
    UInt64.le_iff_toNat_le.mpr (by have := len 5 (by omega) d5; simp only [UInt64.reduceToNat]; exact this),
    UInt64.le_iff_toNat_le.mpr (by have := len 12 (by omega) d12; simp only [UInt64.reduceToNat]; exact this),
    UInt64.le_iff_toNat_le.mpr (by have := len 13 (by omega) d13; simp only [UInt64.reduceToNat]; exact this),
    len 8 (by omega) d8⟩

/-- The entrypoint: every successful run whose instruction is Launch (byte 4), on an input the runtime laid out,
from the loader's stack, with the System program allocating as specified and Token-2022 as specified for the calls
the launch itself makes; the creator buy's transfer contracts and the mint policy are premises inside `LaunchDone`.
The accounts are the walk's first fourteen (`walkLaunch s 0x400000008`); the instruction data at `ixAt s + 8`. -/
theorem entrypoint_launch {s s' : SvmState} {u : Unit}
    (h : Launchpad.entrypoint 0x400000000 s = .ok u s') (hop : opOf s = 4)
    (hP : Spec.InputLaidOut s) (hsp : s.stackSp = 0x200001000)
    (hA0 : AllocateZeroSpec s.cpiHandler)
    (hMI : MetadataInitSpec s.cpiHandler token2022Key) (hMU : MetadataUpdateSpec s.cpiHandler token2022Key)
    (hMT : MintToSpec s.cpiHandler token2022Key) (hRv : RevokeSpec s.cpiHandler token2022Key) :
    nAcc s = 14 ∧ LaunchDone s s' (walkLaunch s 0x400000008) (progIdOf s) (ixAt s + 8) (s.readU64 (ixAt s)) := by
  have hP' := hP
  entry_intro h hop s hlen hn
  have hn' : (nAcc s).toNat = 14 := by unfold nAcc; rw [hn]; rfl
  exact ⟨hn, launch_ok (by rw [hsp]; decide) (launchLayout_nd hP' hsp hn') hA0 hMI hMU hMT hRv h⟩

end LaunchpadProofs
