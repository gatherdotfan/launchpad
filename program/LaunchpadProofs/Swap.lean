import LaunchpadProofs.Sell
import LaunchpadProofs.AmmMath

set_option launchpad.aomega true

/-!
# Swap, whole (Layer 2)

`swap_ok`: a successful Swap on a graduated pool was given the eleven accounts the pool records (its token
program for side A SPL Token or Token-2022, for side B SPL Token), signed by the user, with an amount in (more
than 0) and a direction byte (0 or 1). SOL in (1): the fee is taken from the SOL first (`feeSplit`), the rest
swapped (lean-amm's `swapStep`); the user's wSOL paid the whole amount into the SOL vault and the token vault
paid what the swap gives. SOL out (0): the tokens are swapped, the fee taken from the SOL that comes out, the
user got the rest (at least their minimum). Either way the reserves become the swap's, the four ledgers and
the volume rose by exactly the fee's shares and the SOL leg, nothing else above the stack changed, and the
pool's authority, the vaults', is the address `["auth", pool, bump]` derives unless it signed.
-/

namespace LaunchpadProofs

open LeanSVM LeanSVM.CPI Kit Launchpad LeanAmm

set_option linter.unusedSimpArgs false

theorem swapStep_stack {rIn rOut amt minOut : UInt64} {lp : UInt16} {r : UInt64 × UInt64 × UInt64}
    {s s' : SvmState} (hsp : 16 ≤ s.stackSp.toNat) (h : swapStep rIn rOut amt minOut lp s = .ok r s') :
    StackOnly s s' ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 16 := by
  unfold swapStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h; obtain ⟨-, rfl⟩ := require_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1; obtain ⟨-, rfl⟩ := require_ok h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨o3, l3⟩ := mulDiv64_stack (by omega) h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3; obtain ⟨-, -, rfl⟩ := Kit.checkedAdd64_ok h4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨o5, l5⟩ := mulDiv64_stack (by have := o3.2.1; omega) h5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok k5; obtain ⟨-, rfl⟩ := require_ok h6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok k6; obtain ⟨-, -, rfl⟩ := Kit.checkedAdd64_ok h7
  obtain ⟨-, rfl⟩ := pure_ok k7
  exact ⟨o3.trans o5, by omega⟩

/-- What lean-amm's `swapStep_ok` says the swap computed. -/
def SwapMath (resIn resOut amountIn minOut : UInt64) (fee : UInt16) (out newIn newOut : UInt64) : Prop :=
  out.toNat = Math.swapOut resIn.toNat resOut.toNat amountIn.toNat fee.toNat ∧
  newIn.toNat = resIn.toNat + amountIn.toNat ∧
  newOut.toNat = resOut.toNat - out.toNat ∧
  newIn.toNat * newOut.toNat ≥ resIn.toNat * resOut.toNat ∧
  0 < newOut.toNat ∧ minOut.toNat ≤ out.toNat ∧
  0 < resIn.toNat ∧ 0 < resOut.toNat ∧ fee.toNat ≤ 1000 ∧ 0 < out.toNat

set_option maxHeartbeats 4000000 in
/-- The tail of a swap: the two reserves written, the four ledgers, the volume, the event; nothing else. -/
theorem ammTail_ok {d nA nB f c b tr v l1 l2 l3 : UInt64} {t s' : SvmState} {u : Unit}
    (hd : d.toNat + 400 < 2 ^ 64)
    (h : (do
      storeU64 d 208 nA
      storeU64 d 216 nB
      addLedgers d f c b tr
      addAt d offVolume v
      log64 2 l1 l2 l3 f : SolanaM Unit) t = .ok u s') :
    s'.readU64 (d + 208) = nA ∧ s'.readU64 (d + 216) = nB ∧
    (s'.readU64 (d + 336)).toNat = (t.readU64 (d + 336)).toNat + c.toNat ∧
    (s'.readU64 (d + 344)).toNat = (t.readU64 (d + 344)).toNat + b.toNat ∧
    (s'.readU64 (d + 352)).toNat = (t.readU64 (d + 352)).toNat + tr.toNat ∧
    (s'.readU64 (d + 368)).toNat = (t.readU64 (d + 368)).toNat + f.toNat ∧
    (s'.readU64 (d + 360)).toNat = (t.readU64 (d + 360)).toNat + v.toNat ∧
    s'.stackSp = t.stackSp ∧ s'.cpiHandler = t.cpiHandler ∧
    ∀ x, Outside x (d + 208) → Outside x (d + 216) → Outside x (d + 336) → Outside x (d + 344) →
      Outside x (d + 352) → Outside x (d + 360) → Outside x (d + 368) → s'.mem x = t.mem x := by
  unfold storeU64 addLedgers log64 at h
  obtain ⟨_, t1, h1, k1⟩ := bind_ok h; simp only [store64_run, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  obtain ⟨_, t3, h3, k3⟩ := bind_ok k1; simp only [store64_run, SvmStep.ok.injEq] at h3; obtain ⟨-, rfl⟩ := h3
  obtain ⟨_, t4, h4, k4⟩ := bind_ok k3
  obtain ⟨_, t5, h5, h4⟩ := bind_ok h4; obtain ⟨w5, hw5, o5, rfl⟩ := addAt_ok' h5
  obtain ⟨_, t6, h6, h4⟩ := bind_ok h4; obtain ⟨w6, hw6, o6, rfl⟩ := addAt_ok' h6
  obtain ⟨_, t7, h7, h4⟩ := bind_ok h4; obtain ⟨w7, hw7, o7, rfl⟩ := addAt_ok' h7
  obtain ⟨w8, hw8, o8, rfl⟩ := addAt_ok' h4
  obtain ⟨_, t9, h9, k9⟩ := bind_ok k4; obtain ⟨w9, hw9, o9, rfl⟩ := addAt_ok' h9
  simp only [log64_run, SvmStep.ok.injEq] at k9; obtain ⟨-, rfl⟩ := k9
  simp only [offCreatorOwed, offBuybackOwed, offTreasuryOwed, offFees, offVolume] at *
  have a0 : (d + 208).toNat = d.toNat + 208 := by addr_lin
  have a1 : (d + 216).toNat = d.toNat + 216 := by addr_lin
  have a2 : (d + 336).toNat = d.toNat + 336 := by addr_lin
  have a3 : (d + 344).toNat = d.toNat + 344 := by addr_lin
  have a4 : (d + 352).toNat = d.toNat + 352 := by addr_lin
  have a5 : (d + 368).toNat = d.toNat + 368 := by addr_lin
  have a6 : (d + 360).toNat = d.toNat + 360 := by addr_lin
  generalize d + 208 = q0 at *
  generalize d + 216 = q1 at *
  generalize d + 336 = q2 at *
  generalize d + 344 = q3 at *
  generalize d + 352 = q4 at *
  generalize d + 368 = q5 at *
  generalize d + 360 = q6 at *
  simp only [logs_readU64, logs_mem, logs_stackSp, logs_cpiHandler]
  simp only [stackSp_writeU64, cpiHandler_writeU64]
  simp (disch := omega) only [rd_same, rd_apart] at hw5 hw6 hw7 hw8 hw9
  subst hw5 hw6 hw7 hw8 hw9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := omega) only [rd_same, rd_apart]
  · simp (disch := omega) only [rd_same, rd_apart]
  · simp (disch := omega) only [rd_same, rd_apart]; rw [UInt64.toNat_add]; omega
  · simp (disch := omega) only [rd_same, rd_apart]; rw [UInt64.toNat_add]; omega
  · simp (disch := omega) only [rd_same, rd_apart]; rw [UInt64.toNat_add]; omega
  · simp (disch := omega) only [rd_same, rd_apart]; rw [UInt64.toNat_add]; omega
  · simp (disch := omega) only [rd_same, rd_apart]; rw [UInt64.toNat_add]; omega
  · trivial
  · trivial
  · intro x h0 h1 h2 h3 h4 h5 h6
    simp (disch := first | assumption | omega) only [mem_apart]

/-- The pool's record after a swap and what moved, common to both directions: the reserves are `nA` and `nB`,
the ledgers rose by the fee's three shares and the fee, the volume by `v`; and nothing else above the stack
changed but those words and what the two transfers (`src1` to `dst1`, then `src2` to `dst2`) may change
(`MayAt`). -/
structure PoolMoved (s s' : SvmState) (t : Trade) (src1 dst1 src2 dst2 : Ptr) (nA nB fee cr bb tr v : UInt64) :
    Prop where
  resA : s'.readU64 (t.pool + 88 + 208) = nA
  resB : s'.readU64 (t.pool + 88 + 216) = nB
  creatorOwed : (s'.readU64 (t.pool + 88 + 336)).toNat = (s.readU64 (t.pool + 88 + 336)).toNat + cr.toNat
  buybackOwed : (s'.readU64 (t.pool + 88 + 344)).toNat = (s.readU64 (t.pool + 88 + 344)).toNat + bb.toNat
  treasuryOwed : (s'.readU64 (t.pool + 88 + 352)).toNat = (s.readU64 (t.pool + 88 + 352)).toNat + tr.toNat
  fees : (s'.readU64 (t.pool + 88 + 368)).toNat = (s.readU64 (t.pool + 88 + 368)).toNat + fee.toNat
  volume : (s'.readU64 (t.pool + 88 + 360)).toNat = (s.readU64 (t.pool + 88 + 360)).toNat + v.toNat
  frame : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → ¬ MayAt s.mem src1 dst1 x → ¬ MayAt s.mem src2 dst2 x →
    Outside x (t.pool + 88 + 208) → Outside x (t.pool + 88 + 216) → Outside x (t.pool + 88 + 336) →
    Outside x (t.pool + 88 + 344) → Outside x (t.pool + 88 + 352) → Outside x (t.pool + 88 + 360) →
    Outside x (t.pool + 88 + 368) → s'.mem x = s.mem x
  signer : ∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
    ¬ cs (bytesAt s.mem (t.auth + 8) 32) →
    createProgramAddress [tagBytes tagAuth, bytesAt s.mem (t.pool + 8) 32, ⟨#[s.readU8 (t.pool + 88 + 8)]⟩] pid =
      some (bytesAt s.mem (t.auth + 8) 32)

/-- SOL in: the fee from the SOL (`feeSplit` of `amt`, less than it), the rest swapped for tokens (`swapStep`
from side B to side A); the user's wSOL paid `amt` into the SOL vault, the token vault paid `out` to the user. -/
structure SwapInDone (s s' : SvmState) (t : Trade) (A B amt minOut feeBps creatorBps : UInt64) (lp : UInt16)
    (dec : UInt8) (fee cr bb tr out nB nA : UInt64) : Prop where
  split : SplitMath amt feeBps creatorBps fee cr bb tr
  feeLt : fee.toNat < amt.toNat
  step : SwapMath B A (amt - fee) minOut lp out nB nA
  userPaid : (s'.readU64 (t.userB + 152)).toNat + amt.toNat = (s.readU64 (t.userB + 152)).toNat
  vaultGot : (s'.readU64 (t.vaultB + 152)).toNat = (s.readU64 (t.vaultB + 152)).toNat + amt.toNat
  vaultPaid : (s'.readU64 (t.vaultA + 152)).toNat + out.toNat = (s.readU64 (t.vaultA + 152)).toNat
  userGot : (s'.readU64 (t.userA + 152)).toNat = (s.readU64 (t.userA + 152)).toNat + out.toNat
  /-- What the token programs checked: the user's wSOL account and the SOL vault are of the wSOL mint, and the
  signing user may move `amt` from the account; the token vault and the user's account are of side A's mint, with
  the decimals the pool records. -/
  paidChecked : XferChecked s t.userB t.wsolMint t.vaultB t.user amt wsolDecimals
  gotChecked : XferMint s t.vaultA t.mint t.userA dec
  /-- If the accounts paying are native (wrapped SOL), lamports moved with the balances. -/
  lamportsB : NativeAcct s.mem (t.userB + 88) →
    (s'.readU64 (t.userB + 72)).toNat + amt.toNat = (s.readU64 (t.userB + 72)).toNat ∧
    (s'.readU64 (t.vaultB + 72)).toNat = (s.readU64 (t.vaultB + 72)).toNat + amt.toNat
  lamportsA : NativeAcct s.mem (t.vaultA + 88) →
    (s'.readU64 (t.vaultA + 72)).toNat + out.toNat = (s.readU64 (t.vaultA + 72)).toNat ∧
    (s'.readU64 (t.userA + 72)).toNat = (s.readU64 (t.userA + 72)).toNat + out.toNat
  pool : PoolMoved s s' t t.userB t.vaultB t.vaultA t.userA nA nB fee cr bb tr amt
  /-- Only memory and the stack pointer changed (the CPI handler, the clock and the epoch are as they were), and
  the event `2 1 amt out fee` was appended to the logs. -/
  ends : Ends s s' (event 2 1 amt out fee)
  /-- The stack pointer fell, by at most the arithmetic's and two transfers' frames. -/
  stack : s.stackSp.toNat ≤ s'.stackSp.toNat + 1200 ∧ s'.stackSp.toNat ≤ s.stackSp.toNat

/-- SOL out: the tokens swapped for SOL (`swapStep` from side A to side B, `gross`), the fee from that SOL
(`feeSplit` of `gross`, less than it), the user got the rest, at least `minOut`; the user's token account paid
`amt` into the token vault, the SOL vault paid `gross - fee` to the user. -/
structure SwapOutDone (s s' : SvmState) (t : Trade) (A B amt minOut feeBps creatorBps : UInt64) (lp : UInt16)
    (dec : UInt8) (gross nA nB fee cr bb tr : UInt64) : Prop where
  step : SwapMath A B amt 0 lp gross nA nB
  split : SplitMath gross feeBps creatorBps fee cr bb tr
  feeLt : fee.toNat < gross.toNat
  minOk : minOut.toNat ≤ gross.toNat - fee.toNat
  userPaid : (s'.readU64 (t.userA + 152)).toNat + amt.toNat = (s.readU64 (t.userA + 152)).toNat
  vaultGot : (s'.readU64 (t.vaultA + 152)).toNat = (s.readU64 (t.vaultA + 152)).toNat + amt.toNat
  vaultPaid : (s'.readU64 (t.vaultB + 152)).toNat + (gross - fee).toNat = (s.readU64 (t.vaultB + 152)).toNat
  userGot : (s'.readU64 (t.userB + 152)).toNat = (s.readU64 (t.userB + 152)).toNat + (gross - fee).toNat
  /-- What the token programs checked: the user's account and the token vault are of side A's mint, with the
  decimals the pool records, and the signing user may move `amt` from the account; the SOL vault and the user's
  wSOL account are of the wSOL mint. -/
  paidChecked : XferChecked s t.userA t.mint t.vaultA t.user amt dec
  gotChecked : XferMint s t.vaultB t.wsolMint t.userB wsolDecimals
  /-- If the accounts paying are native (wrapped SOL), lamports moved with the balances. -/
  lamportsA : NativeAcct s.mem (t.userA + 88) →
    (s'.readU64 (t.userA + 72)).toNat + amt.toNat = (s.readU64 (t.userA + 72)).toNat ∧
    (s'.readU64 (t.vaultA + 72)).toNat = (s.readU64 (t.vaultA + 72)).toNat + amt.toNat
  lamportsB : NativeAcct s.mem (t.vaultB + 88) →
    (s'.readU64 (t.vaultB + 72)).toNat + (gross - fee).toNat = (s.readU64 (t.vaultB + 72)).toNat ∧
    (s'.readU64 (t.userB + 72)).toNat = (s.readU64 (t.userB + 72)).toNat + (gross - fee).toNat
  pool : PoolMoved s s' t t.userA t.vaultA t.vaultB t.userB nA nB fee cr bb tr gross
  /-- Only memory and the stack pointer changed (the CPI handler, the clock and the epoch are as they were), and
  the event `2 0 gross amt fee` was appended to the logs. -/
  ends : Ends s s' (event 2 0 gross amt fee)
  /-- The stack pointer fell, by at most the arithmetic's and two transfers' frames. -/
  stack : s.stackSp.toNat ≤ s'.stackSp.toNat + 1200 ∧ s'.stackSp.toNat ≤ s.stackSp.toNat

/-- The address facts a trade's proof uses, from its layout. -/
structure TradeAddrs (s : SvmState) (t : Trade) : Prop where
  P8 : (t.pool + 8).toNat = t.pool.toNat + 8
  Pw : ∀ c : UInt64, c.toNat ≤ 400 → (t.pool + 88 + c).toNat = t.pool.toNat + 88 + c.toNat
  Au8 : (t.auth + 8).toNat = t.auth.toNat + 8
  M80 : (t.mint + 80).toNat = t.mint.toNat + 80
  M88 : (t.mint + 88).toNat = t.mint.toNat + 88
  K22 : (t.tok22 + 8).toNat = t.tok22.toNat + 8
  KT : (t.tokenProg + 8).toNat = t.tokenProg.toNat + 8
  VA80 : (t.vaultA + 80).toNat = t.vaultA.toNat + 80
  VB80 : (t.vaultB + 80).toNat = t.vaultB.toNat + 80
  UA80 : (t.userA + 80).toNat = t.userA.toNat + 80
  UB80 : (t.userB + 80).toNat = t.userB.toNat + 80
  VA : (t.vaultA + 152).toNat = t.vaultA.toNat + 152
  VB : (t.vaultB + 152).toNat = t.vaultB.toNat + 152
  UA : (t.userA + 152).toNat = t.userA.toNat + 152
  UB : (t.userB + 152).toNat = t.userB.toNat + 152

theorem tradeAddrs {s : SvmState} {t : Trade} (L : TradeLayout s t) : TradeAddrs s t := by
  obtain ⟨-, hab, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, htop, -, -, -, -, -⟩ := L
  have P88 : (t.pool + 88).toNat = t.pool.toNat + 88 := by lin
  exact ⟨by lin, fun c hc => by rw [UInt64.toNat_add, P88]; omega, by lin, by lin, by lin, by lin, by lin,
    by lin, by lin, by lin, by lin, by lin, by lin, by lin, by lin⟩

set_option maxHeartbeats 40000000 in
theorem swapIn_ok {t : Trade} {A B amt minOut feeBps creatorBps : UInt64} {lp : UInt16} {dec bump : UInt8}
    {s s' : SvmState} {u : Unit} {Q : ByteArray → Prop}
    (hsp : 1024 ≤ s.stackSp.toNat) (hL : TradeLayout s t)
    (hkB : key s (t.tokenProg + 8) = tokenProgramKey) (hT : TransferSpecAll s.cpiHandler tokenProgramKey)
    (hTQ : TransferSpec Q s.cpiHandler (key s (t.tok22 + 8))) (hQ : MintLocal Q s t.mint)
    (hbump : s.readU8 (t.pool + 88 + 8) = bump)
    (h : (do
      let x ← feeSplit amt feeBps creatorBps
      SolanaM.require (decide (x.fst < amt)) Err.invalidArgument
      let y ← swapStep B A (amt - x.fst) minOut lp
      tokenTransferChecked t.tokenProg t.userB t.wsolMint t.vaultB t.user amt wsolDecimals
      tokenTransferCheckedSigned t.tok22 t.vaultA t.mint t.userA t.auth y.fst dec tagAuth (t.pool + 8) bump
      storeU64 (t.pool + 88) 208 y.2.snd
      storeU64 (t.pool + 88) 216 y.2.fst
      addLedgers (t.pool + 88) x.fst x.2.fst x.2.2.fst x.2.2.snd
      addAt (t.pool + 88) offVolume amt
      log64 2 1 amt y.fst x.fst : SolanaM Unit) s = .ok u s') :
    ∃ fee cr bb tr out nB nA, SwapInDone s s' t A B amt minOut feeBps creatorBps lp dec fee cr bb tr out nB nA := by
  have h0 := h
  obtain ⟨P8, Pw, Au8, M80, M88, K22, KT, VA80, VB80, UA80, UB80, VA, VB, UA, UB⟩ := tradeAddrs hL
  obtain ⟨lmint, hab, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, htop, lva, lvb, lua, lub, lw⟩ := hL
  have hu := t.user.toNat_lt
  have P88 : (t.pool + 88).toNat = t.pool.toNat + 88 := by lin
  have VA7 : (t.vaultA + 72).toNat = t.vaultA.toNat + 72 := by lin
  have VB7 : (t.vaultB + 72).toNat = t.vaultB.toNat + 72 := by lin
  have UA7 : (t.userA + 72).toNat = t.userA.toNat + 72 := by lin
  have UB7 : (t.userB + 72).toNat = t.userB.toNat + 72 := by lin
  have WM80 : (t.wsolMint + 80).toNat = t.wsolMint.toNat + 80 := by lin
  have W8 := Pw 8 (by decide)
  have W208 := Pw 208 (by decide)
  have W216 := Pw 216 (by decide)
  have W336 := Pw 336 (by decide)
  have W344 := Pw 344 (by decide)
  have W352 := Pw 352 (by decide)
  have W360 := Pw 360 (by decide)
  have W368 := Pw 368 (by decide)
  have W400 := Pw 400 (by decide)
  simp only [UInt64.reduceToNat] at W8 W208 W216 W336 W344 W352 W360 W368 W400
  obtain ⟨⟨fee, cr, bb, tr⟩, s2, h2, k2⟩ := bind_ok h
  have S1 : Hold _ := Launchpad.Verify.feeSplit_ok _ _ _ _ _ _ _ _ _ (by omega) h2
  obtain ⟨o2, l2'⟩ := feeSplit_stack (by omega) h2
  have q2 := o2.2.1
  dsimp only at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hlt, e3⟩ := require_ok h3
  subst s3
  obtain ⟨⟨out, nB, nA⟩, s4, h4, k4⟩ := bind_ok k3
  have W1 : Hold _ := LaunchpadProofs.swapStep_ok _ _ _ _ _ _ _ _ _ _ (by omega) h4
  obtain ⟨o4, l4'⟩ := swapStep_stack (by omega) h4
  have q4 := o4.2.1
  dsimp only at k4
  obtain ⟨_, t1, h6, k6⟩ := bind_ok k4
  obtain ⟨_, t2, h7, k7⟩ := bind_ok k6
  have O4 : StackOnly s s4 := o2.trans o4
  have hh4 : s4.cpiHandler = s.cpiHandler := O4.1.handler
  have ab4 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ t.tokenProg.toNat →
      AboveStack s4.stackSp a := fun a h1 h2 => ⟨by omega, by omega⟩
  have hsB : t.userB.toNat + 217 < 2 ^ 64 := by omega
  have hdB : t.vaultB.toNat + 160 < 2 ^ 64 := by omega
  have hsA : t.vaultA.toNat + 217 < 2 ^ 64 := by omega
  have hdA : t.userA.toNat + 160 < 2 ^ 64 := by omega
  have fr4 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s4.mem x = s.mem x := O4.2.2
  have abs0 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ t.tokenProg.toNat →
      AboveStack s.stackSp a := fun a h1 h2 => ⟨by omega, by omega⟩
  -- the user's wSOL to the SOL vault
  obtain ⟨X1, C1⟩ := xfer_plain (P := fun _ => True) (by omega) (ab4 _ (by omega) (by omega))
    (ab4 _ (by omega) (by omega)) (ab4 _ (by omega) (by omega)) (ab4 _ (by omega) (by omega))
    (ab4 _ (by omega) (by omega)) (hh4 ▸ hT)
    (by rw [key_of (by omega) (fun x h1 h2 => O4.2.2 x (by omega))]; exact hkB) (fun e => by have := congrArg UInt64.toNat e; omega)
    ⟨by rw [O4.rd (by omega) (by omega)]; exact lub, by rw [O4.rd (by omega) (by omega)]; exact lvb⟩
    (by rw [O4.rd (by omega) (by omega)]; exact lw) trivial h6
  have q5 := X1.1
  have q6 := X1.2.1
  have hh1 : t1.cpiHandler = s.cpiHandler := X1.2.2.1.trans hh4
  have ab1 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ t.tokenProg.toNat →
      AboveStack t1.stackSp a := fun a h1 h2 => ⟨by omega, by omega⟩
  have m1 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → Clear x 1 t.userB t.vaultB → t1.mem x = s.mem x :=
    fun x h0 hc => (X1.mem1 (by omega) hc hsB hdB).trans (O4.2.2 x h0)
  have lo1 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < t.vaultB.toNat + 72 → t1.mem x = s.mem x :=
    fun x h0 h1 => m1 x h0 (by clr)
  have lenM : t1.readU64 (t.mint + 80) = s.readU64 (t.mint + 80) :=
    rd_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))
  have hQ1 : MintLocal Q t1 t.mint := hQ.move lenM (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))
  -- the token vault to the user, signed for the authority, through side A's token program
  obtain ⟨X2, C2, D⟩ := xfer_signed (P := Q) (K := key s (t.tok22 + 8)) (by omega) (ab1 _ (by omega) (by omega))
    (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega))
    (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega)) (hh1 ▸ hTQ)
    (key_of (by omega) (fun x h1 h2 => m1 x (by omega) (by clr))) (fun e => by have := congrArg UInt64.toNat e; omega)
    ⟨by rw [rd_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))]; exact lva,
     by rw [rd_of (by omega) (fun x h1 h2 => m1 x (by omega) (by clr))]; exact lua⟩
    (by rw [lenM]; exact lmint) hQ1 h7
  have q7 := X2.1
  have q8 := X2.2.1
  have m2 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → Clear x 1 t.userB t.vaultB → Clear x 1 t.vaultA t.userA →
      t2.mem x = s.mem x :=
    fun x h0 c1 c2 => (X2.mem1 (by omega) c2 hsA hdA).trans (m1 x h0 c1)
  have lo2 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < t.vaultA.toNat → t2.mem x = s.mem x :=
    fun x h1 h2 => m2 x h1 (by clr) (by clr)
  have pw2 : ∀ c : UInt64, c.toNat ≤ 400 → t2.readU64 (t.pool + 88 + c) = s.readU64 (t.pool + 88 + c) :=
    fun c hc => rd_of (by rw [Pw c hc]; omega) (fun x h1 h2 => lo2 x (by rw [Pw c hc] at h1; omega)
      (by rw [Pw c hc] at h2; omega))
  have hl : ∃ L, s'.logs = L ++ event 2 1 amt out fee := LastLog.of_run k7
  obtain ⟨T208, T216, T336, T344, T352, T368, T360, Tsp, Th, Tf⟩ := ammTail_ok (d := t.pool + 88) (by omega) k7
  rw [pw2 336 (by decide)] at T336
  rw [pw2 344 (by decide)] at T344
  rw [pw2 352 (by decide)] at T352
  rw [pw2 368 (by decide)] at T368
  rw [pw2 360 (by decide)] at T360
  have hi : ∀ x : UInt64, (t.pool + 88 + 400).toNat ≤ x.toNat → s'.mem x = t2.mem x := fun x hx =>
    Tf x (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega))
  have bal : ∀ a : UInt64, t.vaultA.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → s'.readU64 a = t2.readU64 a :=
    fun a h1 h2 => rd_of h2 (fun x hx1 hx2 => hi x (by omega))
  have f2 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → Clear a 8 t.vaultA t.userA →
      t2.readU64 a = t1.readU64 a := fun a h0 ha hc => X2.rd (by omega) hc ha hsA hdA
  have f1 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → Clear a 8 t.userB t.vaultB →
      t1.readU64 a = s4.readU64 a := fun a h0 ha hc => X1.rd (by omega) hc ha hsB hdB
  have f0 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → s4.readU64 a = s.readU64 a :=
    fun a h0 h1 => O4.rd h0 h1
  obtain ⟨pAB, -, pNB⟩ := paths_congr fr4 (abs0 t.userB (by omega) (by omega)) (abs0 t.user (by omega) (by omega))
    amt
  obtain ⟨-, -, pNA⟩ := paths_congr fr4 (abs0 t.vaultA (by omega) (by omega)) (abs0 t.vaultA (by omega) (by omega)) 0
  obtain ⟨N1, M1⟩ := X1.native (src' := t.vaultA) (by simp only [tokNative]; lin) (by simp only [tokNative]; clr)
    (by simp only [tokNative]; lin) hsB hdB
  have bA : bytesAt t1.mem (t.auth + 8) 32 = bytesAt s.mem (t.auth + 8) 32 :=
    bytes_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))
  have bP : bytesAt t1.mem (t.pool + 8) 32 = bytesAt s.mem (t.pool + 8) 32 :=
    bytes_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))
  obtain ⟨CM1, CA1⟩ := C1
  obtain ⟨CM2, -⟩ := C2
  obtain ⟨-, -, -, x1s, x1d, x1n, -, x1f⟩ := X1
  obtain ⟨-, -, -, x2s, x2d, x2n, -, x2f⟩ := X2
  refine ⟨fee, cr, bb, tr, out, nB, nA, {
    split := S1, feeLt := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hlt), step := W1,
    userPaid := ?_, vaultGot := ?_, vaultPaid := ?_, userGot := ?_, paidChecked := ?_, gotChecked := ?_,
    lamportsB := ?_, lamportsA := ?_,
    pool := ⟨T208, T216, T336, T344, T352, T368, T360, ?_, ?_⟩, ends := Logs.ends' (by logs_one) h0 hl,
    stack := ⟨by rw [Tsp]; omega, by rw [Tsp]; omega⟩ }⟩
  · rw [bal (t.userB + 152) (by omega) (by omega), f2 (t.userB + 152) (by omega) (by omega) (by clr),
      ← f0 (t.userB + 152) (by omega) (by omega)]; exact x1s
  · rw [bal (t.vaultB + 152) (by omega) (by omega), f2 (t.vaultB + 152) (by omega) (by omega) (by clr), x1d,
      f0 (t.vaultB + 152) (by omega) (by omega)]
  · rw [bal (t.vaultA + 152) (by omega) (by omega), ← f0 (t.vaultA + 152) (by omega) (by omega),
      ← f1 (t.vaultA + 152) (by omega) (by omega) (by clr)]; exact x2s
  · rw [bal (t.userA + 152) (by omega) (by omega), x2d, f1 (t.userA + 152) (by omega) (by omega) (by clr),
      f0 (t.userA + 152) (by omega) (by omega)]
  · refine ⟨CM1.back (fun x hx => fr4 x ?_) (by omega) (by omega) (by omega), pAB.mp CA1⟩
    unfold LaunchpadProofs.In at hx; simp only [UInt64.toNat_add, UInt64.reduceToNat] at hx; omega
  · refine CM2.back (fun x hx => ?_) (by omega) (by omega) (by omega)
    unfold LaunchpadProofs.In at hx; simp only [UInt64.toNat_add, UInt64.reduceToNat] at hx
    exact m1 x (by omega) (by clr)
  · intro hn
    obtain ⟨a1, a2⟩ := x1n (pNB.mpr hn)
    refine ⟨?_, ?_⟩
    · rw [bal (t.userB + 72) (by omega) (by omega), f2 (t.userB + 72) (by omega) (by omega) (by clr),
        ← f0 (t.userB + 72) (by omega) (by omega)]; exact a1
    · rw [bal (t.vaultB + 72) (by omega) (by omega), f2 (t.vaultB + 72) (by omega) (by omega) (by clr), a2,
        f0 (t.vaultB + 72) (by omega) (by omega)]
  · intro hn
    obtain ⟨a1, a2⟩ := x2n (N1.mpr (pNA.mpr hn))
    refine ⟨?_, ?_⟩
    · rw [bal (t.vaultA + 72) (by omega) (by omega), ← f0 (t.vaultA + 72) (by omega) (by omega),
        ← f1 (t.vaultA + 72) (by omega) (by omega) (by clr)]; exact a1
    · rw [bal (t.userA + 72) (by omega) (by omega), a2, f1 (t.userA + 72) (by omega) (by omega) (by clr),
        f0 (t.userA + 72) (by omega) (by omega)]
  · intro x hx n1 n2 o5 o6 o7 o8 o9 o10 o11
    rw [Tf x o5 o6 o7 o8 o9 o10 o11]
    have n1' : ¬ MayAt s4.mem t.userB t.vaultB x := by
      rwa [mayAt_congr fr4 (abs0 t.userB (by omega) (by omega)) x]
    have n2' : ¬ MayAt t1.mem t.vaultA t.userA x := by
      rw [M1 t.userA, mayAt_congr fr4 (abs0 t.vaultA (by omega) (by omega)) x]; exact n2
    rw [x2f x (by omega) n2', x1f x (by omega) n1', fr4 x hx]
  · intro cs pid hA hn
    have := D cs pid (hh1 ▸ hA) (by rw [bA]; exact hn)
    rwa [bA, bP, ← hbump] at this

set_option maxHeartbeats 40000000 in
theorem swapOut_ok {t : Trade} {A B amt minOut feeBps creatorBps : UInt64} {lp : UInt16} {dec bump : UInt8}
    {s s' : SvmState} {u : Unit} {Q : ByteArray → Prop}
    (hsp : 1024 ≤ s.stackSp.toNat) (hL : TradeLayout s t)
    (hkB : key s (t.tokenProg + 8) = tokenProgramKey) (hT : TransferSpecAll s.cpiHandler tokenProgramKey)
    (hTQ : TransferSpec Q s.cpiHandler (key s (t.tok22 + 8))) (hQ : MintLocal Q s t.mint)
    (hbump : s.readU8 (t.pool + 88 + 8) = bump)
    (h : (do
      let x ← swapStep A B amt 0 lp
      let y ← feeSplit x.fst feeBps creatorBps
      SolanaM.require (decide (y.fst < x.fst)) Err.invalidArgument
      SolanaM.require (decide (x.fst - y.fst ≥ minOut)) (Err.custom 5)
      tokenTransferChecked t.tok22 t.userA t.mint t.vaultA t.user amt dec
      tokenTransferCheckedSigned t.tokenProg t.vaultB t.wsolMint t.userB t.auth (x.fst - y.fst) wsolDecimals
        tagAuth (t.pool + 8) bump
      storeU64 (t.pool + 88) 208 x.2.fst
      storeU64 (t.pool + 88) 216 x.2.snd
      addLedgers (t.pool + 88) y.fst y.2.fst y.2.2.fst y.2.2.snd
      addAt (t.pool + 88) offVolume x.fst
      log64 2 0 x.fst amt y.fst : SolanaM Unit) s = .ok u s') :
    ∃ gross nA nB fee cr bb tr, SwapOutDone s s' t A B amt minOut feeBps creatorBps lp dec gross nA nB fee cr bb tr := by
  have h0 := h
  obtain ⟨P8, Pw, Au8, M80, M88, K22, KT, VA80, VB80, UA80, UB80, VA, VB, UA, UB⟩ := tradeAddrs hL
  obtain ⟨lmint, hab, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, htop, lva, lvb, lua, lub, lw⟩ := hL
  have hu := t.user.toNat_lt
  have P88 : (t.pool + 88).toNat = t.pool.toNat + 88 := by lin
  have VA7 : (t.vaultA + 72).toNat = t.vaultA.toNat + 72 := by lin
  have VB7 : (t.vaultB + 72).toNat = t.vaultB.toNat + 72 := by lin
  have UA7 : (t.userA + 72).toNat = t.userA.toNat + 72 := by lin
  have UB7 : (t.userB + 72).toNat = t.userB.toNat + 72 := by lin
  have WM80 : (t.wsolMint + 80).toNat = t.wsolMint.toNat + 80 := by lin
  have W8 := Pw 8 (by decide)
  have W208 := Pw 208 (by decide)
  have W216 := Pw 216 (by decide)
  have W336 := Pw 336 (by decide)
  have W344 := Pw 344 (by decide)
  have W352 := Pw 352 (by decide)
  have W360 := Pw 360 (by decide)
  have W368 := Pw 368 (by decide)
  have W400 := Pw 400 (by decide)
  simp only [UInt64.reduceToNat] at W8 W208 W216 W336 W344 W352 W360 W368 W400
  obtain ⟨⟨gross, nA, nB⟩, s2, h2, k2⟩ := bind_ok h
  have W1 : Hold _ := LaunchpadProofs.swapStep_ok _ _ _ _ _ _ _ _ _ _ (by omega) h2
  obtain ⟨o2, l2'⟩ := swapStep_stack (by omega) h2
  have q2 := o2.2.1
  dsimp only at k2
  obtain ⟨⟨fee, cr, bb, tr⟩, s3, h3, k3⟩ := bind_ok k2
  have S1 : Hold _ := Launchpad.Verify.feeSplit_ok _ _ _ _ _ _ _ _ _ (by omega) h3
  obtain ⟨o3, l3'⟩ := feeSplit_stack (by omega) h3
  have q3 := o3.2.1
  dsimp only at k3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hlt, e4⟩ := require_ok h4
  subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨hmin, e5⟩ := require_ok h5
  subst s5
  obtain ⟨_, t1, h6, k6⟩ := bind_ok k5
  obtain ⟨_, t2, h7, k7⟩ := bind_ok k6
  have O3 : StackOnly s s3 := o2.trans o3
  have hh3 : s3.cpiHandler = s.cpiHandler := O3.1.handler
  have ab3 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ t.tokenProg.toNat →
      AboveStack s3.stackSp a := fun a h1 h2 => ⟨by omega, by omega⟩
  have hsA : t.userA.toNat + 217 < 2 ^ 64 := by omega
  have hdA : t.vaultA.toNat + 160 < 2 ^ 64 := by omega
  have hsB : t.vaultB.toNat + 217 < 2 ^ 64 := by omega
  have hdB : t.userB.toNat + 160 < 2 ^ 64 := by omega
  have fr3 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s3.mem x = s.mem x := O3.2.2
  have abs0 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ t.tokenProg.toNat →
      AboveStack s.stackSp a := fun a h1 h2 => ⟨by omega, by omega⟩
  have hQ3 : MintLocal Q s3 t.mint := hQ.move (O3.rd (by omega) (by omega)) (by omega)
    (fun x h1 h2 => O3.2.2 x (by omega))
  -- the user's tokens to the token vault, through side A's token program
  obtain ⟨X1, C1⟩ := xfer_plain (P := Q) (by omega) (ab3 _ (by omega) (by omega)) (ab3 _ (by omega) (by omega))
    (ab3 _ (by omega) (by omega)) (ab3 _ (by omega) (by omega)) (ab3 _ (by omega) (by omega))
    (hh3 ▸ hTQ)
    (key_of (by omega) (fun x h1 h2 => O3.2.2 x (by omega))) (fun e => by have := congrArg UInt64.toNat e; omega)
    ⟨by rw [O3.rd (by omega) (by omega)]; exact lua, by rw [O3.rd (by omega) (by omega)]; exact lva⟩
    (by rw [O3.rd (by omega) (by omega)]; exact lmint) hQ3 h6
  have q5 := X1.1
  have q6 := X1.2.1
  have hh1 : t1.cpiHandler = s.cpiHandler := X1.2.2.1.trans hh3
  have m1 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → Clear x 1 t.userA t.vaultA → t1.mem x = s.mem x :=
    fun x h0 hc => (X1.mem1 (by omega) hc hsA hdA).trans (O3.2.2 x h0)
  have lo1 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < t.vaultA.toNat + 72 → t1.mem x = s.mem x :=
    fun x h0 h1 => m1 x h0 (by clr)
  have ab1 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ t.tokenProg.toNat →
      AboveStack t1.stackSp a := fun a h1 h2 => ⟨by omega, by omega⟩
  -- the SOL vault's wSOL to the user, signed for the authority
  obtain ⟨X2, C2, D⟩ := xfer_signed (P := fun _ => True) (by omega) (ab1 _ (by omega) (by omega))
    (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega))
    (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega)) (hh1 ▸ hT)
    (by rw [key_of (by omega) (fun x h1 h2 => m1 x (by omega) (by clr))]; exact hkB) (fun e => by have := congrArg UInt64.toNat e; omega)
    ⟨by rw [rd_of (by omega) (fun x h1 h2 => m1 x (by omega) (by clr))]; exact lvb,
     by rw [rd_of (by omega) (fun x h1 h2 => m1 x (by omega) (by clr))]; exact lub⟩
    (by rw [rd_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))]; exact lw) trivial h7
  have q7 := X2.1
  have q8 := X2.2.1
  have m2 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → Clear x 1 t.userA t.vaultA → Clear x 1 t.vaultB t.userB →
      t2.mem x = s.mem x :=
    fun x h0 c1 c2 => (X2.mem1 (by omega) c2 hsB hdB).trans (m1 x h0 c1)
  have lo2 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < t.vaultA.toNat → t2.mem x = s.mem x :=
    fun x h1 h2 => m2 x h1 (by clr) (by clr)
  have pw2 : ∀ c : UInt64, c.toNat ≤ 400 → t2.readU64 (t.pool + 88 + c) = s.readU64 (t.pool + 88 + c) :=
    fun c hc => rd_of (by rw [Pw c hc]; omega) (fun x h1 h2 => lo2 x (by rw [Pw c hc] at h1; omega)
      (by rw [Pw c hc] at h2; omega))
  have hl : ∃ L, s'.logs = L ++ event 2 0 gross amt fee := LastLog.of_run k7
  obtain ⟨T208, T216, T336, T344, T352, T368, T360, Tsp, Th, Tf⟩ := ammTail_ok (d := t.pool + 88) (by omega) k7
  rw [pw2 336 (by decide)] at T336
  rw [pw2 344 (by decide)] at T344
  rw [pw2 352 (by decide)] at T352
  rw [pw2 368 (by decide)] at T368
  rw [pw2 360 (by decide)] at T360
  have hi : ∀ x : UInt64, (t.pool + 88 + 400).toNat ≤ x.toNat → s'.mem x = t2.mem x := fun x hx =>
    Tf x (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega))
  have bal : ∀ a : UInt64, t.vaultA.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → s'.readU64 a = t2.readU64 a :=
    fun a h1 h2 => rd_of h2 (fun x hx1 hx2 => hi x (by omega))
  have f2 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → Clear a 8 t.vaultB t.userB →
      t2.readU64 a = t1.readU64 a := fun a h0 ha hc => X2.rd (by omega) hc ha hsB hdB
  have f1 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → Clear a 8 t.userA t.vaultA →
      t1.readU64 a = s3.readU64 a := fun a h0 ha hc => X1.rd (by omega) hc ha hsA hdA
  have f0 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → s3.readU64 a = s.readU64 a :=
    fun a h0 h1 => O3.rd h0 h1
  obtain ⟨pAA, -, pNA⟩ := paths_congr fr3 (abs0 t.userA (by omega) (by omega)) (abs0 t.user (by omega) (by omega))
    amt
  obtain ⟨-, -, pNB⟩ := paths_congr fr3 (abs0 t.vaultB (by omega) (by omega)) (abs0 t.vaultB (by omega) (by omega)) 0
  obtain ⟨N1, M1⟩ := X1.native (src' := t.vaultB) (by simp only [tokNative]; lin) (by simp only [tokNative]; clr)
    (by simp only [tokNative]; lin) hsA hdA
  have bA : bytesAt t1.mem (t.auth + 8) 32 = bytesAt s.mem (t.auth + 8) 32 :=
    bytes_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))
  have bP : bytesAt t1.mem (t.pool + 8) 32 = bytesAt s.mem (t.pool + 8) 32 :=
    bytes_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))
  obtain ⟨CM1, CA1⟩ := C1
  obtain ⟨CM2, -⟩ := C2
  obtain ⟨-, -, -, x1s, x1d, x1n, -, x1f⟩ := X1
  obtain ⟨-, -, -, x2s, x2d, x2n, -, x2f⟩ := X2
  have hlt' := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hlt)
  have hmin' := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hmin)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt (of_decide_eq_true hlt))] at hmin'
  refine ⟨gross, nA, nB, fee, cr, bb, tr, {
    step := W1, split := S1, feeLt := hlt', minOk := hmin',
    userPaid := ?_, vaultGot := ?_, vaultPaid := ?_, userGot := ?_, paidChecked := ?_, gotChecked := ?_,
    lamportsA := ?_, lamportsB := ?_,
    pool := ⟨T208, T216, T336, T344, T352, T368, T360, ?_, ?_⟩, ends := Logs.ends' (by logs_one) h0 hl,
    stack := ⟨by rw [Tsp]; omega, by rw [Tsp]; omega⟩ }⟩
  · rw [bal (t.userA + 152) (by omega) (by omega), f2 (t.userA + 152) (by omega) (by omega) (by clr),
      ← f0 (t.userA + 152) (by omega) (by omega)]; exact x1s
  · rw [bal (t.vaultA + 152) (by omega) (by omega), f2 (t.vaultA + 152) (by omega) (by omega) (by clr), x1d,
      f0 (t.vaultA + 152) (by omega) (by omega)]
  · rw [bal (t.vaultB + 152) (by omega) (by omega), ← f0 (t.vaultB + 152) (by omega) (by omega),
      ← f1 (t.vaultB + 152) (by omega) (by omega) (by clr)]; exact x2s
  · rw [bal (t.userB + 152) (by omega) (by omega), x2d, f1 (t.userB + 152) (by omega) (by omega) (by clr),
      f0 (t.userB + 152) (by omega) (by omega)]
  · refine ⟨CM1.back (fun x hx => fr3 x ?_) (by omega) (by omega) (by omega), pAA.mp CA1⟩
    unfold LaunchpadProofs.In at hx; simp only [UInt64.toNat_add, UInt64.reduceToNat] at hx; omega
  · refine CM2.back (fun x hx => ?_) (by omega) (by omega) (by omega)
    unfold LaunchpadProofs.In at hx; simp only [UInt64.toNat_add, UInt64.reduceToNat] at hx
    exact m1 x (by omega) (by clr)
  · intro hn
    obtain ⟨a1, a2⟩ := x1n (pNA.mpr hn)
    refine ⟨?_, ?_⟩
    · rw [bal (t.userA + 72) (by omega) (by omega), f2 (t.userA + 72) (by omega) (by omega) (by clr),
        ← f0 (t.userA + 72) (by omega) (by omega)]; exact a1
    · rw [bal (t.vaultA + 72) (by omega) (by omega), f2 (t.vaultA + 72) (by omega) (by omega) (by clr), a2,
        f0 (t.vaultA + 72) (by omega) (by omega)]
  · intro hn
    obtain ⟨a1, a2⟩ := x2n (N1.mpr (pNB.mpr hn))
    refine ⟨?_, ?_⟩
    · rw [bal (t.vaultB + 72) (by omega) (by omega), ← f0 (t.vaultB + 72) (by omega) (by omega),
        ← f1 (t.vaultB + 72) (by omega) (by omega) (by clr)]; exact a1
    · rw [bal (t.userB + 72) (by omega) (by omega), a2, f1 (t.userB + 72) (by omega) (by omega) (by clr),
        f0 (t.userB + 72) (by omega) (by omega)]
  · intro x hx n1 n2 o5 o6 o7 o8 o9 o10 o11
    rw [Tf x o5 o6 o7 o8 o9 o10 o11]
    have n1' : ¬ MayAt s3.mem t.userA t.vaultA x := by
      rwa [mayAt_congr fr3 (abs0 t.userA (by omega) (by omega)) x]
    have n2' : ¬ MayAt t1.mem t.vaultB t.userB x := by
      rw [M1 t.userB, mayAt_congr fr3 (abs0 t.vaultB (by omega) (by omega)) x]; exact n2
    rw [x2f x (by omega) n2', x1f x (by omega) n1', fr3 x hx]
  · intro cs pid hA hn
    have := D cs pid (hh1 ▸ hA) (by rw [bA]; exact hn)
    rwa [bA, bP, ← hbump] at this


/-- `tokenProgramAt`: the account at `acc` if it is not a duplicate (and SPL Token or Token-2022), else the
account its marker names (`a1` for marker `i1`, `a2` for `i2`). It changes nothing. -/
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

/-- Swap's accounts: a curve trade's walk, except that the last slot (side B's token program, SPL Token) may be
a duplicate of account 9 (side A's token program), which it then is. -/
def walkSwap (s : SvmState) (user : Ptr) : Trade :=
  let t := walkTrade s user
  { t with tokenProg := if s.readU8 t.tokenProg = 0xFF then t.tokenProg else t.tok22 }

/-- What Swap checks of its eleven accounts (in a curve trade's positions: side A's token program where
Token-2022 is, side B's where SPL Token is) and of the pool. The first ten are no duplicates; the eleventh
slot is either a fresh account, which is side B's program, or the duplicate marker 9, and side B's program is
then account 9 (a pool whose two sides are on SPL Token). -/
structure SwapOk (s : SvmState) (progId : Ptr) (t : Trade) : Prop where
  nonDup : ∀ a ∈ [t.user, t.pool, t.auth, t.mint, t.wsolMint, t.vaultA, t.vaultB, t.userA, t.userB, t.tok22],
    s.readU8 a = 0xFF
  slotB : (s.readU8 (Spec.nextAcc s t.tok22) = 0xFF ∧ t.tokenProg = Spec.nextAcc s t.tok22) ∨
    (s.readU8 (Spec.nextAcc s t.tok22) = 9 ∧ t.tokenProg = t.tok22)
  signed : s.readU8 (t.user + 1) ≠ 0
  progA : key s (t.tok22 + 8) = tokenProgramKey ∨ key s (t.tok22 + 8) = token2022Key
  progB : key s (t.tokenProg + 8) = tokenProgramKey
  poolOk : PoolOk s t.pool progId
  authRec : key s (t.pool + 88 + 176) = key s (t.auth + 8)
  mintARec : key s (t.pool + 88 + 16) = key s (t.mint + 8)
  mintBRec : key s (t.pool + 88 + 48) = key s (t.wsolMint + 8)
  vaultARec : key s (t.pool + 88 + 80) = key s (t.vaultA + 8)
  vaultBRec : key s (t.pool + 88 + 112) = key s (t.vaultB + 8)
  amm : s.readU8 (t.pool + 88 + 257) = phaseAmm

/-- Swap's layout, from its first ten accounts' being no duplicates alone. -/
theorem swapLayout {s : SvmState} (hP' : Spec.InputLaidOut s) (hsp : s.stackSp = 0x200001000)
    (hn' : (nAcc s).toNat = 11)
    (nd : ∀ a ∈ [(walkSwap s 0x400000008).user, (walkSwap s 0x400000008).pool,
      (walkSwap s 0x400000008).auth, (walkSwap s 0x400000008).mint, (walkSwap s 0x400000008).wsolMint,
      (walkSwap s 0x400000008).vaultA, (walkSwap s 0x400000008).vaultB, (walkSwap s 0x400000008).userA,
      (walkSwap s 0x400000008).userB, (walkSwap s 0x400000008).tok22], s.readU8 a = 0xFF) :
    TradeLayout s (walkSwap s 0x400000008) := by
  simp only [walkSwap, walkTrade, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at nd
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := nd
  have g := fun i (hi : i < 10) (hd : s.readU8 (acc s i) = 0xFF) =>
    acc_spaced hP' (i := i) (j := i + 1) (by omega) (by omega) hd
  have r0 := acc_inRegion hP' (k := 0) (by omega)
  have r10 := acc_inRegion hP' (k := 10) (by omega)
  have len := fun k (hk : k < 11) (hd : s.readU8 (acc s k) = 0xFF) =>
    (hP'.2 k (by unfold nAcc at hn'; omega)).2 (by unfold nAcc at hn'; omega) hd
  have gap := (acc_next hP' (k := 3) (by omega)).2 d3
  have g9 := g 9 (by omega) d9
  unfold Spec.InRegion at r0 r10
  have hB : (walkSwap s 0x400000008).tok22.toNat ≤ (walkSwap s 0x400000008).tokenProg.toNat ∧
      (walkSwap s 0x400000008).tokenProg.toNat + 2 ^ 24 < 2 ^ 64 := by
    have e : (walkSwap s 0x400000008).tokenProg =
        if s.readU8 (acc s 10) = 0xFF then acc s 10 else acc s 9 := rfl
    have e9 : (walkSwap s 0x400000008).tok22 = acc s 9 := rfl
    have := r10.2
    change _ + 10336 ≤ (acc s 10).toNat at g9
    rw [e, e9]
    split
    · exact ⟨by omega, by omega⟩
    · exact ⟨Nat.le_refl _, by omega⟩
  exact ⟨len 3 (by omega) d3,
    by rw [hsp]; simp; exact Nat.le_trans (by decide) r0.1, g 0 (by omega) d0, g 1 (by omega) d1,
    g 2 (by omega) d2, gap, g 4 (by omega) d4, g 5 (by omega) d5, g 6 (by omega) d6, g 7 (by omega) d7,
    g 8 (by omega) d8, hB.1, hB.2,
    UInt64.le_iff_toNat_le.mpr (by have := len 5 (by omega) d5; simp only [UInt64.reduceToNat]; exact this),
    UInt64.le_iff_toNat_le.mpr (by have := len 6 (by omega) d6; simp only [UInt64.reduceToNat]; exact this),
    UInt64.le_iff_toNat_le.mpr (by have := len 7 (by omega) d7; simp only [UInt64.reduceToNat]; exact this),
    UInt64.le_iff_toNat_le.mpr (by have := len 8 (by omega) d8; simp only [UInt64.reduceToNat]; exact this),
    len 4 (by omega) d4⟩

set_option maxHeartbeats 4000000 in
/-- Swap: the amount in (more than 0) at byte 2, the minimum out at 10, the direction at 1 (0 or 1); the checks
`SwapOk`; and the swap is `SwapInDone` (direction 1) or `SwapOutDone` (direction 0), with the pool's reserves,
fee and fee shares as they were. A Token-2022 side A is assumed to behave as specified for the mints with `P`. -/
theorem swap_ok {a0 progId ixPtr ixLen : Ptr} {s s' : SvmState} {u : Unit} {P : ByteArray → Prop}
    (hsp : 1200 ≤ s.stackSp.toNat)
    (hL : (∀ a ∈ [(walkSwap s a0).user, (walkSwap s a0).pool, (walkSwap s a0).auth, (walkSwap s a0).mint,
      (walkSwap s a0).wsolMint, (walkSwap s a0).vaultA, (walkSwap s a0).vaultB, (walkSwap s a0).userA,
      (walkSwap s a0).userB, (walkSwap s a0).tok22], s.readU8 a = 0xFF) →
      TradeLayout s (walkSwap s a0))
    (hT : TransferSpecAll s.cpiHandler tokenProgramKey)
    (hT22 : TransferSpec P s.cpiHandler token2022Key) (hP : MintLocal P s (walkSwap s a0).mint)
    (h : Launchpad.swap a0 progId ixPtr ixLen s = .ok u s') :
    18 ≤ ixLen ∧ SwapOk s progId (walkSwap s a0) ∧ 0 < s.readU64 (ixPtr + 2) ∧
    ((s.readU8 (ixPtr + 1) = 1 ∧ ∃ fee cr bb tr out nB nA, SwapInDone s s' (walkSwap s a0)
        (s.readU64 ((walkSwap s a0).pool + 88 + 208)) (s.readU64 ((walkSwap s a0).pool + 88 + 216))
        (s.readU64 (ixPtr + 2)) (s.readU64 (ixPtr + 10))
        ((s.readU16 ((walkSwap s a0).pool + 88 + 270)).toUInt64 +
          (s.readU16 ((walkSwap s a0).pool + 88 + 272)).toUInt64)
        (s.readU16 ((walkSwap s a0).pool + 88 + 272)).toUInt64 (s.readU16 ((walkSwap s a0).pool + 88 + 12))
        (s.readU8 ((walkSwap s a0).pool + 88 + 9)) fee cr bb tr out nB nA) ∨
     (s.readU8 (ixPtr + 1) = 0 ∧ ∃ gross nA nB fee cr bb tr, SwapOutDone s s' (walkSwap s a0)
        (s.readU64 ((walkSwap s a0).pool + 88 + 208)) (s.readU64 ((walkSwap s a0).pool + 88 + 216))
        (s.readU64 (ixPtr + 2)) (s.readU64 (ixPtr + 10))
        ((s.readU16 ((walkSwap s a0).pool + 88 + 270)).toUInt64 +
          (s.readU16 ((walkSwap s a0).pool + 88 + 272)).toUInt64)
        (s.readU16 ((walkSwap s a0).pool + 88 + 272)).toUInt64 (s.readU16 ((walkSwap s a0).pool + 88 + 12))
        (s.readU8 ((walkSwap s a0).pool + 88 + 9)) gross nA nB fee cr bb tr)) := by
  unfold Launchpad.swap nextDistinct AccountView.requireNonDup Launchpad.checkPool checkTokenOr2022Prog
    checkTokenProg requireRecorded AccountView.isWritable AccountView.isSigner AccountView.ownerPtr
    AccountView.dataLen AccountView.dataPtr AccountView.keyPtr loadU64 loadU8 loadU16 at h
  run_simp at h
  simp only [ite_err_ok, ABI.nonDupMarker, Launchpad.offMagic, Launchpad.offAuth,
    Launchpad.offMintA, Launchpad.offMintB, Launchpad.offVaultA, Launchpad.offVaultB, UInt64.add_zero,
    Bool.and_eq_true, Bool.or_eq_true, offPhase, phaseAmm, Launchpad.offResA, Launchpad.offResB, Launchpad.offDecA,
    Launchpad.offFee, offAmmCreator, offAmmProtocol, Launchpad.offBump] at h
  obtain ⟨hlen, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, h⟩ := h
  obtain ⟨r, s1, h1, k⟩ := bind_ok h
  obtain ⟨e1, hr⟩ := tokenProgramAt_ok h1
  subst s1
  have ew : walkTrade s a0 = ⟨a0, (Spec.nextAcc s a0), (Spec.nextAcc s (Spec.nextAcc s a0)), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))))⟩ := rfl
  have er : r = (walkSwap s a0).tokenProg := by
    simp only [walkSwap, ew]
    rcases hr with ⟨m, rfl, -⟩ | ⟨m, -, rfl⟩ | ⟨m, -, -, rfl⟩
    · rw [if_pos m]
    · rw [if_neg m]
    · rw [if_neg m]
  have slot : (s.readU8 (Spec.nextAcc s (walkSwap s a0).tok22) = 0xFF ∧
        (walkSwap s a0).tokenProg = Spec.nextAcc s (walkSwap s a0).tok22) ∨
      (s.readU8 (Spec.nextAcc s (walkSwap s a0).tok22) = 9 ∧ (walkSwap s a0).tokenProg = (walkSwap s a0).tok22) := by
    simp only [walkSwap, ew]
    rcases hr with ⟨m, -, -⟩ | ⟨m, m9, -⟩ | ⟨m, -, m9, -⟩
    · exact Or.inl ⟨m, if_pos m⟩
    · exact Or.inr ⟨m9, if_neg m⟩
    · exact Or.inr ⟨m9, if_neg m⟩
  subst er
  run_simp at k
  simp only [ite_err_ok, ABI.nonDupMarker, Launchpad.offMagic, Launchpad.offAuth,
    Launchpad.offMintA, Launchpad.offMintB, Launchpad.offVaultA, Launchpad.offVaultB, UInt64.add_zero,
    Bool.and_eq_true, Bool.or_eq_true, offPhase, phaseAmm, Launchpad.offResA, Launchpad.offResB, Launchpad.offDecA,
    Launchpad.offFee, offAmmCreator, offAmmProtocol, Launchpad.offBump] at k
  obtain ⟨sg, pa, ⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, pw, po, pl, pm, ra, rm, rw, rva, rvb, ph, ⟨hg, hdir⟩, h⟩ := k
  simp only [beq_iff_eq] at k0 k1 k2 k3
  have hkB : key s ((walkSwap s a0).tokenProg + 8) = tokenProgramKey := by
    simp only [key, tokenProgramKey, k0, k1, k2, k3]
  have hkA : key s ((walkSwap s a0).tok22 + 8) = tokenProgramKey ∨
      key s ((walkSwap s a0).tok22 + 8) = token2022Key := by
    rcases pa with ⟨⟨⟨j0, j1⟩, j2⟩, j3⟩ | ⟨⟨⟨j0, j1⟩, j2⟩, j3⟩ <;> simp only [beq_iff_eq] at j0 j1 j2 j3
    · left; simp only [walkSwap, ew, key, tokenProgramKey, j0, j1, j2, j3]
    · right; simp only [walkSwap, ew, key, token2022Key, j0, j1, j2, j3]
  have nd : ∀ a ∈ [(walkSwap s a0).user, (walkSwap s a0).pool, (walkSwap s a0).auth, (walkSwap s a0).mint,
      (walkSwap s a0).wsolMint, (walkSwap s a0).vaultA, (walkSwap s a0).vaultB, (walkSwap s a0).userA,
      (walkSwap s a0).userB, (walkSwap s a0).tok22], s.readU8 a = 0xFF := by
    intro a ha
    simp only [walkSwap, ew, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (first | exact n0 | exact n1 | exact n2 | exact n3 | exact n4 | exact n5 | exact n6 | exact n7 | exact n8 | exact n9)
  have L := hL nd
  obtain ⟨Q, hTQ, hQ⟩ : ∃ Q : ByteArray → Prop,
      TransferSpec Q s.cpiHandler (key s ((walkSwap s a0).tok22 + 8)) ∧
      MintLocal Q s (walkSwap s a0).mint := by
    rcases hkA with e | e
    · exact ⟨fun _ => True, by rw [e]; exact hT, trivial⟩
    · exact ⟨P, by rw [e]; exact hT22, hP⟩
  have ok : SwapOk s progId (walkSwap s a0) :=
    ⟨nd, slot, sg, hkA, hkB, ⟨⟨po, pl, pm⟩, pw⟩, ra, rm, rw, rva, rvb, ph⟩
  refine ⟨UInt64.le_iff_toNat_le.mp (by simpa using hlen), ok, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hg), ?_⟩
  by_cases hd : s.mem (ixPtr + 1) = 1
  · simp only [hd, ↓reduceIte] at h
    exact Or.inl ⟨hd, swapIn_ok (t := walkSwap s a0) (by omega) L hkB hT hTQ hQ rfl h⟩
  · simp only [hd, ↓reduceIte] at h
    have h0 : s.mem (ixPtr + 1) = 0 := by
      have := UInt8.le_iff_toNat_le.mp (of_decide_eq_true hdir)
      have h1 : (s.mem (ixPtr + 1)).toNat ≠ 1 := fun e => hd (UInt8.toNat_inj.mp e)
      exact UInt8.toNat_inj.mp (by simp at this ⊢; omega)
    exact Or.inr ⟨h0, swapOut_ok (t := walkSwap s a0) (by omega) L hkB hT hTQ hQ rfl h⟩

/-- The entrypoint: every successful run whose instruction is Swap (byte 11), under Buy's assumptions (the
mint with `P` is side A's, account 3). -/
theorem entrypoint_swap {s s' : SvmState} {u : Unit} {P : ByteArray → Prop}
    (h : Launchpad.entrypoint 0x400000000 s = .ok u s') (hop : opOf s = 11)
    (hP : Spec.InputLaidOut s) (hsp : s.stackSp = 0x200001000)
    (hT : TransferSpecAll s.cpiHandler tokenProgramKey)
    (hT22 : TransferSpec P s.cpiHandler token2022Key) (hPm : MintLocal P s (acc s 3)) :
    nAcc s = 11 ∧ 18 ≤ s.readU64 (ixAt s) ∧ SwapOk s (progIdOf s) (walkSwap s 0x400000008) ∧
    0 < s.readU64 (ixAt s + 8 + 2) ∧
    ((s.readU8 (ixAt s + 8 + 1) = 1 ∧ ∃ fee cr bb tr out nB nA, SwapInDone s s' (walkSwap s 0x400000008)
        (s.readU64 (acc s 1 + 88 + 208)) (s.readU64 (acc s 1 + 88 + 216))
        (s.readU64 (ixAt s + 8 + 2)) (s.readU64 (ixAt s + 8 + 10))
        ((s.readU16 (acc s 1 + 88 + 270)).toUInt64 + (s.readU16 (acc s 1 + 88 + 272)).toUInt64)
        (s.readU16 (acc s 1 + 88 + 272)).toUInt64 (s.readU16 (acc s 1 + 88 + 12))
        (s.readU8 (acc s 1 + 88 + 9)) fee cr bb tr out nB nA) ∨
     (s.readU8 (ixAt s + 8 + 1) = 0 ∧ ∃ gross nA nB fee cr bb tr, SwapOutDone s s' (walkSwap s 0x400000008)
        (s.readU64 (acc s 1 + 88 + 208)) (s.readU64 (acc s 1 + 88 + 216))
        (s.readU64 (ixAt s + 8 + 2)) (s.readU64 (ixAt s + 8 + 10))
        ((s.readU16 (acc s 1 + 88 + 270)).toUInt64 + (s.readU16 (acc s 1 + 88 + 272)).toUInt64)
        (s.readU16 (acc s 1 + 88 + 272)).toUInt64 (s.readU16 (acc s 1 + 88 + 12))
        (s.readU8 (acc s 1 + 88 + 9)) gross nA nB fee cr bb tr)) := by
  have hP' := hP
  entry_intro h hop s hlen hn
  have hn' : (nAcc s).toNat = 11 := by unfold nAcc; rw [hn]; rfl
  obtain ⟨g0, g1, g2, g3⟩ := swap_ok (by rw [hsp]; decide) (swapLayout hP' hsp hn') hT hT22 hPm h
  exact ⟨hn, g0, g1, g2, g3⟩

end LaunchpadProofs
