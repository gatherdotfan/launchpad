import LaunchpadProofs.Buy

set_option launchpad.aomega true

/-!
# Sell, whole (Layer 2)

`sell_ok`: a successful Sell found the curve open; the SOL it pays for the tokens is exactly what Layer 1's
`curveSellStep` computes, less exactly the fee `feeSplit` computes (at the curve fee plus the surcharge now),
and at least the seller's minimum; the user's token account paid the tokens into the pool's token vault, the
pool's SOL vault paid `gross - fee` in wSOL to the user; the pool's reserves, its four fee ledgers and its
volume moved by exactly those amounts; nothing else above the stack changed; and the SOL vault paid only on a
call signed for the pool's authority. Both payments are stated as the token programs make them (`Xfer`): what each
call checked, and the lamports of native (wrapped SOL) accounts. Assumptions as Buy's.
-/

namespace LaunchpadProofs

open LeanSVM LeanSVM.CPI Kit Launchpad LeanAmm

set_option linter.unusedSimpArgs false

/-- What Layer 1's `curveSellStep_ok` says the curve step computed. -/
def SellMath (x y realSol tokens gross : UInt64) : Prop :=
  gross.toNat = x.toNat * tokens.toNat / (y.toNat + tokens.toNat) ∧
  0 < gross.toNat ∧ gross.toNat ≤ realSol.toNat ∧
  (x.toNat - gross.toNat) * (y.toNat + tokens.toNat) ≥ x.toNat * y.toNat ∧
  0 < tokens.toNat ∧ y.toNat + tokens.toNat < 2 ^ 64

set_option maxHeartbeats 4000000 in
/-- The tail of a sell: the two reserves, the four ledgers, the volume, the event; nothing else. -/
theorem sellTail_ok {d A B k g f c b tr : UInt64} {t s' : SvmState} {u : Unit}
    (hd : d.toNat + 400 < 2 ^ 64)
    (h : (do
      let v ← checkedAdd64 A k
      storeU64 d 208 v
      storeU64 d 216 (B - g)
      addLedgers d f c b tr
      addAt d offVolume g
      log64 2 0 g k f : SolanaM Unit) t = .ok u s') :
    A.toNat + k.toNat < 2 ^ 64 ∧
    s'.readU64 (d + 208) = A + k ∧ s'.readU64 (d + 216) = B - g ∧
    (s'.readU64 (d + 336)).toNat = (t.readU64 (d + 336)).toNat + c.toNat ∧
    (s'.readU64 (d + 344)).toNat = (t.readU64 (d + 344)).toNat + b.toNat ∧
    (s'.readU64 (d + 352)).toNat = (t.readU64 (d + 352)).toNat + tr.toNat ∧
    (s'.readU64 (d + 368)).toNat = (t.readU64 (d + 368)).toNat + f.toNat ∧
    (s'.readU64 (d + 360)).toNat = (t.readU64 (d + 360)).toNat + g.toNat ∧
    s'.stackSp = t.stackSp ∧ s'.cpiHandler = t.cpiHandler ∧
    ∀ x, Outside x (d + 208) → Outside x (d + 216) → Outside x (d + 336) → Outside x (d + 344) →
      Outside x (d + 352) → Outside x (d + 360) → Outside x (d + 368) → s'.mem x = t.mem x := by
  unfold storeU64 addLedgers log64 at h
  obtain ⟨v, t2, h2, k2⟩ := bind_ok h; obtain ⟨hv, hv', e2⟩ := Kit.checkedAdd64_ok h2
  subst t2
  obtain ⟨_, t1, h1, h⟩ := bind_ok k2; simp only [store64_run, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  obtain ⟨_, t3, h3, h⟩ := bind_ok h; simp only [store64_run, SvmStep.ok.injEq] at h3; obtain ⟨-, rfl⟩ := h3
  obtain ⟨_, t4, h4, h⟩ := bind_ok h
  obtain ⟨_, t5, h5, h4⟩ := bind_ok h4; obtain ⟨w5, hw5, o5, rfl⟩ := addAt_ok' h5
  obtain ⟨_, t6, h6, h4⟩ := bind_ok h4; obtain ⟨w6, hw6, o6, rfl⟩ := addAt_ok' h6
  obtain ⟨_, t7, h7, h4⟩ := bind_ok h4; obtain ⟨w7, hw7, o7, rfl⟩ := addAt_ok' h7
  obtain ⟨w8, hw8, o8, rfl⟩ := addAt_ok' h4
  obtain ⟨_, t9, h9, h⟩ := bind_ok h; obtain ⟨w9, hw9, o9, rfl⟩ := addAt_ok' h9
  simp only [log64_run, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h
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
  refine ⟨hv', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := omega) only [rd_same, rd_apart]
    exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_add]; omega)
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

/-- A sale of `tokens` to the pool of `t`, seen from `s` (before) and `s'` (after): the curve was open, its step
(`gross` SOL for the tokens) and fee are Layer 1's at the curve fee plus `extra`, the fee is less than `gross`
and the seller got at least `minSol`; the user's token account paid the tokens into the token vault and the
SOL vault paid `gross - fee` in wSOL to the user; the pool's record moved by exactly those amounts; nothing else
above the stack changed; and the pool's authority, the SOL vault's, is the address `["auth", pool, bump]`
derives unless it signed (`signer`). -/
structure Sold (s s' : SvmState) (t : Trade) (tokens minSol extra gross fee cr bb tr : UInt64) : Prop where
  phase0 : s.readU8 (t.pool + 88 + 257) = phaseCurve
  xOk : (s.readU64 (t.pool + 88 + 216)).toNat + (s.readU64 (t.pool + 88 + 240)).toNat < 2 ^ 64
  yOk : (s.readU64 (t.pool + 88 + 208)).toNat + (s.readU64 (t.pool + 88 + 232)).toNat < 2 ^ 64
  step : SellMath (s.readU64 (t.pool + 88 + 216) + s.readU64 (t.pool + 88 + 240))
    (s.readU64 (t.pool + 88 + 208) + s.readU64 (t.pool + 88 + 232)) (s.readU64 (t.pool + 88 + 216)) tokens gross
  split : SplitMath gross ((s.readU16 (t.pool + 88 + 260)).toUInt64 + extra)
    (s.readU16 (t.pool + 88 + 262)).toUInt64 fee cr bb tr
  feeLt : fee.toNat < gross.toNat
  minOk : minSol.toNat ≤ gross.toNat - fee.toNat
  resAOk : (s.readU64 (t.pool + 88 + 208)).toNat + tokens.toNat < 2 ^ 64
  userPaid : (s'.readU64 (t.userA + 152)).toNat + tokens.toNat = (s.readU64 (t.userA + 152)).toNat
  vaultGot : (s'.readU64 (t.vaultA + 152)).toNat = (s.readU64 (t.vaultA + 152)).toNat + tokens.toNat
  vaultPaid : (s'.readU64 (t.vaultB + 152)).toNat + (gross - fee).toNat = (s.readU64 (t.vaultB + 152)).toNat
  userGot : (s'.readU64 (t.userB + 152)).toNat = (s.readU64 (t.userB + 152)).toNat + (gross - fee).toNat
  /-- What the token programs checked: the user's token account and the token vault are of the launch's mint (6
  decimals), and the signing user may move the tokens from the account (its delegate with the allowance, or else its
  owner); the SOL vault and the user's wSOL account are of the wSOL mint (9 decimals). -/
  paidChecked : XferChecked s t.userA t.mint t.vaultA t.user tokens launchDecimals
  gotChecked : XferMint s t.vaultB t.wsolMint t.userB wsolDecimals
  /-- If the accounts paying are native (wrapped SOL), lamports moved with the balances. -/
  lamportsA : NativeAcct s.mem (t.userA + 88) →
    (s'.readU64 (t.userA + 72)).toNat + tokens.toNat = (s.readU64 (t.userA + 72)).toNat ∧
    (s'.readU64 (t.vaultA + 72)).toNat = (s.readU64 (t.vaultA + 72)).toNat + tokens.toNat
  lamportsB : NativeAcct s.mem (t.vaultB + 88) →
    (s'.readU64 (t.vaultB + 72)).toNat + (gross - fee).toNat = (s.readU64 (t.vaultB + 72)).toNat ∧
    (s'.readU64 (t.userB + 72)).toNat = (s.readU64 (t.userB + 72)).toNat + (gross - fee).toNat
  resA : s'.readU64 (t.pool + 88 + 208) = s.readU64 (t.pool + 88 + 208) + tokens
  resB : s'.readU64 (t.pool + 88 + 216) = s.readU64 (t.pool + 88 + 216) - gross
  creatorOwed : (s'.readU64 (t.pool + 88 + 336)).toNat = (s.readU64 (t.pool + 88 + 336)).toNat + cr.toNat
  buybackOwed : (s'.readU64 (t.pool + 88 + 344)).toNat = (s.readU64 (t.pool + 88 + 344)).toNat + bb.toNat
  treasuryOwed : (s'.readU64 (t.pool + 88 + 352)).toNat = (s.readU64 (t.pool + 88 + 352)).toNat + tr.toNat
  fees : (s'.readU64 (t.pool + 88 + 368)).toNat = (s.readU64 (t.pool + 88 + 368)).toNat + fee.toNat
  volume : (s'.readU64 (t.pool + 88 + 360)).toNat = (s.readU64 (t.pool + 88 + 360)).toNat + gross.toNat
  frame : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → ¬ MayAt s.mem t.userA t.vaultA x →
    ¬ MayAt s.mem t.vaultB t.userB x →
    Outside x (t.pool + 88 + 208) → Outside x (t.pool + 88 + 216) → Outside x (t.pool + 88 + 336) →
    Outside x (t.pool + 88 + 344) → Outside x (t.pool + 88 + 352) → Outside x (t.pool + 88 + 360) →
    Outside x (t.pool + 88 + 368) → s'.mem x = s.mem x
  signer : ∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
    ¬ cs (bytesAt s.mem (t.auth + 8) 32) →
    createProgramAddress [tagBytes tagAuth, bytesAt s.mem (t.pool + 8) 32, ⟨#[s.readU8 (t.pool + 88 + 8)]⟩] pid =
      some (bytesAt s.mem (t.auth + 8) 32)
  /-- Only memory and the stack pointer changed (the CPI handler, the clock and the epoch are as they were), and
  the event `2 0 gross tokens fee` was appended to the logs. -/
  ends : Ends s s' (event 2 0 gross tokens fee)
  /-- The stack pointer fell, by at most the arithmetic's and two transfers' frames. -/
  stack : s.stackSp.toNat ≤ s'.stackSp.toNat + 1200 ∧ s'.stackSp.toNat ≤ s.stackSp.toNat

set_option maxHeartbeats 40000000 in
/-- Sell: the instruction data held `tokens` and `minSol`; the eleven accounts passed `tradeAccounts`; and the
sale is `Sold` at the curve fee plus the surcharge now. -/
theorem sell_ok {a0 progId ixPtr ixLen : Ptr} {s s' : SvmState} {u : Unit} {P : ByteArray → Prop}
    (hsp : 1200 ≤ s.stackSp.toNat)
    (hL : TradeOk s progId (walkTrade s a0) → TradeLayout s (walkTrade s a0))
    (hT : TransferSpecAll s.cpiHandler tokenProgramKey)
    (hT22 : TransferSpec P s.cpiHandler token2022Key) (hP : MintLocal P s (walkTrade s a0).mint)
    (h : sell a0 progId ixPtr ixLen s = .ok u s') :
    17 ≤ ixLen ∧ TradeOk s progId (walkTrade s a0) ∧
    ∃ gross fee cr bb tr, Sold s s' (walkTrade s a0) (s.readU64 (ixPtr + 1)) (s.readU64 (ixPtr + 9))
      (surchargeAt s (walkTrade s a0).pool) gross fee cr bb tr := by
  have h0 := h
  unfold sell at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hlen, e1⟩ := require_ok h1
  subst s1
  obtain ⟨t, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨e2, rfl, hok⟩ := tradeAccounts_ok h2
  subst s2
  have L := hL hok
  generalize walkTrade s a0 = t at hok L hP ⊢ k2
  obtain ⟨lmint, hab, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, htop, lva, lvb, lua, lub, lw⟩ := L
  have hu := t.user.toNat_lt
  have P8 : (t.pool + 8).toNat = t.pool.toNat + 8 := by lin
  have P88 : (t.pool + 88).toNat = t.pool.toNat + 88 := by lin
  have Pw : ∀ c : UInt64, c.toNat ≤ 400 → (t.pool + 88 + c).toNat = t.pool.toNat + 88 + c.toNat := fun c hc => by
    rw [UInt64.toNat_add, P88]; omega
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
  have Au8 : (t.auth + 8).toNat = t.auth.toNat + 8 := by lin
  have M80 : (t.mint + 80).toNat = t.mint.toNat + 80 := by lin
  have M88 : (t.mint + 88).toNat = t.mint.toNat + 88 := by lin
  have K22 : (t.tok22 + 8).toNat = t.tok22.toNat + 8 := by lin
  have KT : (t.tokenProg + 8).toNat = t.tokenProg.toNat + 8 := by lin
  have VA80 : (t.vaultA + 80).toNat = t.vaultA.toNat + 80 := by lin
  have VB80 : (t.vaultB + 80).toNat = t.vaultB.toNat + 80 := by lin
  have UA80 : (t.userA + 80).toNat = t.userA.toNat + 80 := by lin
  have UB80 : (t.userB + 80).toNat = t.userB.toNat + 80 := by lin
  have VA : (t.vaultA + 152).toNat = t.vaultA.toNat + 152 := by lin
  have VB : (t.vaultB + 152).toNat = t.vaultB.toNat + 152 := by lin
  have UA : (t.userA + 152).toNat = t.userA.toNat + 152 := by lin
  have UB : (t.userB + 152).toNat = t.userB.toNat + 152 := by lin
  have VA7 : (t.vaultA + 72).toNat = t.vaultA.toNat + 72 := by lin
  have VB7 : (t.vaultB + 72).toNat = t.vaultB.toNat + 72 := by lin
  have UA7 : (t.userA + 72).toNat = t.userA.toNat + 72 := by lin
  have UB7 : (t.userB + 72).toNat = t.userB.toNat + 72 := by lin
  have WM80 : (t.wsolMint + 80).toNat = t.wsolMint.toNat + 80 := by lin
  unfold loadU8 loadU64 loadU16 AccountView.dataPtr AccountView.keyPtr at k2
  run_simp at k2
  simp only [offPhase, phaseCurve, Launchpad.offResA, Launchpad.offResB, Launchpad.offVirtA, Launchpad.offVirtB,
    offCurveFee, offCurveCreator, Launchpad.offBump, ite_err_ok] at k2
  obtain ⟨ph, hx, hy, k2⟩ := k2
  generalize hk : s.readU64 (ixPtr + 1) = tokens at k2 ⊢
  generalize hm : s.readU64 (ixPtr + 9) = minSol at k2 ⊢
  -- the curve step
  obtain ⟨gross, s3, h3, k3⟩ := bind_ok k2
  have C1 : Hold _ := Launchpad.Verify.curveSellStep_ok _ _ _ _ _ _ _ (by omega) h3
  obtain ⟨o3, l3'⟩ := curveSellStep_stack (by omega) h3
  -- the surcharge, read from the pool as it was
  obtain ⟨e, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨e4, o4, l4'⟩ := surchargeNow_ok (by have := o3.2.1; omega) (by have := o3.2.1; omega) (by omega) h4
  have q3 := o3.2.1
  have q4 := o4.2.1
  have O4 : StackOnly s s4 := o3.trans o4
  have ex : e = surchargeAt s t.pool := by
    rw [e4]; unfold surchargeAt
    rw [o3.rd16 (by rw [Pw 264 (by decide)]; simp; omega) (by rw [Pw 264 (by decide)]; simp; omega),
      o3.rd16 (by rw [Pw 266 (by decide)]; simp; omega) (by rw [Pw 266 (by decide)]; simp; omega),
      o3.rd (by rw [Pw 312 (by decide)]; simp; omega) (by rw [Pw 312 (by decide)]; simp; omega), o3.1.slot]
  subst ex
  simp only [load16_bind,
    O4.rd16 (a := t.pool + 88 + 260) (by rw [Pw 260 (by decide)]; simp; omega) (by rw [Pw 260 (by decide)]; simp; omega),
    O4.rd16 (a := t.pool + 88 + 262) (by rw [Pw 262 (by decide)]; simp; omega) (by rw [Pw 262 (by decide)]; simp; omega)]
    at k4
  -- the fee
  obtain ⟨⟨fee, cr, bb, tr⟩, s5, h5, k5⟩ := bind_ok k4
  have S1 : Hold _ := Launchpad.Verify.feeSplit_ok _ _ _ _ _ _ _ _ _ (by omega) h5
  obtain ⟨o5, l5'⟩ := feeSplit_stack (by omega) h5
  have q5 := o5.2.1
  dsimp only at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨hlt, e6⟩ := require_ok h6
  subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨hmin, e7⟩ := require_ok h7
  subst s7
  simp only [load8_bind] at k7
  obtain ⟨_, t1, h8, k8⟩ := bind_ok k7
  obtain ⟨_, t2, h9, k9⟩ := bind_ok k8
  have O5 : StackOnly s s5 := O4.trans o5
  have hh5 : s5.cpiHandler = s.cpiHandler := O5.1.handler
  have ab5 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ t.tokenProg.toNat →
      AboveStack s5.stackSp a := fun a h1 h2 => ⟨by omega, by omega⟩
  have hsA : t.userA.toNat + 217 < 2 ^ 64 := by omega
  have hdA : t.vaultA.toNat + 160 < 2 ^ 64 := by omega
  have hsB : t.vaultB.toNat + 217 < 2 ^ 64 := by omega
  have hdB : t.userB.toNat + 160 < 2 ^ 64 := by omega
  have fr5 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s5.mem x = s.mem x := O5.2.2
  have abs0 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ t.tokenProg.toNat →
      AboveStack s.stackSp a := fun a h1 h2 => ⟨by omega, by omega⟩
  have hP5 : MintLocal P s5 t.mint := hP.move (O5.rd (by omega) (by omega)) (by omega)
    (fun x h1 h2 => O5.2.2 x (by omega))
  -- the user's tokens to the token vault, through Token-2022
  obtain ⟨X1, C1⟩ := xfer_plain (P := P) (by omega) (ab5 _ (by omega) (by omega)) (ab5 _ (by omega) (by omega))
    (ab5 _ (by omega) (by omega)) (ab5 _ (by omega) (by omega)) (ab5 _ (by omega) (by omega))
    (hh5 ▸ hT22)
    (by rw [key_of (by omega) (fun x h1 h2 => O5.2.2 x (by omega))]; exact hok.tok22) (fun e => by have := congrArg UInt64.toNat e; omega)
    ⟨by rw [O5.rd (by omega) (by omega)]; exact lua, by rw [O5.rd (by omega) (by omega)]; exact lva⟩
    (by rw [O5.rd (by omega) (by omega)]; exact lmint) hP5 h8
  have q6 := X1.1
  have q7 := X1.2.1
  have hh1 : t1.cpiHandler = s.cpiHandler := X1.2.2.1.trans hh5
  -- a byte clear of the first transfer: as in `s`
  have m1 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → Clear x 1 t.userA t.vaultA → t1.mem x = s.mem x :=
    fun x h0 hc => (X1.mem1 (by omega) hc hsA hdA).trans (O5.2.2 x h0)
  have lo1 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < t.vaultA.toNat + 72 → t1.mem x = s.mem x :=
    fun x h0 h1 => m1 x h0 (by clr)
  have ab1 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ t.tokenProg.toNat →
      AboveStack t1.stackSp a := fun a h1 h2 => ⟨by omega, by omega⟩
  -- the SOL vault's wSOL to the user, signed for the authority
  obtain ⟨X2, C2, D⟩ := xfer_signed (P := fun _ => True) (by omega) (ab1 _ (by omega) (by omega))
    (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega))
    (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega)) (hh1 ▸ hT)
    (by rw [key_of (by omega) (fun x h1 h2 => m1 x (by omega) (by clr))]; exact hok.tokenProg) (fun e => by have := congrArg UInt64.toNat e; omega)
    ⟨by rw [rd_of (by omega) (fun x h1 h2 => m1 x (by omega) (by clr))]; exact lvb,
     by rw [rd_of (by omega) (fun x h1 h2 => m1 x (by omega) (by clr))]; exact lub⟩
    (by rw [rd_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))]; exact lw) trivial h9
  have q8 := X2.1
  have q9 := X2.2.1
  have hh2 : t2.cpiHandler = s.cpiHandler := X2.2.2.1.trans hh1
  have m2 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → Clear x 1 t.userA t.vaultA → Clear x 1 t.vaultB t.userB →
      t2.mem x = s.mem x :=
    fun x h0 c1 c2 => (X2.mem1 (by omega) c2 hsB hdB).trans (m1 x h0 c1)
  have lo2 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < t.vaultA.toNat → t2.mem x = s.mem x :=
    fun x h1 h2 => m2 x h1 (by clr) (by clr)
  have pw2 : ∀ c : UInt64, c.toNat ≤ 400 → t2.readU64 (t.pool + 88 + c) = s.readU64 (t.pool + 88 + c) :=
    fun c hc => rd_of (by rw [Pw c hc]; omega) (fun x h1 h2 => lo2 x (by rw [Pw c hc] at h1; omega)
      (by rw [Pw c hc] at h2; omega))
  -- the tail
  have hl : ∃ L, s'.logs = L ++ event 2 0 gross tokens fee := LastLog.of_run k9
  obtain ⟨hAk, T208, T216, T336, T344, T352, T368, T360, Tsp, Th, Tf⟩ :=
    sellTail_ok (d := t.pool + 88) (by omega) k9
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
      t1.readU64 a = s5.readU64 a := fun a h0 ha hc => X1.rd (by omega) hc ha hsA hdA
  have f0 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → s5.readU64 a = s.readU64 a :=
    fun a h0 h1 => O5.rd h0 h1
  -- what the calls' paths read, in `s5` and in `s`
  obtain ⟨pAA, -, pNA⟩ := paths_congr fr5 (abs0 t.userA (by omega) (by omega)) (abs0 t.user (by omega) (by omega))
    tokens
  obtain ⟨-, -, pNB⟩ := paths_congr fr5 (abs0 t.vaultB (by omega) (by omega)) (abs0 t.vaultB (by omega) (by omega)) 0
  obtain ⟨N1, M1⟩ := X1.native (src' := t.vaultB) (by simp only [tokNative]; lin) (by simp only [tokNative]; clr)
    (by simp only [tokNative]; lin) hsA hdA
  have bA : bytesAt t1.mem (t.auth + 8) 32 = bytesAt s.mem (t.auth + 8) 32 :=
    bytes_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))
  have bP : bytesAt t1.mem (t.pool + 8) 32 = bytesAt s.mem (t.pool + 8) 32 :=
    bytes_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))
  have bump : s5.readU8 (t.pool + 88 + 8) = s.readU8 (t.pool + 88 + 8) := O5.rd8 (by omega)
  obtain ⟨CM1, CA1⟩ := C1
  obtain ⟨CM2, -⟩ := C2
  obtain ⟨-, -, -, x1s, x1d, x1n, -, x1f⟩ := X1
  obtain ⟨-, -, -, x2s, x2d, x2n, -, x2f⟩ := X2
  have hlt' := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hlt)
  have hmin' := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hmin)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt (of_decide_eq_true hlt))] at hmin'
  refine ⟨UInt64.le_iff_toNat_le.mp (by simpa using hlen), hok, gross, fee, cr, bb, tr, {
    phase0 := ph, xOk := hx, yOk := hy, step := C1, split := S1, feeLt := hlt', minOk := hmin', resAOk := hAk,
    userPaid := ?_, vaultGot := ?_, vaultPaid := ?_, userGot := ?_, paidChecked := ?_, gotChecked := ?_,
    lamportsA := ?_, lamportsB := ?_, resA := T208, resB := T216,
    creatorOwed := T336, buybackOwed := T344, treasuryOwed := T352, fees := T368, volume := T360,
    frame := ?_, signer := ?_, ends := Logs.ends' (logs_sell _ _ _ _) h0 hl,
    stack := ⟨by rw [Tsp]; omega, by rw [Tsp]; omega⟩ }⟩
  · rw [bal (t.userA + 152) (by omega) (by omega), f2 (t.userA + 152) (by omega) (by omega) (by clr),
      ← f0 (t.userA + 152) (by omega) (by omega)]; exact x1s
  · rw [bal (t.vaultA + 152) (by omega) (by omega), f2 (t.vaultA + 152) (by omega) (by omega) (by clr), x1d,
      f0 (t.vaultA + 152) (by omega) (by omega)]
  · rw [bal (t.vaultB + 152) (by omega) (by omega), ← f0 (t.vaultB + 152) (by omega) (by omega),
      ← f1 (t.vaultB + 152) (by omega) (by omega) (by clr)]; exact x2s
  · rw [bal (t.userB + 152) (by omega) (by omega), x2d, f1 (t.userB + 152) (by omega) (by omega) (by clr),
      f0 (t.userB + 152) (by omega) (by omega)]
  · refine ⟨CM1.back (fun x hx => fr5 x ?_) (by omega) (by omega) (by omega), pAA.mp CA1⟩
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
    have n1' : ¬ MayAt s5.mem t.userA t.vaultA x := by
      rwa [mayAt_congr fr5 (abs0 t.userA (by omega) (by omega)) x]
    have n2' : ¬ MayAt t1.mem t.vaultB t.userB x := by
      rw [M1 t.userB, mayAt_congr fr5 (abs0 t.vaultB (by omega) (by omega)) x]; exact n2
    rw [x2f x (by omega) n2', x1f x (by omega) n1', fr5 x hx]
  · intro cs pid hA hn
    have := D cs pid (hh1 ▸ hA) (by rw [bA]; exact hn)
    rwa [bA, bP, bump] at this

/-- The entrypoint: every successful run whose instruction is Sell (byte 6), under Buy's assumptions. The
accounts are the walk's first eleven; the instruction data `tokens` at byte 1, `minSol` at 9. -/
theorem entrypoint_sell {s s' : SvmState} {u : Unit} {P : ByteArray → Prop}
    (h : Launchpad.entrypoint 0x400000000 s = .ok u s') (hop : opOf s = 6)
    (hP : Spec.InputLaidOut s) (hsp : s.stackSp = 0x200001000)
    (hT : TransferSpecAll s.cpiHandler tokenProgramKey)
    (hT22 : TransferSpec P s.cpiHandler token2022Key) (hPm : MintLocal P s (acc s 3)) :
    nAcc s = 11 ∧ 17 ≤ s.readU64 (ixAt s) ∧ TradeOk s (progIdOf s) (walkTrade s 0x400000008) ∧
    ∃ gross fee cr bb tr, Sold s s' (walkTrade s 0x400000008) (s.readU64 (ixAt s + 8 + 1))
      (s.readU64 (ixAt s + 8 + 9)) (surchargeAt s (acc s 1)) gross fee cr bb tr := by
  have hP' := hP
  entry_intro h hop s hlen hn
  have hn' : (nAcc s).toNat = 11 := by unfold nAcc; rw [hn]; rfl
  have L := fun hok => tradeLayout_of hP' hsp hn' (progId := progIdOf s) hok
  obtain ⟨g0, g1, g2⟩ := sell_ok (by rw [hsp]; decide) L hT hT22 hPm h
  exact ⟨hn, g0, g1, g2⟩

end LaunchpadProofs
