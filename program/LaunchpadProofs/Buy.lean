import LaunchpadProofs.Trade

set_option launchpad.aomega true

/-!
# Buy, whole (Layer 2)

`curveBuy_ok`: a successful buy on a pool's curve (Buy, and Launch's creator buy) found the curve open, bought
exactly what Layer 1's `curveBuyStep` computes and charged exactly the fee `feeSplit` computes; the user's wSOL
account paid `net + fee` into the pool's SOL vault, the pool's token vault paid the tokens bought into the
user's token account; the pool's reserves, its four fee ledgers and its volume moved by exactly those amounts,
its phase became "complete" if the curve sold out; and no other byte above the stack changed.

Both payments are stated as the token programs make them (`Xfer`, `TokenSpec.lean`): if the user's wSOL account is
native, the user's and the vault's lamports moved with the balances; the token programs may take the delegate
path (the user's account delegated to the signer), which the conclusion names (`AuthOk`).

Assumed, besides what Sweep assumes: Token-2022's `TransferChecked` behaves as specified (`TransferSpec P`) for
mints whose bytes have some property `P`, and the launch's mint has it (`MintLocal`).
-/

namespace LaunchpadProofs

open LeanSVM LeanSVM.CPI Kit Launchpad LeanAmm

set_option linter.unusedSimpArgs false

theorem rd_apart8 {s : SvmState} {a b : UInt64} {v : UInt8} (h : a.toNat < b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (hb : b.toNat + 8 < 2 ^ 64) : (s.writeU8 a v).readU64 b = s.readU64 b :=
  readU64_writeU8_outside s a b v (by
    rcases h with h | h
    · exact Or.inl (UInt64.lt_iff_toNat_lt.mpr h)
    · exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add]; simp; omega)))
    (UInt64.le_iff_toNat_le.mpr (by simp; omega))

theorem mem_apart8 {s : SvmState} {a x : UInt64} {v : UInt8} (h : x ≠ a) : (s.writeU8 a v).mem x = s.mem x :=
  mem_writeU8_ne s a x v h

/-- `addAt_ok`, with the word read named: keeps the terms small when several are chained. -/
theorem addAt_ok' {d off v : UInt64} {s s' : SvmState} {u : Unit} (h : addAt d off v s = .ok u s') :
    ∃ w, s.readU64 (d + off) = w ∧ w.toNat + v.toNat < 2 ^ 64 ∧ s' = s.writeU64 (d + off) (w + v) := by
  obtain ⟨o, rfl⟩ := addAt_ok h; exact ⟨_, rfl, o, rfl⟩

set_option maxHeartbeats 4000000 in
/-- The tail of a curve buy: the two reserves, the four ledgers, the volume, the phase if sold out, the event;
nothing else. The pool's data at `d`. -/
theorem buyTail_ok {d A B o n p f c b tr r : UInt64} {t s' : SvmState}
    (hd : d.toNat + 400 < 2 ^ 64)
    (h : (do
      storeU64 d 208 (A - o)
      let v ← checkedAdd64 B n
      storeU64 d 216 v
      addLedgers d f c b tr
      addAt d offVolume p
      if o = A then do
        storeU8 d 257 phaseComplete
        log64 2 1 p o f
        pure o
      else do
        log64 2 1 p o f
        pure o : SolanaM UInt64) t = .ok r s') :
    r = o ∧ B.toNat + n.toNat < 2 ^ 64 ∧
    s'.readU64 (d + 208) = A - o ∧ s'.readU64 (d + 216) = B + n ∧
    (s'.readU64 (d + 336)).toNat = (t.readU64 (d + 336)).toNat + c.toNat ∧
    (s'.readU64 (d + 344)).toNat = (t.readU64 (d + 344)).toNat + b.toNat ∧
    (s'.readU64 (d + 352)).toNat = (t.readU64 (d + 352)).toNat + tr.toNat ∧
    (s'.readU64 (d + 368)).toNat = (t.readU64 (d + 368)).toNat + f.toNat ∧
    (s'.readU64 (d + 360)).toNat = (t.readU64 (d + 360)).toNat + p.toNat ∧
    s'.mem (d + 257) = (if o = A then phaseComplete else t.mem (d + 257)) ∧
    s'.stackSp = t.stackSp ∧ s'.cpiHandler = t.cpiHandler ∧
    ∀ x, Outside x (d + 208) → Outside x (d + 216) → Outside x (d + 336) → Outside x (d + 344) →
      Outside x (d + 352) → Outside x (d + 360) → Outside x (d + 368) → x ≠ d + 257 → s'.mem x = t.mem x := by
  unfold storeU64 storeU8 addLedgers at h
  obtain ⟨_, t1, h1, h⟩ := bind_ok h; simp only [store64_run, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  obtain ⟨v, t2, h2, h⟩ := bind_ok h; obtain ⟨hv, hv', rfl⟩ := Kit.checkedAdd64_ok h2
  obtain ⟨_, t3, h3, h⟩ := bind_ok h; simp only [store64_run, SvmStep.ok.injEq] at h3; obtain ⟨-, rfl⟩ := h3
  obtain ⟨_, t4, h4, h⟩ := bind_ok h
  obtain ⟨_, t5, h5, h4⟩ := bind_ok h4; obtain ⟨w5, hw5, o5, rfl⟩ := addAt_ok' h5
  obtain ⟨_, t6, h6, h4⟩ := bind_ok h4; obtain ⟨w6, hw6, o6, rfl⟩ := addAt_ok' h6
  obtain ⟨_, t7, h7, h4⟩ := bind_ok h4; obtain ⟨w7, hw7, o7, rfl⟩ := addAt_ok' h7
  obtain ⟨w8, hw8, o8, rfl⟩ := addAt_ok' h4
  obtain ⟨_, t9, h9, h⟩ := bind_ok h; obtain ⟨w9, hw9, o9, rfl⟩ := addAt_ok' h9
  unfold log64 at h
  simp only [Launchpad.offResA, Launchpad.offResB, offCreatorOwed, offBuybackOwed, offTreasuryOwed, offFees,
    offVolume, offPhase, phaseComplete] at *
  have a0 : (d + 208).toNat = d.toNat + 208 := by addr_lin
  have a1 : (d + 216).toNat = d.toNat + 216 := by addr_lin
  have a2 : (d + 336).toNat = d.toNat + 336 := by addr_lin
  have a3 : (d + 344).toNat = d.toNat + 344 := by addr_lin
  have a4 : (d + 352).toNat = d.toNat + 352 := by addr_lin
  have a5 : (d + 368).toNat = d.toNat + 368 := by addr_lin
  have a6 : (d + 360).toNat = d.toNat + 360 := by addr_lin
  have a7 : (d + 257).toNat = d.toNat + 257 := by addr_lin
  generalize d + 208 = q0 at *
  generalize d + 216 = q1 at *
  generalize d + 336 = q2 at *
  generalize d + 344 = q3 at *
  generalize d + 352 = q4 at *
  generalize d + 368 = q5 at *
  generalize d + 360 = q6 at *
  generalize d + 257 = q7 at *
  by_cases ho : o = A
  · subst ho
    simp only [↓reduceIte, store8_bind] at h
    obtain ⟨_, t11, h11, h⟩ := bind_ok h
    simp only [log64_run, SvmStep.ok.injEq] at h11; obtain ⟨-, rfl⟩ := h11
    obtain ⟨rfl, rfl⟩ := pure_ok h
    simp only [logs_readU64, logs_mem, logs_stackSp, logs_cpiHandler]
    simp only [stackSp_writeU64, stackSp_writeU8, cpiHandler_writeU64, cpiHandler_writeU8]
    simp (disch := omega) only [rd_same, rd_apart] at hw5 hw6 hw7 hw8 hw9
    subst hw5 hw6 hw7 hw8 hw9
    refine ⟨?_, hv', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · trivial
    · rw [rd_apart8 (a := q7) (b := q0) (by omega) (by omega)]
      simp (disch := omega) only [rd_same, rd_apart]
    · rw [rd_apart8 (a := q7) (b := q1) (by omega) (by omega)]
      simp (disch := omega) only [rd_same, rd_apart]
      exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_add]; omega)
    · rw [rd_apart8 (a := q7) (b := q2) (by omega) (by omega)]
      simp (disch := omega) only [rd_same, rd_apart]
      rw [UInt64.toNat_add]; omega
    · rw [rd_apart8 (a := q7) (b := q3) (by omega) (by omega)]
      simp (disch := omega) only [rd_same, rd_apart]
      rw [UInt64.toNat_add]; omega
    · rw [rd_apart8 (a := q7) (b := q4) (by omega) (by omega)]
      simp (disch := omega) only [rd_same, rd_apart]
      rw [UInt64.toNat_add]; omega
    · rw [rd_apart8 (a := q7) (b := q5) (by omega) (by omega)]
      simp (disch := omega) only [rd_same, rd_apart]
      rw [UInt64.toNat_add]; omega
    · rw [rd_apart8 (a := q7) (b := q6) (by omega) (by omega)]
      simp (disch := omega) only [rd_same, rd_apart]
      rw [UInt64.toNat_add]; omega
    · rw [mem_writeU8_self]; rfl
    · trivial
    · trivial
    · intro x h0 h1 h2 h3 h4 h5 h6 h7
      rw [mem_apart8 h7]; simp (disch := first | assumption | omega) only [mem_apart]
  · simp only [ho, ↓reduceIte] at h
    obtain ⟨_, t11, h11, h⟩ := bind_ok h
    simp only [log64_run, SvmStep.ok.injEq] at h11; obtain ⟨-, rfl⟩ := h11
    obtain ⟨rfl, rfl⟩ := pure_ok h
    simp only [logs_readU64, logs_mem, logs_stackSp, logs_cpiHandler]
    simp only [stackSp_writeU64, stackSp_writeU8, cpiHandler_writeU64, cpiHandler_writeU8]
    simp (disch := omega) only [rd_same, rd_apart] at hw5 hw6 hw7 hw8 hw9
    subst hw5 hw6 hw7 hw8 hw9
    refine ⟨?_, hv', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · trivial
    · simp (disch := omega) only [rd_same, rd_apart]
    · simp (disch := omega) only [rd_same, rd_apart]
      exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_add]; omega)
    · simp (disch := omega) only [rd_same, rd_apart]
      rw [UInt64.toNat_add]; omega
    · simp (disch := omega) only [rd_same, rd_apart]
      rw [UInt64.toNat_add]; omega
    · simp (disch := omega) only [rd_same, rd_apart]
      rw [UInt64.toNat_add]; omega
    · simp (disch := omega) only [rd_same, rd_apart]
      rw [UInt64.toNat_add]; omega
    · simp (disch := omega) only [rd_same, rd_apart]
      rw [UInt64.toNat_add]; omega
    · simp only [ho, ↓reduceIte]
      simp (disch := first | exact outside_of (by omega) (by omega) | omega) only [mem_apart]
    · trivial
    · trivial
    · intro x h0 h1 h2 h3 h4 h5 h6 h7
      simp (disch := first | assumption | omega) only [mem_apart]



/-! ## Reading through a change: what agrees on `n` bytes at `a` reads the same there -/

theorem rd_of {s t : SvmState} {a : UInt64} (ha : a.toNat + 8 < 2 ^ 64)
    (h : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 → t.mem x = s.mem x) :
    t.readU64 a = s.readU64 a :=
  readU64_congr fun k hk => by
    have hk' := UInt64.lt_iff_toNat_lt.mp hk; simp at hk'
    have e : (a + k).toNat = a.toNat + k.toNat := by rw [UInt64.toNat_add]; omega
    exact h _ (by omega) (by omega)

theorem key_of {s t : SvmState} {p : UInt64} (hp : p.toNat + 32 < 2 ^ 64)
    (h : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 → t.mem x = s.mem x) : key t p = key s p := by
  have e : ∀ c : UInt64, c.toNat ≤ 24 → (p + c).toNat = p.toNat + c.toNat := fun c hc => by
    rw [UInt64.toNat_add]; omega
  unfold key
  rw [rd_of (by omega) (fun x h1 h2 => h x (by omega) (by omega)),
    rd_of (by rw [e 8 (by decide)]; simp; omega) (fun x h1 h2 => h x (by rw [e 8 (by decide)] at h1; simp at h1; omega)
      (by rw [e 8 (by decide)] at h2; simp at h2; omega)),
    rd_of (by rw [e 16 (by decide)]; simp; omega) (fun x h1 h2 => h x (by rw [e 16 (by decide)] at h1; simp at h1; omega)
      (by rw [e 16 (by decide)] at h2; simp at h2; omega)),
    rd_of (by rw [e 24 (by decide)]; simp; omega) (fun x h1 h2 => h x (by rw [e 24 (by decide)] at h1; simp at h1; omega)
      (by rw [e 24 (by decide)] at h2; simp at h2; omega))]

theorem bytes_of {s t : SvmState} {p : UInt64} (hp : p.toNat + 32 < 2 ^ 64)
    (h : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 → t.mem x = s.mem x) :
    bytesAt t.mem p 32 = bytesAt s.mem p 32 :=
  bytesAt_congr fun i hi => by
    have e : (p + i.toUInt64).toNat = p.toNat + i := by
      rw [UInt64.toNat_add]; simp; omega
    exact h _ (by omega) (by omega)

/-- A fact kept out of `omega`'s sight (it would case-split on its disjunctions). -/
def Hold (p : Prop) : Prop := p

/-- What Layer 1's `curveBuyStep_ok` says the curve step computed. -/
def BuyMath (x y real gross feeBps minOut out net leg : UInt64) : Prop :=
  0 < out.toNat ∧ out.toNat ≤ real.toNat ∧ minOut.toNat ≤ out.toNat ∧ out.toNat < y.toNat ∧
  (x.toNat + net.toNat) * (y.toNat - out.toNat) ≥ x.toNat * y.toNat ∧
  ((out.toNat < real.toNat ∧ leg = gross ∧
      net.toNat = gross.toNat - (gross.toNat * feeBps.toNat + 9999) / 10000 ∧
      out.toNat = y.toNat * net.toNat / (x.toNat + net.toNat)) ∨
   (out = real ∧ leg = net ∧
      net.toNat = (x.toNat * real.toNat + (y.toNat - real.toNat) - 1) / (y.toNat - real.toNat) ∧
      net.toNat + (net.toNat * feeBps.toNat + 9999) / 10000 ≤ gross.toNat ∧ 0 < net.toNat ∧
      real.toNat ≤ y.toNat * (gross.toNat - (gross.toNat * feeBps.toNat + 9999) / 10000) /
        (x.toNat + (gross.toNat - (gross.toNat * feeBps.toNat + 9999) / 10000))))

/-- What Layer 1's `feeSplit_ok` says the fee split computed. -/
def SplitMath (leg feeBps creatorBps fee c b t : UInt64) : Prop :=
  fee.toNat = (leg.toNat * feeBps.toNat + 9999) / 10000 ∧
  leg.toNat * feeBps.toNat ≤ fee.toNat * 10000 ∧
  c.toNat + b.toNat + t.toNat = fee.toNat ∧
  (t.toNat = b.toNat ∨ t.toNat = b.toNat + 1) ∧
  c.toNat = leg.toNat * creatorBps.toNat / 10000 ∧
  b.toNat = (fee.toNat - c.toNat) / 2 ∧
  feeBps.toNat ≤ 10000 ∧ creatorBps.toNat ≤ feeBps.toNat

/-- Where the runtime puts a trade's eleven accounts (in the state `s`): above the stack, in order, 10,336 bytes
apart, the mint's data wholly below the next account; the four token accounts' data within 10 MiB. -/
structure TradeLayout (s : SvmState) (t : Trade) : Prop where
  lenMint : (s.readU64 (t.mint + 80)).toNat ≤ 10485760
  above : s.stackSp.toNat ≤ t.user.toNat
  s1 : t.user.toNat + 10336 ≤ t.pool.toNat
  s2 : t.pool.toNat + 10336 ≤ t.auth.toNat
  s3 : t.auth.toNat + 10336 ≤ t.mint.toNat
  s4 : t.mint.toNat + (s.readU64 (t.mint + 80)).toNat + 10336 ≤ t.wsolMint.toNat
  s5 : t.wsolMint.toNat + 10336 ≤ t.vaultA.toNat
  s6 : t.vaultA.toNat + 10336 ≤ t.vaultB.toNat
  s7 : t.vaultB.toNat + 10336 ≤ t.userA.toNat
  s8 : t.userA.toNat + 10336 ≤ t.userB.toNat
  s9 : t.userB.toNat + 10336 ≤ t.tok22.toNat
  s10 : t.tok22.toNat ≤ t.tokenProg.toNat
  top : t.tokenProg.toNat + 2 ^ 24 < 2 ^ 64
  lenVA : s.readU64 (t.vaultA + 80) ≤ 10485760
  lenVB : s.readU64 (t.vaultB + 80) ≤ 10485760
  lenUA : s.readU64 (t.userA + 80) ≤ 10485760
  lenUB : s.readU64 (t.userB + 80) ≤ 10485760
  lenW : (s.readU64 (t.wsolMint + 80)).toNat ≤ 10485760

/-- A curve buy of `out` tokens from the pool of `t`, seen from `s` (before) and `s'` (after): the curve was open
and its step and fee are Layer 1's (`net` SOL into the curve, `leg` the leg the fee is on, `fee` split into
`cr` for the creator, `bb` for buyback, `tr` for the treasury); the user paid `net + fee` in wSOL into the SOL
vault and got `out` tokens from the token vault; the pool's record moved by exactly those amounts; nothing else
above the stack changed; and the pool's authority is the address `["auth", pool, bump]` derives unless it signed
(`signer`, under Agave's signer rule: an equation between addresses, not a record of which call carried the
signature). -/
structure Bought (s s' : SvmState) (t : Trade) (gross minOut extra out net leg fee cr bb tr : UInt64) : Prop where
  phase0 : s.readU8 (t.pool + 88 + 257) = phaseCurve
  xOk : (s.readU64 (t.pool + 88 + 216)).toNat + (s.readU64 (t.pool + 88 + 240)).toNat < 2 ^ 64
  yOk : (s.readU64 (t.pool + 88 + 208)).toNat + (s.readU64 (t.pool + 88 + 232)).toNat < 2 ^ 64
  step : BuyMath (s.readU64 (t.pool + 88 + 216) + s.readU64 (t.pool + 88 + 240))
    (s.readU64 (t.pool + 88 + 208) + s.readU64 (t.pool + 88 + 232)) (s.readU64 (t.pool + 88 + 208)) gross
    ((s.readU16 (t.pool + 88 + 260)).toUInt64 + extra) minOut out net leg
  split : SplitMath leg ((s.readU16 (t.pool + 88 + 260)).toUInt64 + extra) (s.readU16 (t.pool + 88 + 262)).toUInt64
    fee cr bb tr
  paidOk : net.toNat + fee.toNat < 2 ^ 64
  resBOk : (s.readU64 (t.pool + 88 + 216)).toNat + net.toNat < 2 ^ 64
  userPaid : (s'.readU64 (t.userB + 152)).toNat + (net + fee).toNat = (s.readU64 (t.userB + 152)).toNat
  vaultGot : (s'.readU64 (t.vaultB + 152)).toNat = (s.readU64 (t.vaultB + 152)).toNat + (net + fee).toNat
  vaultPaid : (s'.readU64 (t.vaultA + 152)).toNat + out.toNat = (s.readU64 (t.vaultA + 152)).toNat
  userGot : (s'.readU64 (t.userA + 152)).toNat = (s.readU64 (t.userA + 152)).toNat + out.toNat
  /-- What the token programs checked: the user's wSOL account and the SOL vault are of the wSOL mint (9 decimals),
  and the signing user may move the amount from the account (its delegate with the allowance, or else its owner);
  the token vault and the user's token account are of the launch's mint (6 decimals). -/
  paidChecked : XferChecked s t.userB t.wsolMint t.vaultB t.user (net + fee) wsolDecimals
  gotChecked : XferMint s t.vaultA t.mint t.userA launchDecimals
  /-- If the accounts paying are native (wrapped SOL), lamports moved with the balances. -/
  lamportsB : NativeAcct s.mem (t.userB + 88) →
    (s'.readU64 (t.userB + 72)).toNat + (net + fee).toNat = (s.readU64 (t.userB + 72)).toNat ∧
    (s'.readU64 (t.vaultB + 72)).toNat = (s.readU64 (t.vaultB + 72)).toNat + (net + fee).toNat
  lamportsA : NativeAcct s.mem (t.vaultA + 88) →
    (s'.readU64 (t.vaultA + 72)).toNat + out.toNat = (s.readU64 (t.vaultA + 72)).toNat ∧
    (s'.readU64 (t.userA + 72)).toNat = (s.readU64 (t.userA + 72)).toNat + out.toNat
  resA : s'.readU64 (t.pool + 88 + 208) = s.readU64 (t.pool + 88 + 208) - out
  resB : s'.readU64 (t.pool + 88 + 216) = s.readU64 (t.pool + 88 + 216) + net
  creatorOwed : (s'.readU64 (t.pool + 88 + 336)).toNat = (s.readU64 (t.pool + 88 + 336)).toNat + cr.toNat
  buybackOwed : (s'.readU64 (t.pool + 88 + 344)).toNat = (s.readU64 (t.pool + 88 + 344)).toNat + bb.toNat
  treasuryOwed : (s'.readU64 (t.pool + 88 + 352)).toNat = (s.readU64 (t.pool + 88 + 352)).toNat + tr.toNat
  fees : (s'.readU64 (t.pool + 88 + 368)).toNat = (s.readU64 (t.pool + 88 + 368)).toNat + fee.toNat
  volume : (s'.readU64 (t.pool + 88 + 360)).toNat = (s.readU64 (t.pool + 88 + 360)).toNat + (net + fee).toNat
  phase : s'.readU8 (t.pool + 88 + 257) =
    if out = s.readU64 (t.pool + 88 + 208) then phaseComplete else phaseCurve
  frame : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → ¬ MayAt s.mem t.userB t.vaultB x →
    ¬ MayAt s.mem t.vaultA t.userA x →
    Outside x (t.pool + 88 + 208) → Outside x (t.pool + 88 + 216) → Outside x (t.pool + 88 + 336) →
    Outside x (t.pool + 88 + 344) → Outside x (t.pool + 88 + 352) → Outside x (t.pool + 88 + 360) →
    Outside x (t.pool + 88 + 368) → x ≠ t.pool + 88 + 257 → s'.mem x = s.mem x
  signer : ∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
    ¬ cs (bytesAt s.mem (t.auth + 8) 32) →
    createProgramAddress [tagBytes tagAuth, bytesAt s.mem (t.pool + 8) 32, ⟨#[s.readU8 (t.pool + 88 + 8)]⟩] pid =
      some (bytesAt s.mem (t.auth + 8) 32)
  stack : s.stackSp.toNat ≤ s'.stackSp.toNat + 1100 ∧ s'.stackSp.toNat ≤ s.stackSp.toNat
  handler : s'.cpiHandler = s.cpiHandler

set_option maxHeartbeats 40000000 in
theorem curveBuy_ok {t : Trade} {gross minOut extra r : UInt64} {s0 s s' : SvmState}
    {P : ByteArray → Prop}
    (o : StackOnly s0 s) (hsp : 1024 ≤ s.stackSp.toNat) (hsp0 : s0.stackSp.toNat ≤ s.stackSp.toNat + 64)
    (hL : TradeLayout s0 t)
    (hkT : key s0 (t.tokenProg + 8) = tokenProgramKey) (hk22 : key s0 (t.tok22 + 8) = token2022Key)
    (hT : TransferSpecAll s0.cpiHandler tokenProgramKey)
    (hT22 : TransferSpec P s0.cpiHandler token2022Key) (hP : MintLocal P s0 t.mint)
    (h : curveBuy t gross minOut extra s = .ok r s') :
    ∃ net leg fee cr bb tr, Bought s0 s' t gross minOut extra r net leg fee cr bb tr ∧
      ∃ L, s'.logs = L ++ event 2 1 (net + fee) r fee := by
  obtain ⟨lmint, hab, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, htop, lva, lvb, lua, lub, lw⟩ := hL
  have hu := t.user.toNat_lt
  -- the addresses, as numbers
  have P8 : (t.pool + 8).toNat = t.pool.toNat + 8 := by lin
  have P88 : (t.pool + 88).toNat = t.pool.toNat + 88 := by lin
  have Pw : ∀ c : UInt64, c.toNat ≤ 400 → (t.pool + 88 + c).toNat = t.pool.toNat + 88 + c.toNat := fun c hc => by
    rw [UInt64.toNat_add, P88]; omega
  have W8 := Pw 8 (by decide)
  have W208 := Pw 208 (by decide)
  have W216 := Pw 216 (by decide)
  have W257 := Pw 257 (by decide)
  have W336 := Pw 336 (by decide)
  have W344 := Pw 344 (by decide)
  have W352 := Pw 352 (by decide)
  have W360 := Pw 360 (by decide)
  have W368 := Pw 368 (by decide)
  have W400 := Pw 400 (by decide)
  simp only [UInt64.reduceToNat] at W8 W208 W216 W257 W336 W344 W352 W360 W368 W400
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
  -- reading the pool in `s` is reading it in `s0`
  have rd0 : ∀ c : UInt64, c.toNat ≤ 400 → s.readU64 (t.pool + 88 + c) = s0.readU64 (t.pool + 88 + c) :=
    fun c hc => o.rd (by rw [Pw c hc]; omega) (by rw [Pw c hc]; omega)
  have rd16 : ∀ c : UInt64, c.toNat ≤ 400 → s.readU16 (t.pool + 88 + c) = s0.readU16 (t.pool + 88 + c) :=
    fun c hc => o.rd16 (by rw [Pw c hc]; omega) (by rw [Pw c hc]; omega)
  unfold curveBuy loadU8 loadU64 loadU16 AccountView.dataPtr AccountView.keyPtr at h
  run_simp at h
  simp only [offPhase, phaseCurve, Launchpad.offResA, Launchpad.offResB, Launchpad.offVirtA, Launchpad.offVirtB,
    offCurveFee, offCurveCreator, Launchpad.offBump, ite_err_ok,
    rd0 208 (by decide), rd0 216 (by decide), rd0 232 (by decide), rd0 240 (by decide),
    rd16 260 (by decide), rd16 262 (by decide), o.2.2 (t.pool + 88 + 257) (by omega)] at h
  obtain ⟨ph, hx, hy, h⟩ := h
  -- the curve step and the fee split
  obtain ⟨⟨out, net, leg⟩, s2, h2, h⟩ := bind_ok h
  have B1 : Hold _ := Launchpad.Verify.curveBuyStep_ok _ _ _ _ _ _ _ _ _ _ _ _ (by omega) h2
  obtain ⟨o2, l2'⟩ := curveBuyStep_stack (by omega) h2
  dsimp only at h
  obtain ⟨⟨fee, cr, bb, tr⟩, s3, h3, h⟩ := bind_ok h
  have S1 : Hold _ := Launchpad.Verify.feeSplit_ok _ _ _ _ _ _ _ _ _ (by have := o2.2.1; omega) h3
  obtain ⟨o3, l3'⟩ := feeSplit_stack (by have := o2.2.1; omega) h3
  dsimp only at h
  obtain ⟨paid, s4, h4, k4⟩ := bind_ok h
  obtain ⟨hpaid, hpaidOk, e4⟩ := Kit.checkedAdd64_ok h4
  subst e4
  obtain rfl : paid = net + fee := UInt64.toNat_inj.mp (by rw [UInt64.toNat_add]; omega)
  simp only [load8_bind] at k4
  obtain ⟨_, t1, h6, k6⟩ := bind_ok k4
  obtain ⟨_, t2, h7, k7⟩ := bind_ok k6
  -- before the calls: as `s0` above its stack
  have O4 : StackOnly s0 s4 := (o.trans o2).trans o3
  have q2 := o2.2.1
  have q3 := o3.2.1
  have q0 := o.2.1
  have hh4 : s4.cpiHandler = s0.cpiHandler := O4.1.handler
  have ab4 : ∀ a : Ptr, s0.stackSp.toNat ≤ a.toNat → a.toNat ≤ t.tokenProg.toNat →
      AboveStack s4.stackSp a := fun a h1 h2 => ⟨by omega, by omega⟩
  have hsB : t.userB.toNat + 217 < 2 ^ 64 := by omega
  have hdB : t.vaultB.toNat + 160 < 2 ^ 64 := by omega
  have hsA : t.vaultA.toNat + 217 < 2 ^ 64 := by omega
  have hdA : t.userA.toNat + 160 < 2 ^ 64 := by omega
  have fr4 : ∀ x : UInt64, s0.stackSp.toNat ≤ x.toNat → s4.mem x = s0.mem x := O4.2.2
  have abs0 : ∀ a : Ptr, s0.stackSp.toNat ≤ a.toNat → a.toNat ≤ t.tokenProg.toNat →
      AboveStack s0.stackSp a := fun a h1 h2 => ⟨by omega, by omega⟩
  -- the user's wSOL to the SOL vault
  obtain ⟨X1, C1⟩ := xfer_plain (P := fun _ => True) (by omega) (ab4 _ (by omega) (by omega))
    (ab4 _ (by omega) (by omega)) (ab4 _ (by omega) (by omega)) (ab4 _ (by omega) (by omega))
    (ab4 _ (by omega) (by omega)) (hh4 ▸ hT)
    (by rw [key_of (by omega) (fun x h1 h2 => O4.2.2 x (by omega))]; exact hkT) (fun e => by have := congrArg UInt64.toNat e; omega)
    ⟨by rw [O4.rd (by omega) (by omega)]; exact lub, by rw [O4.rd (by omega) (by omega)]; exact lvb⟩
    (by rw [O4.rd (by omega) (by omega)]; exact lw) trivial h6
  have q4 := X1.1
  have q5 := X1.2.1
  have hh1 : t1.cpiHandler = s0.cpiHandler := X1.2.2.1.trans hh4
  have ab1 : ∀ a : Ptr, s0.stackSp.toNat ≤ a.toNat → a.toNat ≤ t.tokenProg.toNat →
      AboveStack t1.stackSp a := fun a h1 h2 => ⟨by omega, by omega⟩
  -- a byte clear of the first transfer: as in `s0`
  have m1 : ∀ x : UInt64, s0.stackSp.toNat ≤ x.toNat → Clear x 1 t.userB t.vaultB → t1.mem x = s0.mem x :=
    fun x h0 hc => (X1.mem1 (by omega) hc hsB hdB).trans (O4.2.2 x h0)
  have lo1 : ∀ x : UInt64, s0.stackSp.toNat ≤ x.toNat → x.toNat < t.vaultB.toNat + 72 → t1.mem x = s0.mem x :=
    fun x h0 h1 => m1 x h0 (by clr)
  have lenM : t1.readU64 (t.mint + 80) = s0.readU64 (t.mint + 80) :=
    rd_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))
  have hP1 : MintLocal P t1 t.mint := hP.move lenM (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))
  -- the token vault to the user's token account, signed for the authority
  obtain ⟨X2, C2, D⟩ := xfer_signed (P := P) (K := token2022Key) (by omega) (ab1 _ (by omega) (by omega))
    (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega))
    (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega)) (hh1 ▸ hT22)
    (by rw [key_of (by omega) (fun x h1 h2 => m1 x (by omega) (by clr))]; exact hk22) (fun e => by have := congrArg UInt64.toNat e; omega)
    ⟨by rw [rd_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))]; exact lva,
     by rw [rd_of (by omega) (fun x h1 h2 => m1 x (by omega) (by clr))]; exact lua⟩
    (by rw [lenM]; exact lmint) hP1 h7
  have q6 := X2.1
  have q7 := X2.2.1
  have hh2 : t2.cpiHandler = s0.cpiHandler := X2.2.2.1.trans hh1
  have m2 : ∀ x : UInt64, s0.stackSp.toNat ≤ x.toNat → Clear x 1 t.userB t.vaultB → Clear x 1 t.vaultA t.userA →
      t2.mem x = s0.mem x :=
    fun x h0 c1 c2 => (X2.mem1 (by omega) c2 hsA hdA).trans (m1 x h0 c1)
  -- the pool's record, below every balance: as in `s0` before the tail
  have lo2 : ∀ x : UInt64, s0.stackSp.toNat ≤ x.toNat → x.toNat < t.vaultA.toNat → t2.mem x = s0.mem x :=
    fun x h1 h2 => m2 x h1 (by clr) (by clr)
  have pw2 : ∀ c : UInt64, c.toNat ≤ 400 → t2.readU64 (t.pool + 88 + c) = s0.readU64 (t.pool + 88 + c) :=
    fun c hc => rd_of (by rw [Pw c hc]; omega) (fun x h1 h2 => lo2 x (by rw [Pw c hc] at h1; omega)
      (by rw [Pw c hc] at h2; omega))
  -- the tail
  have hl : ∃ L, s'.logs = L ++ event 2 1 (net + fee) out fee := LastLog.of_run k7
  obtain ⟨rfl, hBn, T208, T216, T336, T344, T352, T368, T360, T257, Tsp, Th, Tf⟩ :=
    buyTail_ok (d := t.pool + 88) (by omega) k7
  rw [pw2 336 (by decide)] at T336
  rw [pw2 344 (by decide)] at T344
  rw [pw2 352 (by decide)] at T352
  rw [pw2 368 (by decide)] at T368
  rw [pw2 360 (by decide)] at T360
  -- above the pool's record: the tail changed nothing
  have hi : ∀ x : UInt64, (t.pool + 88 + 400).toNat ≤ x.toNat → s'.mem x = t2.mem x := by
    intro x hx
    exact Tf x (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega))
      (fun he => by rw [he] at hx; omega)
  have bal : ∀ a : UInt64, t.vaultA.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → s'.readU64 a = t2.readU64 a :=
    fun a h1 h2 => rd_of h2 (fun x hx1 hx2 => hi x (by omega))
  -- words through the second call, the first call, the code before
  have f2 : ∀ a : UInt64, s0.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → Clear a 8 t.vaultA t.userA →
      t2.readU64 a = t1.readU64 a := fun a h0 ha hc => X2.rd (by omega) hc ha hsA hdA
  have f1 : ∀ a : UInt64, s0.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → Clear a 8 t.userB t.vaultB →
      t1.readU64 a = s4.readU64 a := fun a h0 ha hc => X1.rd (by omega) hc ha hsB hdB
  have f0 : ∀ a : UInt64, s0.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → s4.readU64 a = s0.readU64 a :=
    fun a h0 h1 => O4.rd h0 h1
  -- what the calls' paths read, in `s4` and in `s0`
  obtain ⟨pAB, -, pNB⟩ := paths_congr fr4 (abs0 t.userB (by omega) (by omega)) (abs0 t.user (by omega) (by omega))
    (net + fee)
  obtain ⟨-, -, pNA⟩ := paths_congr fr4 (abs0 t.vaultA (by omega) (by omega)) (abs0 t.vaultA (by omega) (by omega)) 0
  obtain ⟨N1, M1⟩ := X1.native (src' := t.vaultA) (by simp only [tokNative]; lin) (by simp only [tokNative]; clr)
    (by simp only [tokNative]; lin) hsB hdB
  have bA : bytesAt t1.mem (t.auth + 8) 32 = bytesAt s0.mem (t.auth + 8) 32 :=
    bytes_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))
  have bP : bytesAt t1.mem (t.pool + 8) 32 = bytesAt s0.mem (t.pool + 8) 32 :=
    bytes_of (by omega) (fun x h1 h2 => lo1 x (by omega) (by omega))
  have bump : s4.readU8 (t.pool + 88 + 8) = s0.readU8 (t.pool + 88 + 8) := O4.rd8 (by omega)
  obtain ⟨CM1, CA1⟩ := C1
  obtain ⟨CM2, -⟩ := C2
  obtain ⟨-, -, -, x1s, x1d, x1n, -, x1f⟩ := X1
  obtain ⟨-, -, -, x2s, x2d, x2n, -, x2f⟩ := X2
  refine ⟨net, leg, fee, cr, bb, tr, {
    phase0 := ph, xOk := hx, yOk := hy, step := B1, split := S1, paidOk := hpaidOk, resBOk := hBn,
    userPaid := ?_, vaultGot := ?_, vaultPaid := ?_, userGot := ?_, paidChecked := ?_, gotChecked := ?_,
    lamportsB := ?_, lamportsA := ?_, resA := T208, resB := T216,
    creatorOwed := T336, buybackOwed := T344, treasuryOwed := T352, fees := T368, volume := T360,
    phase := ?_, frame := ?_, signer := ?_, stack := ?_, handler := ?_ }, hl⟩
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
  · show s'.mem _ = _
    rw [T257, lo2 _ (by omega) (by omega), ph]
  · intro x hx n1 n2 o5 o6 o7 o8 o9 o10 o11 o12
    rw [Tf x o5 o6 o7 o8 o9 o10 o11 o12]
    have n1' : ¬ MayAt s4.mem t.userB t.vaultB x := by
      rwa [mayAt_congr fr4 (abs0 t.userB (by omega) (by omega)) x]
    have n2' : ¬ MayAt t1.mem t.vaultA t.userA x := by
      rw [M1 t.userA, mayAt_congr fr4 (abs0 t.vaultA (by omega) (by omega)) x]; exact n2
    rw [x2f x (by omega) n2', x1f x (by omega) n1', fr4 x hx]
  · intro cs pid hA hn
    have := D cs pid (hh1 ▸ hA) (by rw [bA]; exact hn)
    rwa [bA, bP, bump] at this
  · rw [Tsp]; constructor <;> omega
  · rw [Th]; exact hh2

/-- The surcharge now on the pool at `pool` (what `surchargeNow` computes): from its two parameters and the slots
since its launch slot. -/
def surchargeAt (s : SvmState) (pool : Ptr) : UInt64 :=
  surcharge (s.readU16 (pool + 88 + 264)).toUInt64 (s.readU16 (pool + 88 + 266)).toUInt64
    (if s.slot ≥ s.readU64 (pool + 88 + 312) then s.slot - s.readU64 (pool + 88 + 312) else 0)

/-- Buy: the instruction data held `gross` (more than 0) and `minOut`; the eleven accounts passed `tradeAccounts`;
and the buy is `Bought` at the curve fee plus the surcharge now. -/
theorem buy_ok {a0 progId ixPtr ixLen : Ptr} {s s' : SvmState} {u : Unit} {P : ByteArray → Prop}
    (hsp : 1200 ≤ s.stackSp.toNat)
    (hL : TradeOk s progId (walkTrade s a0) → TradeLayout s (walkTrade s a0))
    (hT : TransferSpecAll s.cpiHandler tokenProgramKey)
    (hT22 : TransferSpec P s.cpiHandler token2022Key) (hP : MintLocal P s (walkTrade s a0).mint)
    (h : buy a0 progId ixPtr ixLen s = .ok u s') :
    17 ≤ ixLen ∧ TradeOk s progId (walkTrade s a0) ∧ 0 < s.readU64 (ixPtr + 1) ∧
    ∃ out net leg fee cr bb tr, Bought s s' (walkTrade s a0) (s.readU64 (ixPtr + 1)) (s.readU64 (ixPtr + 9))
      (surchargeAt s (walkTrade s a0).pool) out net leg fee cr bb tr ∧
      Ends s s' (event 2 1 (net + fee) out fee) := by
  have h0 := h
  unfold buy at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hlen, e1⟩ := require_ok h1
  subst s1
  obtain ⟨t, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨e2, rfl, hok⟩ := tradeAccounts_ok h2
  subst s2
  unfold loadU64 at k2
  simp only [load64_bind] at k2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hg, e3⟩ := require_ok h3
  subst s3
  obtain ⟨e, s4, h4, k4⟩ := bind_ok k3
  have L := hL hok
  have hd : s.stackSp.toNat ≤ (walkTrade s a0).pool.toNat + 88 := by have := L.above; have := L.s1; omega
  have hd' : (walkTrade s a0).pool.toNat + 88 + 512 < 2 ^ 64 := by
    have := L.s2; have := L.s3; have := L.s4; have := L.s5; have := L.s6; have := L.s7; have := L.s8
    have := L.s9; have := L.s10; have := L.top; omega
  have e88 : (AccountView.dataPtr (walkTrade s a0).pool).toNat = (walkTrade s a0).pool.toNat + 88 := by
    unfold AccountView.dataPtr ABI.accDataOffset; rw [UInt64.toNat_add]; simp; omega
  obtain ⟨e4, o4, l4⟩ := surchargeNow_ok (by omega) (by rw [e88]; exact hd) (by rw [e88]; exact hd') h4
  subst e
  obtain ⟨r, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨-, e5⟩ := pure_ok k5
  subst s'
  obtain ⟨net, leg, fee, cr, bb, tr, B, hl⟩ :=
    curveBuy_ok o4 (by have := o4.2.1; omega) (by omega) L hok.tokenProg hok.tok22 hT hT22 hP h5
  refine ⟨UInt64.le_iff_toNat_le.mp (by simpa using hlen), hok,
    UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hg), r, net, leg, fee, cr, bb, tr, B,
    Logs.ends' (logs_buy _ _ _ _) h0 hl⟩

/-- The walk's first eleven accounts, from an input the runtime laid out with eleven accounts, none a duplicate:
where `TradeLayout` says. -/
theorem tradeLayout_of {s : SvmState} {progId : Ptr} (hP' : Spec.InputLaidOut s) (hsp : s.stackSp = 0x200001000)
    (hn' : (nAcc s).toNat = 11) (hok : TradeOk s progId (walkTrade s 0x400000008)) :
    TradeLayout s (walkTrade s 0x400000008) := by
  have nd := hok.nonDup
  simp only [walkTrade, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at nd
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := nd
  have g := fun i (hi : i < 10) (hd : s.readU8 (acc s i) = 0xFF) =>
    acc_spaced hP' (i := i) (j := i + 1) (by omega) (by omega) hd
  have r0 := acc_inRegion hP' (k := 0) (by omega)
  have r10 := acc_inRegion hP' (k := 10) (by omega)
  have len := fun k (hk : k < 11) (hd : s.readU8 (acc s k) = 0xFF) =>
    (hP'.2 k (by unfold nAcc at hn'; omega)).2 (by unfold nAcc at hn'; omega) hd
  have gap := (acc_next hP' (k := 3) (by omega)).2 d3
  unfold Spec.InRegion at r0 r10
  exact ⟨len 3 (by omega) d3,
    by rw [hsp]; simp; exact Nat.le_trans (by decide) r0.1, g 0 (by omega) d0, g 1 (by omega) d1,
    g 2 (by omega) d2, gap, g 4 (by omega) d4, g 5 (by omega) d5, g 6 (by omega) d6, g 7 (by omega) d7,
    g 8 (by omega) d8, Nat.le_trans (Nat.le_add_right _ _) (g 9 (by omega) d9), r10.2,
    UInt64.le_iff_toNat_le.mpr (by have := len 5 (by omega) d5; simp only [UInt64.reduceToNat]; exact this),
    UInt64.le_iff_toNat_le.mpr (by have := len 6 (by omega) d6; simp only [UInt64.reduceToNat]; exact this),
    UInt64.le_iff_toNat_le.mpr (by have := len 7 (by omega) d7; simp only [UInt64.reduceToNat]; exact this),
    UInt64.le_iff_toNat_le.mpr (by have := len 8 (by omega) d8; simp only [UInt64.reduceToNat]; exact this),
    len 4 (by omega) d4⟩

/-- The entrypoint: every successful run whose instruction is Buy (byte 5), on an input the runtime laid out,
from the loader's stack, with SPL Token as specified and Token-2022 as specified for mints with a property `P`
of their own data that the launch's mint (account 3) has. The accounts are the walk's first eleven
(`walkTrade s 0x400000008`: `acc s 0` … `acc s 10`); the instruction data `gross` at byte 1, `minOut` at 9. -/
theorem entrypoint_buy {s s' : SvmState} {u : Unit} {P : ByteArray → Prop}
    (h : Launchpad.entrypoint 0x400000000 s = .ok u s') (hop : opOf s = 5)
    (hP : Spec.InputLaidOut s) (hsp : s.stackSp = 0x200001000)
    (hT : TransferSpecAll s.cpiHandler tokenProgramKey)
    (hT22 : TransferSpec P s.cpiHandler token2022Key) (hPm : MintLocal P s (acc s 3)) :
    nAcc s = 11 ∧ 17 ≤ s.readU64 (ixAt s) ∧ TradeOk s (progIdOf s) (walkTrade s 0x400000008) ∧
    0 < s.readU64 (ixAt s + 8 + 1) ∧
    ∃ out net leg fee cr bb tr, Bought s s' (walkTrade s 0x400000008) (s.readU64 (ixAt s + 8 + 1))
      (s.readU64 (ixAt s + 8 + 9)) (surchargeAt s (acc s 1)) out net leg fee cr bb tr ∧
      Ends s s' (event 2 1 (net + fee) out fee) := by
  have hP' := hP
  entry_intro h hop s hlen hn
  have hn' : (nAcc s).toNat = 11 := by unfold nAcc; rw [hn]; rfl
  have L := fun hok => tradeLayout_of hP' hsp hn' (progId := progIdOf s) hok
  obtain ⟨g0, g1, g2, g3⟩ := buy_ok (by rw [hsp]; decide) L hT hT22 hPm h
  exact ⟨hn, g0, g1, g2, g3⟩

end LaunchpadProofs
