import LaunchpadProofs.Layout
import LaunchpadProofs.Keeps
import LaunchpadProofs.TokenSpec

/-!
# Sweep, whole (Layer 2)

`sweep_ok`: a successful Sweep was given a pool of this program's, the authority, wSOL mint and SOL vault the
pool recorded, Config, and the buyback vault and treasury Config records, and SPL Token; at least one of the
pool's buyback and treasury ledgers was owed; and exactly those amounts left the pool's SOL vault, the buyback
share to the buyback vault and the treasury share to the treasury. The two ledgers are now 0, the pool's and
Config's running totals rose by the amounts, and no other byte above the stack changed. The vault paid out on
a call signed for the pool's authority, which, unless it signed itself, is the address `["auth", pool, bump]`
derives with the program's id.

The vault is wrapped SOL: when it is native (`NativeAcct`), its lamports and the destinations' moved with the
balances, and the theorem says so; the frame leaves out exactly what the token program's transfer may change
(`MayAt`: both balances, both lamports if native, the vault's delegate option and allowance).

Assumed: SPL Token's `TransferChecked` behaves as specified (`TransferSpecAll`, `TokenSpec.lean`: owner or
delegate path, native lamports), and Agave's signer rule
(`Kit.AgaveSigners`) for the last part; the accounts are where the runtime puts them (`SweepLayout`, which
`entrypoint_sweep` derives from `Spec.InputLaidOut`).
-/

namespace LaunchpadProofs

open LeanSVM LeanSVM.CPI Kit Launchpad LeanAmm

set_option linter.unusedSimpArgs false

/-- Address arithmetic on the goal alone: offsets, order and room, on the numbers the words stand for. -/
macro "lin" : tactic => `(tactic| (simp only [Outside, Apart, AboveStack, ne_eq, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow] <;>
  omega))

theorem not_pos_eq_zero {x : UInt64} (h : ¬ x > 0) : x = 0 := by
  apply UInt64.toNat_inj.mp
  have h' : ¬ (0 : UInt64).toNat < x.toNat := fun h'' => h (UInt64.lt_iff_toNat_lt.mpr h'')
  simp at h' ⊢; omega

theorem outside_of {x b : UInt64} (h : x.toNat < b.toNat ∨ b.toNat + 8 ≤ x.toNat) (hb : b.toNat + 8 < 2 ^ 64) :
    Outside x b := by
  unfold Outside
  rcases h with h | h
  · exact Or.inl (UInt64.lt_iff_toNat_lt.mpr h)
  · exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add]; simp; omega))

/-- Address arithmetic: offsets, order and room, on the numbers the words stand for. -/
macro "addr_lin" : tactic => `(tactic| (simp only [Outside, Apart, AboveStack, ne_eq, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow] at * <;>
  omega))

/-- `Clear a w src dst` (the `w` bytes at `a` are none a transfer from `src` to `dst` may change), on the numbers
the addresses stand for. -/
macro "clr" : tactic => `(tactic| (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Miss] <;> lin))

/-- Where the runtime puts Sweep's eight accounts: above the stack (which has the 896 bytes its two calls use),
in order and 10,336 bytes apart (each account's header, data and room to grow), with 16 MiB to spare before
the end of memory; the three token accounts' data within Solana's 10 MiB. -/
structure SweepLayout (s : SvmState) (pool auth mint vb cfg bv tr tp : Ptr) : Prop where
  stack : 896 ≤ s.stackSp.toNat
  above : s.stackSp.toNat ≤ pool.toNat
  s1 : pool.toNat + 10336 ≤ auth.toNat
  s2 : auth.toNat + 10336 ≤ mint.toNat
  s3 : mint.toNat + 10336 ≤ vb.toNat
  s4 : vb.toNat + 10336 ≤ cfg.toNat
  s5 : cfg.toNat + 10336 ≤ bv.toNat
  s6 : bv.toNat + 10336 ≤ tr.toNat
  s7 : tr.toNat + 10336 ≤ tp.toNat
  top : tp.toNat + 2 ^ 24 < 2 ^ 64
  lenVb : s.readU64 (vb + 80) ≤ 10485760
  lenBv : s.readU64 (bv + 80) ≤ 10485760
  lenTr : s.readU64 (tr + 80) ≤ 10485760
  lenMint : (s.readU64 (mint + 80)).toNat ≤ 10485760

@[simp] theorem logs_readU64 (s : SvmState) (l : List String) (a : UInt64) :
    ({ s with logs := l } : SvmState).readU64 a = s.readU64 a := rfl
@[simp] theorem logs_mem (s : SvmState) (l : List String) : ({ s with logs := l } : SvmState).mem = s.mem := rfl
@[simp] theorem logs_stackSp (s : SvmState) (l : List String) :
    ({ s with logs := l } : SvmState).stackSp = s.stackSp := rfl
@[simp] theorem logs_cpiHandler (s : SvmState) (l : List String) :
    ({ s with logs := l } : SvmState).cpiHandler = s.cpiHandler := rfl

/-- Reading a word after writing one: the value written if it is the same word, the old one if they are apart. -/
theorem rd_same (s : SvmState) (a v : UInt64) : (s.writeU64 a v).readU64 a = v := readU64_writeU64_same s a v

theorem rd_apart {s : SvmState} {a b v : UInt64} (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (ha : a.toNat + 8 < 2 ^ 64) (hb : b.toNat + 8 < 2 ^ 64) : (s.writeU64 a v).readU64 b = s.readU64 b :=
  readU64_writeU64_disjoint s a b v (by addr_lin) (by addr_lin) (by addr_lin)

theorem mem_apart {s : SvmState} {a x v : UInt64} (h : Outside x a) (ha : a.toNat + 8 < 2 ^ 64) :
    (s.writeU64 a v).mem x = s.mem x :=
  mem_writeU64_outside s a x v (by addr_lin) h

/-- The tail of a Sweep: the two ledgers cleared, the four running totals raised (none overflowing), the
event; nothing else. The pool's data at `d`, Config's at `c`, the pool's record wholly below Config's. -/
theorem sweepTail_ok {d c B T : UInt64} {t s' : SvmState} {u : Unit}
    (hdc : d.toNat + 400 ≤ c.toNat) (hc : c.toNat + 400 < 2 ^ 64)
    (h : (do
      storeU64 d 344 0
      storeU64 d 352 0
      addAt d offToBuyback B
      addAt d offToTreasury T
      addAt c cBuybackSwept B
      addAt c cTreasurySwept T
      log64 4 B T 0 0 : SolanaM Unit) t = .ok u s') :
    s'.readU64 (d + 344) = 0 ∧ s'.readU64 (d + 352) = 0 ∧
    (s'.readU64 (d + 384)).toNat = (t.readU64 (d + 384)).toNat + B.toNat ∧
    (s'.readU64 (d + 392)).toNat = (t.readU64 (d + 392)).toNat + T.toNat ∧
    (s'.readU64 (c + 368)).toNat = (t.readU64 (c + 368)).toNat + B.toNat ∧
    (s'.readU64 (c + 336)).toNat = (t.readU64 (c + 336)).toNat + T.toNat ∧
    s'.stackSp = t.stackSp ∧ s'.cpiHandler = t.cpiHandler ∧
    ∀ x, Outside x (d + 344) → Outside x (d + 352) → Outside x (d + 384) → Outside x (d + 392) →
      Outside x (c + 368) → Outside x (c + 336) → s'.mem x = t.mem x := by
  unfold storeU64 at h
  obtain ⟨_, t1, h1, h⟩ := bind_ok h; simp only [store64_run, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  obtain ⟨_, t2, h2, h⟩ := bind_ok h; simp only [store64_run, SvmStep.ok.injEq] at h2; obtain ⟨-, rfl⟩ := h2
  obtain ⟨_, t3, h3, h⟩ := bind_ok h; obtain ⟨o3, rfl⟩ := addAt_ok h3
  obtain ⟨_, t4, h4, h⟩ := bind_ok h; obtain ⟨o4, rfl⟩ := addAt_ok h4
  obtain ⟨_, t5, h5, h⟩ := bind_ok h; obtain ⟨o5, rfl⟩ := addAt_ok h5
  obtain ⟨_, t6, h6, h⟩ := bind_ok h; obtain ⟨o6, rfl⟩ := addAt_ok h6
  unfold log64 at h; simp only [log64_run, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h
  simp only [offToBuyback, offToTreasury, cBuybackSwept, cTreasurySwept] at *
  have hd := hdc
  -- the six words, pairwise apart and without overflow
  have a1 : (d + 344).toNat = d.toNat + 344 := by addr_lin
  have a2 : (d + 352).toNat = d.toNat + 352 := by addr_lin
  have a3 : (d + 384).toNat = d.toNat + 384 := by addr_lin
  have a4 : (d + 392).toNat = d.toNat + 392 := by addr_lin
  have a5 : (c + 368).toNat = c.toNat + 368 := by addr_lin
  have a6 : (c + 336).toNat = c.toNat + 336 := by addr_lin
  simp only [logs_readU64, logs_mem, logs_stackSp, logs_cpiHandler]
  simp (disch := first | omega | assumption) only [rd_same, rd_apart, mem_apart, stackSp_writeU64,
    cpiHandler_writeU64] at o3 o4 o5 o6 ⊢
  refine ⟨trivial, trivial, by rw [UInt64.toNat_add]; omega, by rw [UInt64.toNat_add]; omega,
    by rw [UInt64.toNat_add]; omega, by rw [UInt64.toNat_add]; omega, trivial, trivial,
    fun x h1 h2 h3 h4 h5 h6 => ?_⟩
  simp (disch := first | omega | assumption) only [mem_apart]

/-- What a successful Sweep checked and did (`s` before, `s'` after). -/
structure SweepDone (s s' : SvmState) (progId pool auth mint vb cfg bv tr tp : Ptr) : Prop where
  /-- None of the eight accounts is a duplicate. -/
  nonDup : ∀ a ∈ [pool, auth, mint, vb, cfg, bv, tr, tp], s.readU8 a = 0xFF
  poolOk : PoolOk s pool progId
  cfgWritable : s.readU8 (cfg + 2) ≠ 0
  cfgOk : ConfigOk s cfg progId
  tokenProg : key s (tp + 8) = tokenProgramKey
  /-- The authority, wSOL mint and SOL vault are the pool's; the two destinations are Config's. -/
  authRec : key s (pool + 88 + 176) = key s (auth + 8)
  mintRec : key s (pool + 88 + 48) = key s (mint + 8)
  vaultRec : key s (pool + 88 + 112) = key s (vb + 8)
  buybackRec : key s (cfg + 88 + 176) = key s (bv + 8)
  treasuryRec : key s (cfg + 88 + 80) = key s (tr + 8)
  /-- Something was owed. -/
  owed : 0 < s.readU64 (pool + 88 + 344) ∨ 0 < s.readU64 (pool + 88 + 352)
  /-- What the token program checked of each payment it made: the vault and the destination are of the wSOL
  mint, which is initialized with 9 decimals; for the first, also that the pool's authority may move the amount
  from the vault (`AuthOk`: its delegate with the allowance, or else its owner). -/
  checkedBuyback : 0 < s.readU64 (pool + 88 + 344) →
    XferChecked s vb mint bv auth (s.readU64 (pool + 88 + 344)) wsolDecimals
  checkedTreasury : 0 < s.readU64 (pool + 88 + 352) → XferMint s vb mint tr wsolDecimals
  /-- Exactly the two ledgers left the vault, each to its destination. -/
  vaultPaid : (s'.readU64 (vb + 152)).toNat + (s.readU64 (pool + 88 + 344)).toNat +
    (s.readU64 (pool + 88 + 352)).toNat = (s.readU64 (vb + 152)).toNat
  toBuyback : (s'.readU64 (bv + 152)).toNat = (s.readU64 (bv + 152)).toNat + (s.readU64 (pool + 88 + 344)).toNat
  toTreasury : (s'.readU64 (tr + 152)).toNat = (s.readU64 (tr + 152)).toNat + (s.readU64 (pool + 88 + 352)).toNat
  /-- If the vault is native (wrapped SOL), the same amounts of lamports moved. -/
  lamports : NativeAcct s.mem (vb + 88) →
    (s'.readU64 (vb + 72)).toNat + (s.readU64 (pool + 88 + 344)).toNat + (s.readU64 (pool + 88 + 352)).toNat =
      (s.readU64 (vb + 72)).toNat ∧
    (s'.readU64 (bv + 72)).toNat = (s.readU64 (bv + 72)).toNat + (s.readU64 (pool + 88 + 344)).toNat ∧
    (s'.readU64 (tr + 72)).toNat = (s.readU64 (tr + 72)).toNat + (s.readU64 (pool + 88 + 352)).toNat
  /-- The ledgers are cleared and the running totals raised by the amounts. -/
  buybackOwed : s'.readU64 (pool + 88 + 344) = 0
  treasuryOwed : s'.readU64 (pool + 88 + 352) = 0
  poolToBuyback : (s'.readU64 (pool + 88 + 384)).toNat =
    (s.readU64 (pool + 88 + 384)).toNat + (s.readU64 (pool + 88 + 344)).toNat
  poolToTreasury : (s'.readU64 (pool + 88 + 392)).toNat =
    (s.readU64 (pool + 88 + 392)).toNat + (s.readU64 (pool + 88 + 352)).toNat
  cfgBuyback : (s'.readU64 (cfg + 88 + 368)).toNat =
    (s.readU64 (cfg + 88 + 368)).toNat + (s.readU64 (pool + 88 + 344)).toNat
  cfgTreasury : (s'.readU64 (cfg + 88 + 336)).toNat =
    (s.readU64 (cfg + 88 + 336)).toNat + (s.readU64 (pool + 88 + 352)).toNat
  /-- Nothing else above the stack changed: no byte outside what the two transfers may change (`MayAt`) and the
  six record words. -/
  frame : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
    ¬ MayAt s.mem vb bv x → ¬ MayAt s.mem vb tr x →
    Outside x (pool + 88 + 344) → Outside x (pool + 88 + 352) → Outside x (pool + 88 + 384) →
    Outside x (pool + 88 + 392) → Outside x (cfg + 88 + 368) → Outside x (cfg + 88 + 336) → s'.mem x = s.mem x
  /-- The vault paid out on a call signed for the pool's authority: unless the authority itself signed, it is
  the address `["auth", pool, bump]` derives with the program's id. -/
  signer : ∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
    ¬ cs (bytesAt s.mem (auth + 8) 32) →
    createProgramAddress [tagBytes tagAuth, bytesAt s.mem (pool + 8) 32, ⟨#[s.readU8 (pool + 88 + 8)]⟩] pid =
      some (bytesAt s.mem (auth + 8) 32)
  /-- Only memory and the stack pointer changed (the CPI handler, the clock and the epoch are as they were), and
  the event `4 toBuyback toTreasury 0 0` was appended to the logs. -/
  ends : Ends s s' (event 4 (s.readU64 (pool + 88 + 344)) (s.readU64 (pool + 88 + 352)) 0 0)
  /-- The stack pointer fell by at most two transfers' frames. -/
  stack : s.stackSp.toNat ≤ s'.stackSp.toNat + 896 ∧ s'.stackSp.toNat ≤ s.stackSp.toNat

theorem sweep_ok {progId pool auth mint vb cfg bv tr tp : Ptr} {s s' : SvmState} {u : Unit}
    (w1 : Spec.nextAcc s pool = auth) (w2 : Spec.nextAcc s auth = mint) (w3 : Spec.nextAcc s mint = vb)
    (w4 : Spec.nextAcc s vb = cfg) (w5 : Spec.nextAcc s cfg = bv) (w6 : Spec.nextAcc s bv = tr)
    (w7 : Spec.nextAcc s tr = tp)
    (hL : (∀ a ∈ [pool, auth, mint, vb, cfg, bv, tr, tp], s.readU8 a = 0xFF) →
      SweepLayout s pool auth mint vb cfg bv tr tp)
    (hT : TransferSpecAll s.cpiHandler tokenProgramKey)
    (h : sweep pool progId s = .ok u s') : SweepDone s s' progId pool auth mint vb cfg bv tr tp := by
  have h0 := h
  unfold sweep nextDistinct AccountView.requireNonDup Launchpad.checkPool checkConfig requireRecorded
    requireInConfig checkTokenProg AccountView.isWritable AccountView.ownerPtr AccountView.dataLen
    AccountView.dataPtr AccountView.keyPtr loadU64 loadU8 at h
  run_simp at h
  simp only [w1, w2, w3, w4, w5, w6, w7, ite_err_ok, ABI.nonDupMarker, Launchpad.offMagic, cMagic,
    Launchpad.offAuth, Launchpad.offMintB, Launchpad.offVaultB, cBuybackVault, cTreasury, offBuybackOwed,
    offTreasuryOwed, Launchpad.offBump, UInt64.add_zero, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    at h
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, pw, po, pl, pm, cw, co, cl, cm, ⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, ra, rm, rv, rb, rt,
    hown, h⟩ := h
  have hkey : key s (tp + 8) = tokenProgramKey := by
    simp only [beq_iff_eq] at k0 k1 k2 k3; simp only [key, tokenProgramKey, k0, k1, k2, k3]
  have nd : ∀ a ∈ [pool, auth, mint, vb, cfg, bv, tr, tp], s.readU8 a = 0xFF := by
    intro a ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact n0 | exact n1 | exact n2 | exact n3 | exact n4 | exact n5 | exact n6 | exact n7
  obtain ⟨hst, hab, l1, l2, l3, l4, l5, l6, l7, htop, lvb, lbv, ltr, lmint⟩ := hL nd
  generalize hB : s.readU64 (pool + 88 + 344) = B at h hown ⊢
  generalize hTr : s.readU64 (pool + 88 + 352) = T at h hown ⊢
  generalize hb : s.mem (pool + 88 + 8) = bump at h
  have ab : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ tp.toNat → ∀ sp : UInt64, sp.toNat ≤ s.stackSp.toNat →
      AboveStack sp a := fun a h1 h2 sp h3 => ⟨by omega, by omega⟩
  have abP : ∀ sp : UInt64, sp.toNat ≤ s.stackSp.toNat → AboveStack sp (pool + 8) := fun sp h3 =>
    ⟨by rw [UInt64.toNat_add]; simp; omega, by rw [UInt64.toNat_add]; simp; omega⟩
  have ne1 : vb ≠ bv := fun e => by subst e; omega
  have ne2 : vb ≠ tr := fun e => by subst e; omega
  have hvb : vb.toNat + 217 < 2 ^ 64 := by omega
  have hbv : bv.toNat + 160 < 2 ^ 64 := by omega
  have htr : tr.toNat + 160 < 2 ^ 64 := by omega
  -- the second transfer, from any state the first left (or `s` itself)
  have step2 : ∀ t1 t2 : SvmState, ∀ v : Unit, Xfer s t1 vb bv auth B →
      tokenTransferCheckedSigned tp vb mint tr auth T wsolDecimals tagAuth (pool + 8) bump t1 = .ok v t2 →
      Xfer t1 t2 vb tr auth T ∧ XferChecked t1 vb mint tr auth T wsolDecimals ∧
      (∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners t1.cpiHandler cs pid →
        ¬ cs (bytesAt t1.mem (auth + 8) 32) →
        createProgramAddress [tagBytes tagAuth, bytesAt t1.mem (pool + 8) 32, ⟨#[bump]⟩] pid =
          some (bytesAt t1.mem (auth + 8) 32)) := by
    intro t1 t2 v X h2
    obtain ⟨xa, xb, xc, -⟩ := id X
    have rd1 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → Clear a 8 vb bv →
        t1.readU64 a = s.readU64 a :=
      fun a h0 ha hc => Xfer.rd X h0 hc ha hvb hbv
    refine xfer_signed (by omega) (ab _ (by omega) (by omega) _ xb) (ab _ (by omega) (by omega) _ xb)
      (ab _ (by omega) (by omega) _ xb) (ab _ (by omega) (by omega) _ xb) (ab _ (by omega) (by omega) _ xb)
      (abP _ xb) (xc ▸ hT) ?_ ne2 ⟨?_, ?_⟩ ?_ trivial h2
    · rw [← hkey]; unfold key
      rw [rd1 (tp + 8) (by lin) (by lin) (by clr), rd1 (tp + 8 + 8) (by lin) (by lin) (by clr),
        rd1 (tp + 8 + 16) (by lin) (by lin) (by clr), rd1 (tp + 8 + 24) (by lin) (by lin) (by clr)]
    · rw [rd1 (vb + 80) (by lin) (by lin) (by clr)]; exact lvb
    · rw [rd1 (tr + 80) (by lin) (by lin) (by clr)]; exact ltr
    · rw [rd1 (mint + 80) (by lin) (by lin) (by clr)]; exact lmint
  have sp0 : s.stackSp.toNat ≤ s.stackSp.toNat := Nat.le_refl _
  have main : ∃ t1 t2 : SvmState, Xfer s t1 vb bv auth B ∧ Xfer t1 t2 vb tr auth T ∧
      (do
        storeU64 (pool + 88) 344 0
        storeU64 (pool + 88) 352 0
        addAt (pool + 88) offToBuyback B
        addAt (pool + 88) offToTreasury T
        addAt (cfg + 88) cBuybackSwept B
        addAt (cfg + 88) cTreasurySwept T
        log64 4 B T 0 0 : SolanaM Unit) t2 = .ok u s' ∧
      (∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
        ¬ cs (bytesAt s.mem (auth + 8) 32) →
        createProgramAddress [tagBytes tagAuth, bytesAt s.mem (pool + 8) 32, ⟨#[bump]⟩] pid =
          some (bytesAt s.mem (auth + 8) 32)) ∧
      (0 < B → XferChecked s vb mint bv auth B wsolDecimals) ∧
      (0 < T → XferMint t1 vb mint tr wsolDecimals) := by
    by_cases hBp : B > 0
    · rw [ite_eq_left hBp] at h
      obtain ⟨_, t1, h1, h⟩ := bind_ok h
      obtain ⟨X1, C1, D⟩ := xfer_signed (by omega) (ab _ (by omega) (by omega) _ sp0)
        (ab _ (by omega) (by omega) _ sp0) (ab _ (by omega) (by omega) _ sp0) (ab _ (by omega) (by omega) _ sp0)
        (ab _ (by omega) (by omega) _ sp0) (abP _ sp0) hT hkey ne1 ⟨lvb, lbv⟩ lmint trivial h1
      by_cases hTp : T > 0
      · rw [ite_eq_left hTp] at h
        obtain ⟨_, t2, h2, h⟩ := bind_ok h
        obtain ⟨X2, C2, -⟩ := step2 t1 t2 _ X1 h2
        exact ⟨t1, t2, X1, X2, h, D, fun _ => C1, fun _ => C2.1⟩
      · rw [ite_eq_right hTp] at h
        have : T = 0 := not_pos_eq_zero hTp
        subst this
        exact ⟨t1, t1, X1, Xfer.refl _ _ _ _, h, D, fun _ => C1, fun h0 => absurd h0 (by decide)⟩
    · rw [ite_eq_right hBp] at h
      have hB0 : B = 0 := not_pos_eq_zero hBp
      subst hB0
      have hTp : T > 0 := hown.resolve_left (by decide)
      rw [ite_eq_left hTp] at h
      obtain ⟨_, t2, h2, h⟩ := bind_ok h
      obtain ⟨X2, C2, D⟩ := step2 s t2 _ (Xfer.refl _ _ _ _) h2
      exact ⟨s, t2, Xfer.refl _ _ _ _, X2, h, D, fun h0 => absurd h0 (by decide), fun _ => C2.1⟩
  obtain ⟨t1, t2, X1, X2, ht, D, CB, CT⟩ := main
  have hl : ∃ L, s'.logs = L ++ event 4 B T 0 0 := LastLog.of_run ht
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, -, tf⟩ := sweepTail_ok (by lin) (by lin) ht
  have spA := X1.1
  have spB := X1.2.1
  have spC := X2.1
  have spD := X2.2.1
  have sp1 : t1.stackSp.toNat ≤ s.stackSp.toNat := X1.2.1
  have rdX1 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → Clear a 8 vb bv →
      t1.readU64 a = s.readU64 a :=
    fun a h0 ha hc => Xfer.rd X1 h0 hc ha hvb hbv
  have rdX2 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → Clear a 8 vb tr →
      t2.readU64 a = t1.readU64 a :=
    fun a h0 ha hc => Xfer.rd X2 (by omega) hc ha hvb htr
  have rdT : ∀ a : UInt64, a.toNat + 8 < 2 ^ 64 →
      (∀ k : UInt64, k.toNat < 8 → Outside (a + k) (pool + 88 + 344) ∧ Outside (a + k) (pool + 88 + 352) ∧
        Outside (a + k) (pool + 88 + 384) ∧ Outside (a + k) (pool + 88 + 392) ∧
        Outside (a + k) (cfg + 88 + 368) ∧ Outside (a + k) (cfg + 88 + 336)) → s'.readU64 a = t2.readU64 a :=
    fun a _ hk => readU64_congr fun k hk' => by
      have := hk k (by have := UInt64.lt_iff_toNat_lt.mp hk'; simpa using this)
      exact tf _ this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2.1 this.2.2.2.2.2
  -- the token accounts' words are apart from the six record words
  have rdTacc : ∀ a : UInt64, a = vb + 152 ∨ a = bv + 152 ∨ a = tr + 152 ∨ a = vb + 72 ∨ a = bv + 72 ∨
      a = tr + 72 → s'.readU64 a = t2.readU64 a := by
    intro a ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact rdT _ (by lin) fun k hk => ⟨outside_of (by lin) (by lin),
      outside_of (by lin) (by lin), outside_of (by lin) (by lin),
      outside_of (by lin) (by lin), outside_of (by lin) (by lin),
      outside_of (by lin) (by lin)⟩
  obtain ⟨N1, M1⟩ := X1.native (src' := vb) (by simp only [tokNative]; lin) (by simp only [tokNative]; clr)
    (by simp only [tokNative]; lin) hvb hbv
  obtain ⟨-, -, -, x1s, x1d, x1n, -, x1f⟩ := X1
  obtain ⟨-, -, -, x2s, x2d, x2n, -, x2f⟩ := X2
  -- a record word: untouched by both transfers
  have recw : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → Clear a 8 vb bv →
      Clear a 8 vb tr → t2.readU64 a = s.readU64 a :=
    fun a h0 ha h1 h2 => (rdX2 a h0 ha h2).trans (rdX1 a h0 ha h1)
  have bv1 : t2.readU64 (bv + 152) = t1.readU64 (bv + 152) := rdX2 _ (by lin) (by lin) (by clr)
  have tr1 : t1.readU64 (tr + 152) = s.readU64 (tr + 152) := rdX1 _ (by lin) (by lin) (by clr)
  have bvl : t2.readU64 (bv + 72) = t1.readU64 (bv + 72) := rdX2 _ (by lin) (by lin) (by clr)
  have trl : t1.readU64 (tr + 72) = s.readU64 (tr + 72) := rdX1 _ (by lin) (by lin) (by clr)
  subst hB hTr
  refine ⟨nd, ⟨⟨po, pl, pm⟩, pw⟩, cw, ⟨co, cl, cm⟩, hkey, ra, rm, rv, rb, rt, hown, CB, fun hp => ?_, ?_, ?_, ?_,
    fun hn => ?_, e1, e2, ?_, ?_, ?_, ?_, ?_, ?_, Logs.ends' (logs_sweep _ _) h0 hl,
    ⟨by rw [e7]; omega, by rw [e7]; omega⟩⟩
  · refine (CT hp).back (fun x hx => x1f x ?_ ?_) (by lin) (by lin) (by lin)
    · unfold LaunchpadProofs.In at hx; simp only [UInt64.toNat_add, UInt64.reduceToNat] at hx; omega
    · intro hm; unfold MayAt LaunchpadProofs.In at hm; unfold LaunchpadProofs.In at hx
      simp only [UInt64.toNat_add, UInt64.reduceToNat] at hm hx; omega
  · rw [rdTacc _ (Or.inl rfl)]; omega
  · rw [rdTacc _ (Or.inr (Or.inl rfl)), bv1, x1d]
  · rw [rdTacc _ (Or.inr (Or.inr (Or.inl rfl))), x2d, tr1]
  · obtain ⟨a1, a2⟩ := x1n hn
    obtain ⟨b1, b2⟩ := x2n (N1.mpr hn)
    refine ⟨?_, ?_, ?_⟩
    · rw [rdTacc _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; omega
    · rw [rdTacc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), bvl, a2]
    · rw [rdTacc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), b2, trl]
  · rw [e3, recw _ (by lin) (by lin) (by clr) (by clr)]
  · rw [e4, recw _ (by lin) (by lin) (by clr) (by clr)]
  · rw [e5, recw _ (by lin) (by lin) (by clr) (by clr)]
  · rw [e6, recw _ (by lin) (by lin) (by clr) (by clr)]
  · intro x hx m1 m2 o4 o5 o6 o7 o8 o9
    rw [tf x o4 o5 o6 o7 o8 o9, x2f x (by omega) (by rw [M1 tr]; exact m2), x1f x hx m1]
  · intro cs pid hA hn
    have : s.readU8 (pool + 88 + 8) = bump := hb
    rw [this]; exact D cs pid hA hn

/-- The entrypoint: every successful run whose instruction is Sweep (byte 12), on an input the runtime laid out
(`Spec.InputLaidOut`), from the stack the loader gives (`0x200001000`), with SPL Token behaving as specified (`TransferSpecAll`): it
is `SweepDone` of the input walk's first eight accounts. -/
theorem entrypoint_sweep {s s' : SvmState} {u : Unit}
    (h : Launchpad.entrypoint 0x400000000 s = .ok u s') (hop : opOf s = 12)
    (hP : Spec.InputLaidOut s) (hsp : s.stackSp = 0x200001000)
    (hT : TransferSpecAll s.cpiHandler tokenProgramKey) :
    nAcc s = 8 ∧ 1 ≤ s.readU64 (ixAt s) ∧
      SweepDone s s' (progIdOf s) (acc s 0) (acc s 1) (acc s 2) (acc s 3) (acc s 4) (acc s 5)
      (acc s 6) (acc s 7) := by
  have hP' := hP
  entry_intro h hop s hlen hn
  have hn' : (nAcc s).toNat = 8 := by unfold nAcc; rw [hn]; rfl
  refine ⟨hn, hlen, sweep_ok (u := u) (acc_succ s 0).symm (acc_succ s 1).symm (acc_succ s 2).symm (acc_succ s 3).symm
    (acc_succ s 4).symm (acc_succ s 5).symm (acc_succ s 6).symm ?_ hT ?_⟩
  · intro nd
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at nd
    obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := nd
    have g := fun i (hi : i < 7) (hd : s.readU8 (acc s i) = 0xFF) =>
      acc_spaced hP' (i := i) (j := i + 1) (by omega) (by omega) hd
    have r7 := acc_inRegion hP' (k := 7) (by omega)
    have r0 := acc_inRegion hP' (k := 0) (by omega)
    have len := fun k (hk : k < 8) (hd : s.readU8 (acc s k) = 0xFF) =>
      (hP'.2 k (by unfold nAcc at hn'; omega)).2 (by unfold nAcc at hn'; omega) hd
    unfold Spec.InRegion at r0 r7
    refine ⟨by rw [hsp]; decide, by rw [hsp]; simp; omega, g 0 (by omega) d0, g 1 (by omega) d1, g 2 (by omega) d2,
      g 3 (by omega) d3, g 4 (by omega) d4, g 5 (by omega) d5, g 6 (by omega) d6, by omega, ?_, ?_, ?_, ?_⟩
    · exact UInt64.le_iff_toNat_le.mpr (by have := len 3 (by omega) d3; simp only [UInt64.reduceToNat]; exact this)
    · exact UInt64.le_iff_toNat_le.mpr (by have := len 5 (by omega) d5; simp only [UInt64.reduceToNat]; exact this)
    · exact UInt64.le_iff_toNat_le.mpr (by have := len 6 (by omega) d6; simp only [UInt64.reduceToNat]; exact this)
    · exact len 2 (by omega) d2
  · exact h

end LaunchpadProofs
