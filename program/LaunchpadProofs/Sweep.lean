import LaunchpadProofs.Layout

/-!
# Sweep, whole (Layer 2)

`sweep_ok`: a successful Sweep was given a pool of this program's, the authority, wSOL mint and SOL vault the
pool recorded, Config, and the buyback vault and treasury Config records, and SPL Token; at least one of the
pool's buyback and treasury ledgers was owed; and exactly those amounts left the pool's SOL vault, the buyback
share to the buyback vault and the treasury share to the treasury. The two ledgers are now 0, the pool's and
Config's running totals rose by the amounts, and no other byte above the stack changed. The vault paid out on
a call signed for the pool's authority, which, unless it signed itself, is the address `["auth", pool, bump]`
derives with the program's id.

Assumed: SPL Token's `TransferChecked` behaves as specified (`Kit.TransferCheckedSpec`), and Agave's signer rule
(`Kit.AgaveSigners`) for the last part; the accounts are where the runtime puts them (`SweepLayout`, which
`entrypoint_sweep` derives from `Spec.InputLaidOut`).
-/

namespace LaunchpadProofs

open LeanSVM LeanSVM.CPI Kit Launchpad LeanAmm

set_option linter.unusedSimpArgs false

/-- A token transfer of `amt` from `src`'s balance to `dst`'s, seen from the state before (`s`) and after (`t`):
the stack pointer went down by at most 448, the call handler is the same, the balances moved by exactly `amt`,
and no other byte above the stack changed. Holds with `amt = 0` of not calling at all. -/
def Xfer (s t : SvmState) (src dst : Ptr) (amt : UInt64) : Prop :=
  s.stackSp.toNat ≤ t.stackSp.toNat + 448 ∧ t.stackSp.toNat ≤ s.stackSp.toNat ∧ t.cpiHandler = s.cpiHandler ∧
  (t.readU64 (src + 152)).toNat + amt.toNat = (s.readU64 (src + 152)).toNat ∧
  (t.readU64 (dst + 152)).toNat = (s.readU64 (dst + 152)).toNat + amt.toNat ∧
  ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → Outside x (src + 152) → Outside x (dst + 152) → t.mem x = s.mem x

theorem Xfer.refl (s : SvmState) (src dst : Ptr) : Xfer s s src dst 0 :=
  ⟨by omega, Nat.le_refl _, rfl, by simp, by simp, fun _ _ _ _ => rfl⟩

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

/-- A word an `Xfer` did not touch (above the stack, apart from both balances) reads the same after it. -/
theorem Xfer.rd {s t : SvmState} {src dst amt a : UInt64} (X : Xfer s t src dst amt)
    (h0 : s.stackSp.toNat ≤ a.toNat) (h1 : a.toNat + 8 ≤ (src + 152).toNat ∨ (src + 152).toNat + 8 ≤ a.toNat)
    (h2 : a.toNat + 8 ≤ (dst + 152).toNat ∨ (dst + 152).toNat + 8 ≤ a.toNat) (ha : a.toNat + 8 < 2 ^ 64)
    (hs : (src + 152).toNat + 8 < 2 ^ 64) (hd : (dst + 152).toNat + 8 < 2 ^ 64) :
    t.readU64 a = s.readU64 a :=
  readU64_congr fun k hk => by
    have hk' := UInt64.lt_iff_toNat_lt.mp hk
    have e : (a + k).toNat = a.toNat + k.toNat := by rw [UInt64.toNat_add]; simp at hk'; omega
    simp at hk'
    exact X.2.2.2.2.2 _ (by omega) (outside_of (by omega) hs) (outside_of (by omega) hd)

/-- Address arithmetic: offsets, order and room, on the numbers the words stand for. -/
macro "addr_lin" : tactic => `(tactic| (simp only [Outside, Apart, AboveStack, ne_eq, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow] at * <;>
  omega))

/-- A signed `TransferChecked` through SPL Token, as an `Xfer`; and, under Agave's signer rule, unless the
caller holds the authority's signature, the seeds derive the authority. -/
theorem xfer_signed {tp src mint dst pda ks : Ptr} {amt : UInt64} {dec : UInt8} {tag : UInt32} {bump : UInt8}
    {s t : SvmState} {u : Unit} (hsp : 448 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hsrc : AboveStack s.stackSp src) (hmint : AboveStack s.stackSp mint)
    (hdst : AboveStack s.stackSp dst) (hpda : AboveStack s.stackSp pda) (hks : AboveStack s.stackSp ks)
    (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey) (hprog : key s (tp + 8) = tokenProgramKey)
    (hap : Apart (src + 152) (dst + 152))
    (hmax : s.readU64 (src + 80) ≤ 10485760 ∧ s.readU64 (dst + 80) ≤ 10485760)
    (h : tokenTransferCheckedSigned tp src mint dst pda amt dec tag ks bump s = .ok u t) :
    Xfer s t src dst amt ∧
    (∀ (cs : ByteArray → Prop) (progId : ByteArray), AgaveSigners s.cpiHandler cs progId →
      ¬ cs (bytesAt s.mem (pda + 8) 32) →
      createProgramAddress [tagBytes tag, bytesAt s.mem ks 32, ⟨#[bump]⟩] progId =
        some (bytesAt s.mem (pda + 8) 32)) := by
  obtain ⟨⟨-, -, -, -, hs, hle, hd, -, fr⟩, hder, hsp', hh⟩ :=
    tokenTransferCheckedSigned_ok hsp htp hsrc hmint hdst hpda hks hT hprog hap hmax (fun _ _ => trivial) h
  have e : t.stackSp.toNat + 448 = s.stackSp.toNat := by
    rw [hsp', UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  exact ⟨⟨by omega, by omega, hh, by omega, hd, fun x hx h1 h2 => fr x (Or.inr hx) h1 h2⟩, hder⟩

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
  /-- Exactly the two ledgers left the vault, each to its destination. -/
  vaultPaid : (s'.readU64 (vb + 152)).toNat + (s.readU64 (pool + 88 + 344)).toNat +
    (s.readU64 (pool + 88 + 352)).toNat = (s.readU64 (vb + 152)).toNat
  toBuyback : (s'.readU64 (bv + 152)).toNat = (s.readU64 (bv + 152)).toNat + (s.readU64 (pool + 88 + 344)).toNat
  toTreasury : (s'.readU64 (tr + 152)).toNat = (s.readU64 (tr + 152)).toNat + (s.readU64 (pool + 88 + 352)).toNat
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
  /-- Nothing else above the stack changed. -/
  frame : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
    Outside x (vb + 152) → Outside x (bv + 152) → Outside x (tr + 152) →
    Outside x (pool + 88 + 344) → Outside x (pool + 88 + 352) → Outside x (pool + 88 + 384) →
    Outside x (pool + 88 + 392) → Outside x (cfg + 88 + 368) → Outside x (cfg + 88 + 336) → s'.mem x = s.mem x
  /-- The vault paid out on a call signed for the pool's authority: unless the authority itself signed, it is
  the address `["auth", pool, bump]` derives with the program's id. -/
  signer : ∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
    ¬ cs (bytesAt s.mem (auth + 8) 32) →
    createProgramAddress [tagBytes tagAuth, bytesAt s.mem (pool + 8) 32, ⟨#[s.readU8 (pool + 88 + 8)]⟩] pid =
      some (bytesAt s.mem (auth + 8) 32)

theorem sweep_ok {progId pool auth mint vb cfg bv tr tp : Ptr} {s s' : SvmState} {u : Unit}
    (w1 : Spec.nextAcc s pool = auth) (w2 : Spec.nextAcc s auth = mint) (w3 : Spec.nextAcc s mint = vb)
    (w4 : Spec.nextAcc s vb = cfg) (w5 : Spec.nextAcc s cfg = bv) (w6 : Spec.nextAcc s bv = tr)
    (w7 : Spec.nextAcc s tr = tp)
    (hL : (∀ a ∈ [pool, auth, mint, vb, cfg, bv, tr, tp], s.readU8 a = 0xFF) →
      SweepLayout s pool auth mint vb cfg bv tr tp)
    (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey)
    (h : sweep pool progId s = .ok u s') : SweepDone s s' progId pool auth mint vb cfg bv tr tp := by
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
  obtain ⟨hst, hab, l1, l2, l3, l4, l5, l6, l7, htop, lvb, lbv, ltr⟩ := hL nd
  generalize hB : s.readU64 (pool + 88 + 344) = B at h hown ⊢
  generalize hTr : s.readU64 (pool + 88 + 352) = T at h hown ⊢
  generalize hb : s.mem (pool + 88 + 8) = bump at h
  have ab : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ tp.toNat → ∀ sp : UInt64, sp.toNat ≤ s.stackSp.toNat →
      AboveStack sp a := fun a h1 h2 sp h3 => ⟨by omega, by omega⟩
  have abP : ∀ sp : UInt64, sp.toNat ≤ s.stackSp.toNat → AboveStack sp (pool + 8) := fun sp h3 =>
    ⟨by rw [UInt64.toNat_add]; simp; omega, by rw [UInt64.toNat_add]; simp; omega⟩
  -- the second transfer, from any state the first left (or `s` itself)
  have step2 : ∀ t1 t2 : SvmState, ∀ v : Unit, Xfer s t1 vb bv B →
      tokenTransferCheckedSigned tp vb mint tr auth T wsolDecimals tagAuth (pool + 8) bump t1 = .ok v t2 →
      Xfer t1 t2 vb tr T ∧
      (∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners t1.cpiHandler cs pid →
        ¬ cs (bytesAt t1.mem (auth + 8) 32) →
        createProgramAddress [tagBytes tagAuth, bytesAt t1.mem (pool + 8) 32, ⟨#[bump]⟩] pid =
          some (bytesAt t1.mem (auth + 8) 32)) := by
    intro t1 t2 v X h2
    obtain ⟨xa, xb, xc, -, -, -⟩ := id X
    have rd1 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 →
        (a.toNat + 8 ≤ (vb + 152).toNat ∨ (vb + 152).toNat + 8 ≤ a.toNat) →
        (a.toNat + 8 ≤ (bv + 152).toNat ∨ (bv + 152).toNat + 8 ≤ a.toNat) → t1.readU64 a = s.readU64 a :=
      fun a h0 ha h1 h2 => Xfer.rd X h0 h1 h2 ha (by lin) (by lin)
    refine xfer_signed (by omega) (ab _ (by omega) (by omega) _ xb) (ab _ (by omega) (by omega) _ xb)
      (ab _ (by omega) (by omega) _ xb) (ab _ (by omega) (by omega) _ xb) (ab _ (by omega) (by omega) _ xb)
      (abP _ xb) (xc ▸ hT) ?_ (by lin) ⟨?_, ?_⟩ h2
    · rw [← hkey]; unfold key
      rw [rd1 (tp + 8) (by lin) (by lin) (by lin) (by lin), rd1 (tp + 8 + 8) (by lin) (by lin) (by lin) (by lin),
        rd1 (tp + 8 + 16) (by lin) (by lin) (by lin) (by lin), rd1 (tp + 8 + 24) (by lin) (by lin) (by lin) (by lin)]
    · rw [rd1 (vb + 80) (by lin) (by lin) (by lin) (by lin)]; exact lvb
    · rw [rd1 (tr + 80) (by lin) (by lin) (by lin) (by lin)]; exact ltr
  have sp0 : s.stackSp.toNat ≤ s.stackSp.toNat := Nat.le_refl _
  have main : ∃ t1 t2 : SvmState, Xfer s t1 vb bv B ∧ Xfer t1 t2 vb tr T ∧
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
          some (bytesAt s.mem (auth + 8) 32)) := by
    by_cases hBp : B > 0
    · rw [ite_eq_left hBp] at h
      obtain ⟨_, t1, h1, h⟩ := bind_ok h
      obtain ⟨X1, D⟩ := xfer_signed (by omega) (ab _ (by omega) (by omega) _ sp0) (ab _ (by omega) (by omega) _ sp0)
        (ab _ (by omega) (by omega) _ sp0) (ab _ (by omega) (by omega) _ sp0) (ab _ (by omega) (by omega) _ sp0)
        (abP _ sp0) hT hkey (by lin) ⟨lvb, lbv⟩ h1
      by_cases hTp : T > 0
      · rw [ite_eq_left hTp] at h
        obtain ⟨_, t2, h2, h⟩ := bind_ok h
        exact ⟨t1, t2, X1, (step2 t1 t2 _ X1 h2).1, h, D⟩
      · rw [ite_eq_right hTp] at h
        have : T = 0 := not_pos_eq_zero hTp
        subst this
        exact ⟨t1, t1, X1, Xfer.refl _ _ _, h, D⟩
    · rw [ite_eq_right hBp] at h
      have hB0 : B = 0 := not_pos_eq_zero hBp
      subst hB0
      have hTp : T > 0 := hown.resolve_left (by decide)
      rw [ite_eq_left hTp] at h
      obtain ⟨_, t2, h2, h⟩ := bind_ok h
      obtain ⟨X2, D⟩ := step2 s t2 _ (Xfer.refl _ _ _) h2
      exact ⟨s, t2, Xfer.refl _ _ _, X2, h, D⟩
  obtain ⟨t1, t2, X1, X2, ht, D⟩ := main
  obtain ⟨e1, e2, e3, e4, e5, e6, -, -, tf⟩ := sweepTail_ok (by lin) (by lin) ht
  have sp1 : t1.stackSp.toNat ≤ s.stackSp.toNat := X1.2.1
  have rdX1 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 →
      (a.toNat + 8 ≤ (vb + 152).toNat ∨ (vb + 152).toNat + 8 ≤ a.toNat) →
      (a.toNat + 8 ≤ (bv + 152).toNat ∨ (bv + 152).toNat + 8 ≤ a.toNat) → t1.readU64 a = s.readU64 a :=
    fun a h0 ha h1 h2 => Xfer.rd X1 h0 h1 h2 ha (by lin) (by lin)
  have rdX2 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 →
      (a.toNat + 8 ≤ (vb + 152).toNat ∨ (vb + 152).toNat + 8 ≤ a.toNat) →
      (a.toNat + 8 ≤ (tr + 152).toNat ∨ (tr + 152).toNat + 8 ≤ a.toNat) → t2.readU64 a = t1.readU64 a :=
    fun a h0 ha h1 h2 => Xfer.rd X2 (by omega) h1 h2 ha (by lin) (by lin)
  have rdT : ∀ a : UInt64, a.toNat + 8 < 2 ^ 64 →
      (∀ k : UInt64, k.toNat < 8 → Outside (a + k) (pool + 88 + 344) ∧ Outside (a + k) (pool + 88 + 352) ∧
        Outside (a + k) (pool + 88 + 384) ∧ Outside (a + k) (pool + 88 + 392) ∧
        Outside (a + k) (cfg + 88 + 368) ∧ Outside (a + k) (cfg + 88 + 336)) → s'.readU64 a = t2.readU64 a :=
    fun a _ hk => readU64_congr fun k hk' => by
      have := hk k (by have := UInt64.lt_iff_toNat_lt.mp hk'; simpa using this)
      exact tf _ this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2.1 this.2.2.2.2.2
  -- the three balances are apart from the six record words
  have rdTbal : ∀ a : UInt64, a = vb + 152 ∨ a = bv + 152 ∨ a = tr + 152 → s'.readU64 a = t2.readU64 a := by
    intro a ha
    rcases ha with rfl | rfl | rfl <;>
    exact rdT _ (by lin) fun k hk => ⟨outside_of (by lin) (by lin),
      outside_of (by lin) (by lin), outside_of (by lin) (by lin),
      outside_of (by lin) (by lin), outside_of (by lin) (by lin),
      outside_of (by lin) (by lin)⟩
  obtain ⟨-, -, -, x1s, x1d, x1f⟩ := X1
  obtain ⟨-, -, -, x2s, x2d, x2f⟩ := X2
  -- a record word: untouched by both transfers
  have recw : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 →
      (a.toNat + 8 ≤ (vb + 152).toNat ∨ (vb + 152).toNat + 8 ≤ a.toNat) →
      (a.toNat + 8 ≤ (bv + 152).toNat ∨ (bv + 152).toNat + 8 ≤ a.toNat) →
      (a.toNat + 8 ≤ (tr + 152).toNat ∨ (tr + 152).toNat + 8 ≤ a.toNat) → t2.readU64 a = s.readU64 a :=
    fun a h0 ha h1 h2 h3 => (rdX2 a h0 ha h1 h3).trans (rdX1 a h0 ha h1 h2)
  have bv1 : t2.readU64 (bv + 152) = t1.readU64 (bv + 152) := rdX2 _ (by lin) (by lin) (by lin) (by lin)
  have tr1 : t1.readU64 (tr + 152) = s.readU64 (tr + 152) := rdX1 _ (by lin) (by lin) (by lin) (by lin)
  subst hB hTr
  refine ⟨nd, ⟨⟨po, pl, pm⟩, pw⟩, cw, ⟨co, cl, cm⟩, hkey, ra, rm, rv, rb, rt, hown, ?_, ?_, ?_, e1, e2, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [rdTbal _ (Or.inl rfl)]; omega
  · rw [rdTbal _ (Or.inr (Or.inl rfl)), bv1, x1d]
  · rw [rdTbal _ (Or.inr (Or.inr rfl)), x2d, tr1]
  · rw [e3, recw _ (by lin) (by lin) (by lin) (by lin) (by lin)]
  · rw [e4, recw _ (by lin) (by lin) (by lin) (by lin) (by lin)]
  · rw [e5, recw _ (by lin) (by lin) (by lin) (by lin) (by lin)]
  · rw [e6, recw _ (by lin) (by lin) (by lin) (by lin) (by lin)]
  · intro x hx o1 o2 o3 o4 o5 o6 o7 o8 o9
    rw [tf x o4 o5 o6 o7 o8 o9, x2f x (by omega) o1 o3, x1f x hx o1 o2]
  · intro cs pid hA hn
    have : s.readU8 (pool + 88 + 8) = bump := hb
    rw [this]; exact D cs pid hA hn

/-- The entrypoint: every successful run whose instruction is Sweep (byte 12), on an input the runtime laid out
(`Spec.InputLaidOut`), from the stack the loader gives (`0x200001000`), with SPL Token behaving as specified: it
is `SweepDone` of the input walk's first eight accounts. -/
theorem entrypoint_sweep {s s' : SvmState} {u : Unit}
    (h : Launchpad.entrypoint 0x400000000 s = .ok u s') (hop : opOf s = 12)
    (hP : Spec.InputLaidOut s) (hsp : s.stackSp = 0x200001000)
    (hT : TransferCheckedSpec s.cpiHandler tokenProgramKey) :
    nAcc s = 8 ∧ SweepDone s s' (progIdOf s) (acc s 0) (acc s 1) (acc s 2) (acc s 3) (acc s 4) (acc s 5)
      (acc s 6) (acc s 7) := by
  have hP' := hP
  entry_intro h hop s hlen hn
  have hn' : (nAcc s).toNat = 8 := by unfold nAcc; rw [hn]; rfl
  refine ⟨hn, sweep_ok (u := u) (acc_succ s 0).symm (acc_succ s 1).symm (acc_succ s 2).symm (acc_succ s 3).symm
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
      g 3 (by omega) d3, g 4 (by omega) d4, g 5 (by omega) d5, g 6 (by omega) d6, by omega, ?_, ?_, ?_⟩
    · exact UInt64.le_iff_toNat_le.mpr (by have := len 3 (by omega) d3; simp only [UInt64.reduceToNat]; exact this)
    · exact UInt64.le_iff_toNat_le.mpr (by have := len 5 (by omega) d5; simp only [UInt64.reduceToNat]; exact this)
    · exact UInt64.le_iff_toNat_le.mpr (by have := len 6 (by omega) d6; simp only [UInt64.reduceToNat]; exact this)
  · exact h

end LaunchpadProofs
