import LaunchpadProofs.Sweep
import LaunchpadProofs.Admin

/-!
# Claim, whole (Layer 2)

`claim_ok`: a successful Claim was signed by the creator the pool records, paid to a wSOL account the creator
owns, from the pool's SOL vault, of exactly what the pool owed the creator (more than 0); the ledger is now 0,
the pool's and Config's running totals of creator payouts rose by it, and no other byte above the stack
changed except what the token program's transfer may change (`MayAt`: if the vault is native, the two
accounts' lamports moved by the same amount, and the theorem says so; the vault's delegate fields). The pool's
authority, which the vault belongs to, is the address `["auth", pool, bump]` derives unless it signed (`signer`). Assumed: SPL Token's
`TransferChecked` as `TransferSpecAll` describes it.
-/

namespace LaunchpadProofs

open LeanSVM LeanSVM.CPI Kit Launchpad LeanAmm

set_option linter.unusedSimpArgs false

structure ClaimLayout (s : SvmState) (creator pool auth mint vb dest tp cfg : Ptr) : Prop where
  stack : 448 ≤ s.stackSp.toNat
  above : s.stackSp.toNat ≤ creator.toNat
  s1 : creator.toNat + 10336 ≤ pool.toNat
  s2 : pool.toNat + 10336 ≤ auth.toNat
  s3 : auth.toNat + 10336 ≤ mint.toNat
  s4 : mint.toNat + 10336 ≤ vb.toNat
  s5 : vb.toNat + 10336 ≤ dest.toNat
  s6 : dest.toNat + 10336 ≤ tp.toNat
  s7 : tp.toNat + 10336 ≤ cfg.toNat
  top : cfg.toNat + 2 ^ 24 < 2 ^ 64
  lenVb : s.readU64 (vb + 80) ≤ 10485760
  lenDest : s.readU64 (dest + 80) ≤ 10485760
  lenMint : (s.readU64 (mint + 80)).toNat ≤ 10485760

/-- What a successful Claim checked and did. -/
structure ClaimDone (s s' : SvmState) (progId creator pool auth mint vb dest tp cfg : Ptr) : Prop where
  nonDup : ∀ a ∈ [creator, pool, auth, mint, vb, dest, tp, cfg], s.readU8 a = 0xFF
  signed : s.readU8 (creator + 1) ≠ 0
  poolOk : PoolOk s pool progId
  cfgWritable : s.readU8 (cfg + 2) ≠ 0
  cfgOk : ConfigOk s cfg progId
  tokenProg : key s (tp + 8) = tokenProgramKey
  authRec : key s (pool + 88 + 176) = key s (auth + 8)
  mintRec : key s (pool + 88 + 48) = key s (mint + 8)
  vaultRec : key s (pool + 88 + 112) = key s (vb + 8)
  /-- The signer is the creator the pool records, and the destination is a wSOL account the creator owns. -/
  creatorRec : key s (pool + 88 + 280) = key s (creator + 8)
  destWsol : WsolAccount s dest
  destOwner : key s (dest + 88 + 32) = key s (creator + 8)
  owed : 0 < s.readU64 (pool + 88 + 336)
  /-- What the token program checked: the vault and the creator's account are of the wSOL mint, initialized,
  9 decimals; the pool's authority may move the amount from the vault (its delegate, or else its owner). -/
  checked : XferChecked s vb mint dest auth (s.readU64 (pool + 88 + 336)) wsolDecimals
  /-- Exactly what was owed moved from the vault to the creator's account. -/
  vaultPaid : (s'.readU64 (vb + 152)).toNat + (s.readU64 (pool + 88 + 336)).toNat = (s.readU64 (vb + 152)).toNat
  creatorPaid : (s'.readU64 (dest + 152)).toNat =
    (s.readU64 (dest + 152)).toNat + (s.readU64 (pool + 88 + 336)).toNat
  /-- If the vault is native (wrapped SOL), the same amount of lamports moved. -/
  lamports : NativeAcct s.mem (vb + 88) →
    (s'.readU64 (vb + 72)).toNat + (s.readU64 (pool + 88 + 336)).toNat = (s.readU64 (vb + 72)).toNat ∧
    (s'.readU64 (dest + 72)).toNat = (s.readU64 (dest + 72)).toNat + (s.readU64 (pool + 88 + 336)).toNat
  owedNow : s'.readU64 (pool + 88 + 336) = 0
  poolPaid : (s'.readU64 (pool + 88 + 376)).toNat =
    (s.readU64 (pool + 88 + 376)).toNat + (s.readU64 (pool + 88 + 336)).toNat
  cfgPaid : (s'.readU64 (cfg + 88 + 344)).toNat =
    (s.readU64 (cfg + 88 + 344)).toNat + (s.readU64 (pool + 88 + 336)).toNat
  frame : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → ¬ MayAt s.mem vb dest x →
    Outside x (pool + 88 + 336) → Outside x (pool + 88 + 376) → Outside x (cfg + 88 + 344) → s'.mem x = s.mem x
  signer : ∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
    ¬ cs (bytesAt s.mem (auth + 8) 32) →
    createProgramAddress [tagBytes tagAuth, bytesAt s.mem (pool + 8) 32, ⟨#[s.readU8 (pool + 88 + 8)]⟩] pid =
      some (bytesAt s.mem (auth + 8) 32)
  /-- Only memory and the stack pointer changed (the CPI handler, the clock and the epoch are as they were), and
  the event `5 owed 0 0 0` was appended to the logs. -/
  ends : Ends s s' (event 5 (s.readU64 (pool + 88 + 336)) 0 0 0)
  /-- The stack pointer fell by at most one transfer's frame. -/
  stack : s.stackSp.toNat ≤ s'.stackSp.toNat + 448 ∧ s'.stackSp.toNat ≤ s.stackSp.toNat

theorem claimTail_ok {d c O : UInt64} {t s' : SvmState} {u : Unit}
    (hdc : c.toNat + 400 ≤ d.toNat ∨ d.toNat + 400 ≤ c.toNat) (hd : d.toNat + 400 < 2 ^ 64)
    (hc : c.toNat + 400 < 2 ^ 64)
    (h : (do
      storeU64 d 336 0
      addAt d offCreatorPaid O
      addAt c cCreatorPaid O
      log64 5 O 0 0 0 : SolanaM Unit) t = .ok u s') :
    s'.readU64 (d + 336) = 0 ∧
    (s'.readU64 (d + 376)).toNat = (t.readU64 (d + 376)).toNat + O.toNat ∧
    (s'.readU64 (c + 344)).toNat = (t.readU64 (c + 344)).toNat + O.toNat ∧
    (∀ x, Outside x (d + 336) → Outside x (d + 376) → Outside x (c + 344) → s'.mem x = t.mem x) ∧
    s'.stackSp = t.stackSp := by
  unfold storeU64 at h
  obtain ⟨_, t1, h1, h⟩ := bind_ok h; simp only [store64_run, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  obtain ⟨_, t3, h3, h⟩ := bind_ok h; obtain ⟨o3, rfl⟩ := addAt_ok h3
  obtain ⟨_, t5, h5, h⟩ := bind_ok h; obtain ⟨o5, rfl⟩ := addAt_ok h5
  unfold log64 at h; simp only [log64_run, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h
  simp only [offCreatorOwed, offCreatorPaid, cCreatorPaid] at *
  have a1 : (d + 336).toNat = d.toNat + 336 := by addr_lin
  have a3 : (d + 376).toNat = d.toNat + 376 := by addr_lin
  have a5 : (c + 344).toNat = c.toNat + 344 := by addr_lin
  simp only [logs_readU64, logs_mem, logs_stackSp, logs_cpiHandler]
  simp (disch := first | omega | assumption) only [rd_same, rd_apart, mem_apart] at o3 o5 ⊢
  refine ⟨trivial, by rw [UInt64.toNat_add]; omega, by rw [UInt64.toNat_add]; omega, fun x h1 h2 h3 => ?_, rfl⟩
  simp (disch := first | omega | assumption) only [mem_apart]

theorem claim_ok {progId creator pool auth mint vb dest tp cfg : Ptr} {s s' : SvmState} {u : Unit}
    (w1 : Spec.nextAcc s creator = pool) (w2 : Spec.nextAcc s pool = auth) (w3 : Spec.nextAcc s auth = mint)
    (w4 : Spec.nextAcc s mint = vb) (w5 : Spec.nextAcc s vb = dest) (w6 : Spec.nextAcc s dest = tp)
    (w7 : Spec.nextAcc s tp = cfg)
    (hL : (∀ a ∈ [creator, pool, auth, mint, vb, dest, tp, cfg], s.readU8 a = 0xFF) →
      ClaimLayout s creator pool auth mint vb dest tp cfg)
    (hT : TransferSpecAll s.cpiHandler tokenProgramKey)
    (h : claim creator progId s = .ok u s') : ClaimDone s s' progId creator pool auth mint vb dest tp cfg := by
  have h0 := h
  unfold claim nextDistinct AccountView.requireNonDup Launchpad.checkPool checkConfig requireRecorded
    checkTokenProg checkWsolAccount isWsol keyIs AccountView.isWritable AccountView.isSigner AccountView.ownerPtr
    AccountView.dataLen AccountView.dataPtr AccountView.keyPtr loadU64 loadU8 at h
  run_simp at h
  simp only [w1, w2, w3, w4, w5, w6, w7, ite_err_ok, ABI.nonDupMarker, Launchpad.offMagic, cMagic,
    Launchpad.offAuth, Launchpad.offMintB, Launchpad.offVaultB, offCreator, offCreatorOwed, Launchpad.offBump,
    UInt64.add_zero, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, sg, pw, po, pl, pm, cw, co, cl, cm, ⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, ra, rm, rv,
    rc, ⟨⟨⟨q0, q1⟩, q2⟩, q3⟩, dl, ⟨⟨⟨m0, m1⟩, m2⟩, m3⟩, di, dow, hown, h⟩ := h
  simp only [beq_iff_eq] at k0 k1 k2 k3 q0 q1 q2 q3 m0 m1 m2 m3
  have hkey : key s (tp + 8) = tokenProgramKey := by simp only [key, tokenProgramKey, k0, k1, k2, k3]
  have hw : WsolAccount s dest :=
    ⟨by simp only [key, tokenProgramKey, q0, q1, q2, q3], dl, by simp only [key, wsolKey, m0, m1, m2, m3], di⟩
  have nd : ∀ a ∈ [creator, pool, auth, mint, vb, dest, tp, cfg], s.readU8 a = 0xFF := by
    intro a ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact n0 | exact n1 | exact n2 | exact n3 | exact n4 | exact n5 | exact n6 | exact n7
  obtain ⟨hst, hab, l1, l2, l3, l4, l5, l6, l7, htop, lvb, ldst, lmint⟩ := hL nd
  generalize hO : s.readU64 (pool + 88 + 336) = O at h hown ⊢
  generalize hb : s.mem (pool + 88 + 8) = bump at h
  have sp0 : s.stackSp.toNat ≤ s.stackSp.toNat := Nat.le_refl _
  have ab : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ cfg.toNat → AboveStack s.stackSp a :=
    fun a h1 h2 => ⟨h1, by omega⟩
  have abP : AboveStack s.stackSp (pool + 8) :=
    ⟨by rw [UInt64.toNat_add]; simp; omega, by rw [UInt64.toNat_add]; simp; omega⟩
  obtain ⟨_, t1, h1, ht⟩ := bind_ok h
  have hvb : vb.toNat + 217 < 2 ^ 64 := by omega
  have hdst : dest.toNat + 160 < 2 ^ 64 := by omega
  obtain ⟨X1, C1, D⟩ := xfer_signed hst (ab _ (by omega) (by omega)) (ab _ (by omega) (by omega))
    (ab _ (by omega) (by omega)) (ab _ (by omega) (by omega)) (ab _ (by omega) (by omega)) abP hT hkey
    (fun e => by subst e; omega) ⟨lvb, ldst⟩ lmint trivial h1
  have hl : ∃ L, s'.logs = L ++ event 5 O 0 0 0 := LastLog.of_run ht
  obtain ⟨e1, e3, e5, tf, e7⟩ := claimTail_ok (by lin) (by lin) (by lin) ht
  have spA := X1.1
  have spB := X1.2.1
  have rdX1 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → Clear a 8 vb dest →
      t1.readU64 a = s.readU64 a :=
    fun a h0 ha hc => Xfer.rd X1 h0 hc ha hvb hdst
  have rdT : ∀ a : UInt64, a = vb + 152 ∨ a = dest + 152 ∨ a = vb + 72 ∨ a = dest + 72 →
      s'.readU64 a = t1.readU64 a := by
    intro a ha
    rcases ha with rfl | rfl | rfl | rfl <;>
    exact readU64_congr fun k hk => by
      have hk' : k.toNat < 8 := by have := UInt64.lt_iff_toNat_lt.mp hk; simpa using this
      exact tf _ (outside_of (by lin) (by lin)) (outside_of (by lin) (by lin)) (outside_of (by lin) (by lin))
  obtain ⟨-, -, -, x1s, x1d, x1n, -, x1f⟩ := X1
  subst hO
  refine ⟨nd, sg, ⟨⟨po, pl, pm⟩, pw⟩, cw, ⟨co, cl, cm⟩, hkey, ra, rm, rv, rc, hw, dow, hown, C1, ?_, ?_,
    fun hn => ?_, e1, ?_, ?_, ?_, ?_, Logs.ends' (logs_claim _ _) h0 hl, ⟨by rw [e7]; omega, by rw [e7]; omega⟩⟩
  · rw [rdT _ (Or.inl rfl)]; exact x1s
  · rw [rdT _ (Or.inr (Or.inl rfl))]; exact x1d
  · obtain ⟨a1, a2⟩ := x1n hn
    exact ⟨by rw [rdT _ (Or.inr (Or.inr (Or.inl rfl)))]; exact a1, by rw [rdT _ (Or.inr (Or.inr (Or.inr rfl)))]; exact a2⟩
  · rw [e3, rdX1 _ (by lin) (by lin) (by clr)]
  · rw [e5, rdX1 _ (by lin) (by lin) (by clr)]
  · intro x hx m o3 o4 o5
    rw [tf x o3 o4 o5, x1f x hx m]
  · intro cs pid hA hn
    have : s.readU8 (pool + 88 + 8) = bump := hb
    rw [this]; exact D cs pid hA hn

/-- The entrypoint: every successful run whose instruction is Claim (byte 13), on an input the runtime laid out,
from the loader's stack, with SPL Token as specified. -/
theorem entrypoint_claim {s s' : SvmState} {u : Unit}
    (h : Launchpad.entrypoint 0x400000000 s = .ok u s') (hop : opOf s = 13)
    (hP : Spec.InputLaidOut s) (hsp : s.stackSp = 0x200001000)
    (hT : TransferSpecAll s.cpiHandler tokenProgramKey) :
    nAcc s = 8 ∧ 1 ≤ s.readU64 (ixAt s) ∧ ClaimDone s s' (progIdOf s) (acc s 0) (acc s 1) (acc s 2) (acc s 3) (acc s 4) (acc s 5)
      (acc s 6) (acc s 7) := by
  have hP' := hP
  entry_intro h hop s hlen hn
  have hn' : (nAcc s).toNat = 8 := by unfold nAcc; rw [hn]; rfl
  refine ⟨hn, hlen, claim_ok (u := u) (acc_succ s 0).symm (acc_succ s 1).symm (acc_succ s 2).symm (acc_succ s 3).symm
    (acc_succ s 4).symm (acc_succ s 5).symm (acc_succ s 6).symm ?_ hT h⟩
  intro nd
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
    g 3 (by omega) d3, g 4 (by omega) d4, g 5 (by omega) d5, g 6 (by omega) d6, by omega, ?_, ?_, len 3 (by omega) d3⟩
  · exact UInt64.le_iff_toNat_le.mpr (by have := len 4 (by omega) d4; simp only [UInt64.reduceToNat]; exact this)
  · exact UInt64.le_iff_toNat_le.mpr (by have := len 5 (by omega) d5; simp only [UInt64.reduceToNat]; exact this)

end LaunchpadProofs
