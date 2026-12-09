import LaunchpadProofs.Invoke
import LaunchpadProofs.Signers

set_option launchpad.aomega true

/-!
# InitConfig, whole (Layer 2)

`createConfig_ok`: the System program's `Allocate` of 384 bytes, then its `Assign` to this program, each signed
for Config. Config was writable and empty before; after, its owner is this program, its length 384 and its data
zero, and nothing else at or above the stack pointer changed.

`initConfig_ok`, for the accounts the input walk gives (`walkInit`: the authority, Config, the program, its
ProgramData, the global authority, the wSOL mint, the buyback vault, the LEAN mint, the burn account, the treasury,
the keeper, the System program, SPL Token, Token-2022). A successful initialization checked `InitOk`, in the state
it began in: none of the accounts is a duplicate; the authority signed and is the program's upgrade authority (the
program account is the upgradeable loader's, points at the ProgramData given, which records the authority);
the System program, SPL Token, Token-2022 and the wSOL mint are those; Config was writable and empty; the global
authority and Config did not sign; the LEAN mint is a Token-2022 mint, initialized, that passed `checkMint`'s
extension policy (`AmmProofs.MintHarmless`); the buyback vault holds wSOL and the burn account LEAN, each a token account of the global authority, empty, with no delegate and no close authority
(`VaultOk`); the treasury is an SPL Token account of wSOL.

The global authority is the address `["auth", config, authBump]` derives, and Config the address
`["config", bump]` derives (`createConfig_pda`), each unless the caller held its signature (Agave's signer rule;
`Signers.lean` says how to instantiate the clause). Several Configs, one per bump, remain possible, each only by the
program's upgrade authority. The state `t` the three System calls left differs from the state before, at and above the stack pointer, only in
Config's owner (this program), length (384) and data (zero); the state after is exactly `initedConfig` of `t`:
the magic, the layout version, the two bumps, the admin, keeper, treasury, LEAN mint, buyback vault, burn account
and global authority, and the default parameters.

Assumed: the System program's `Allocate`, `Assign` and zero-byte `Allocate` change only their account's record
(`AllocateSpec`, `AssignSpec`, `Kit.AllocateZeroSpec`; lean-svm's model meets the first two); the input laid out
as the runtime does (`InitLayout`, which `entrypoint_initConfig` derives from `Spec.InputLaidOut` and instruction
data of at most 10 KiB). Not stated: that Config's address is `["config", bump]` (the specs do not model the
signer check of `Allocate` and `Assign`), and the logs and clock of `t`.
-/

namespace LaunchpadProofs

open LeanSVM LeanSVM.CPI Kit Launchpad LeanAmm

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 8000000 in
/-- `createConfig`, when it succeeds: the System program's `Allocate` of 384 bytes, then its `Assign` to this
program, both signed for Config. Config was writable and empty before; after, its owner is this program, its
length 384 and its data zero; nothing else at or above the stack pointer changed. -/
theorem createConfig_ok {sys cfg progId : Ptr} {bump : UInt8} {s s' : SvmState} {u : Unit}
    (hsp : 1000 ≤ s.stackSp.toNat) (hS : AboveStack s.stackSp sys) (hC : AboveStack s.stackSp cfg)
    (P2' : progId.toNat + 64 < 2 ^ 64)
    (hSC : cfg.toNat + 10336 ≤ sys.toNat) (hPC : cfg.toNat + 10336 ≤ progId.toNat)
    (hsys : key s (sys + 8) = (0, 0, 0, 0)) (hAl : AllocateSpec s.cpiHandler) (hAs : AssignSpec s.cpiHandler)
    (h : createConfig sys cfg progId bump s = .ok u s') :
    s'.stackSp = s.stackSp - 776 ∧ s'.cpiHandler = s.cpiHandler ∧ s.mem (cfg + 2) ≠ 0 ∧ s.readU64 (cfg + 80) = 0 ∧
    key s' (cfg + 40) = key s progId ∧ s'.readU64 (cfg + 80) = 384 ∧
    (∀ i : UInt64, i.toNat < 384 → s'.mem (cfg + 88 + i) = 0) ∧
    (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (x.toNat < cfg.toNat + 40 ∨ cfg.toNat + 72 ≤ x.toNat) →
      (x.toNat < cfg.toNat + 80 ∨ cfg.toNat + 472 ≤ x.toNat) → s'.mem x = s.mem x) := by
  unfold createConfig setAcc configSigner storeU64 storeU8 storeU32 stackAlloc at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceMul, bind_assoc', UInt64.mul_zero] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  have hbN : (s.stackSp - 120).toNat + 120 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hbR : (s.stackSp - 120).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := hS; omega
  generalize hb : s.stackSp - 120 = b at *
  repeat
    first
    | (obtain ⟨_, _, h1, h⟩ := bind_ok h
       first
       | (simp only [rawStoreU64, rawStoreU8, rawStoreU32, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1)
       | (simp only [pure_apply, SvmStep.ok.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1))
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨t0, ht0, h1⟩ : ∃ t0, t0 = _ ∧ cpiExec sys b 1 (b + 72) 12 (b + 56) t0 = .ok _ s1 := ⟨_, rfl, h1⟩
  have T0sp : t0.stackSp = b := by subst ht0; rfl
  have T0h : t0.cpiHandler = s.cpiHandler := by subst ht0; rfl
  have T0m : ∀ x : UInt64, x.toNat < b.toNat ∨ b.toNat + 120 ≤ x.toNat → t0.mem x = s.mem x := by
    intro x hx; subst ht0
    simp (disch := frame_disch) only [m_w64_out, m_w8_out, m_w32_out]
    try rfl
  have T0acc : t0.readU64 b = cfg := by
    subst ht0; rw [← UInt64.add_zero b]; simp only [UInt64.add_assoc, UInt64.reduceAdd]
    simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have T0op : memReadU32 t0.mem (b + 72) = 8 := by
    subst ht0; unfold memReadU32; simp only [UInt64.add_assoc, UInt64.reduceAdd]
    simp (disch := frame_disch) only [m_w64_off, m_w32_b0, m_w32_b1, m_w32_b2, m_w32_b3]
    decide
  have T0sp' : memReadU64 t0.mem (b + 76) = 384 := by
    subst ht0; rw [memRead64]; simp (disch := frame_disch) only [readU64_writeU64_same]
  clear ht0
  obtain ⟨S1, S2⟩ := hS; obtain ⟨C1, C2⟩ := hC
  obtain ⟨t1, H1, Sp1, F1, D1, M1, I1⟩ := cpiExec_ok (Or.inl rfl) (by rw [T0sp]; omega)
    (by rw [T0sp]; exact ⟨by omega, S2⟩) (by rw [T0sp]; omega)
    (by simp only [accsFrom, UInt64.reduceToNat, List.mem_singleton, forall_eq, T0acc, T0sp]; exact ⟨by omega, C2⟩) h1
  rw [T0sp] at Sp1 F1 D1 M1 I1
  simp only [infosFrom, accsFrom, T0acc, UInt64.reduceToNat] at D1
  obtain ⟨Q1, inv1, hinv1, HQ1, E1⟩ := invoke_ok' I1
  rw [D1] at hinv1
  rw [H1, T0h] at HQ1
  -- the System program's Allocate
  have es : (sys + 8).toNat = sys.toNat + 8 := by lin
  have k1 : key { mem := t1.mem } (sys + 8) = (0, 0, 0, 0) := by
    show key t1 (sys + 8) = _
    rw [← hsys]
    have a1 : key t1 (sys + 8) = key t0 (sys + 8) := key_of (p := sys + 8) (by omega) fun x a _ => F1 x (Or.inr (by omega))
    have a2 : key t0 (sys + 8) = key s (sys + 8) := key_of (p := sys + 8) (by omega) fun x a _ => T0m x (Or.inr (by omega))
    rw [a1, a2]
  have e72 : ∀ k : UInt64, k.toNat ≤ 16 → (b + 72 + k).toNat = b.toNat + 72 + k.toNat := fun k hk => by lin
  have op1 : memReadU32 t1.mem (b + 72) = 8 := by
    unfold memReadU32
    have g0 := e72 0 (by decide); have g1 := e72 1 (by decide); have g2 := e72 2 (by decide)
    have g3 := e72 3 (by decide)
    simp only [UInt64.add_zero, UInt64.reduceToNat] at g0 g1 g2 g3
    rw [F1 (b + 72) (Or.inr (by omega)), F1 (b + 72 + 1) (Or.inr (by omega)), F1 (b + 72 + 2) (Or.inr (by omega)),
      F1 (b + 72 + 3) (Or.inr (by omega))]
    exact T0op
  have hb328 : (b - 328).toNat = b.toNat - 328 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp
  have eI : (b - 328 + 104 + 16).toNat = b.toNat - 208 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, hb328]; simp; omega
  have eC80 : (cfg + 72 + 8).toNat = cfg.toNat + 80 := by lin
  have eC88 : (cfg + 88).toNat = cfg.toNat + 88 := by lin
  obtain ⟨w1, l1, sp1, n1, n2, z1, f1⟩ := hAl t1.mem inv1 (infoAt t0 cfg (b - 328 + 104)) []
    (by rw [hinv1]; exact k1) (by rw [hinv1]; exact UInt64.le_refl _) (by rw [hinv1]; exact op1) (by rw [hinv1])
    (by simp only [infoAt]; rw [eI, eC80]; omega) (by simp only [infoAt]; rw [eC80, eC88]; omega)
    (by simp only [infoAt]; rw [eC88]; omega) (by rw [HQ1])
  rw [HQ1] at n1 n2 z1 f1
  have iD : inv1.dataPtr = b + 72 := by rw [hinv1]
  have iI : inv1.infos = [infoAt t0 cfg (b - 328 + 104)] := by rw [hinv1]
  rw [iD] at sp1 n1 n2 z1 f1
  simp only [infoAt] at w1 l1 n1 n2 z1 f1
  have b76 : memReadU64 t1.mem (b + 72 + 4) = 384 := by
    simp only [UInt64.add_assoc, UInt64.reduceAdd]; rw [memRead64] at T0sp' ⊢
    have e76 : (b + 76).toNat = b.toNat + 76 := by lin
    rw [← T0sp']; exact rd_of (a := b + 76) (by omega) fun x a _ => F1 x (Or.inr (by omega))
  rw [b76] at sp1 n1 n2 z1 f1
  have hw1 : ∀ a, Q1 a ≠ t1.mem a → cpiAddrWritable Q1 inv1.infos a = true := by
    intro a ha
    rw [iI]
    simp only [cpiAddrWritable, List.any_cons, List.any_nil, Bool.or_false, cpiAccountWritable, infoAt, w1,
      Bool.not_true, Bool.false_eq_true, ite_false, n1, l1]
    by_cases c1 : a - (b - 328 + 104 + 16) < 8
    · simp [c1]
    by_cases c2 : a - (cfg + 72 + 8) < 8
    · simp [c2]
    have c3 : (a - (cfg + 88)).toNat < 384 :=
      Classical.byContradiction fun c3 => ha (f1 a c1 c2 (by simpa using c3))
    have c3' : a - (cfg + 88) < 384 := UInt64.lt_iff_toNat_lt.mpr (by simpa using c3)
    simp [c3']
  rw [merge_eq hw1] at E1
  subst E1
  -- what the allocation left, above the call's frame: Config's record aside, what was there before
  have Q1m : ∀ x : UInt64, b.toNat ≤ x.toNat → (x.toNat < cfg.toNat + 80 ∨ cfg.toNat + 472 ≤ x.toNat) →
      Q1 x = t0.mem x := by
    intro x hx hc
    rw [f1 x (lt_out (Or.inr (by rw [eI]; simp; omega)) (by rw [eI]; simp; omega))
      (lt_out (by rw [eC80]; simp; omega) (by rw [eC80]; simp; omega))
      (toNat_sub_out (by rw [eC88]; simp; omega) (by rw [eC88]; simp; omega))]
    exact F1 x (Or.inr hx)
  -- the second call: Assign, with the program's id as owner
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStoreU32, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [pubkeyCopy_run, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  obtain ⟨W, hW, h⟩ : ∃ W, W = _ ∧ cpiExec sys b 1 (b + 72) 36 (b + 56) (keyCopy W (b + 76) progId) = .ok u s' :=
    ⟨_, rfl, h⟩
  have e72' : (b + 72).toNat = b.toNat + 72 := by lin
  have e76 : (b + 76).toNat = b.toNat + 76 := by lin
  have WM : ∀ x : UInt64, x.toNat < b.toNat + 72 ∨ b.toNat + 76 ≤ x.toNat → W.mem x = Q1 x := by
    intro x hx; subst hW
    exact Kit.mem_writeU32_outside _ _ _ _ (by lin) (by lin)
  have W72 : memReadU32 W.mem (b + 72) = 1 := by
    subst hW; obtain ⟨m0, m1, m2, m3⟩ := Kit.mem_writeU32_bytes { t1 with mem := Q1 } (b + 72) 1
    unfold memReadU32; dsimp only; rw [m0, m1, m2, m3]; decide
  have WP : key W progId = key s progId := by
    have a1 : key W progId = key t0 progId := key_of (p := progId) (by omega) fun x a _ =>
      (WM x (Or.inr (by omega))).trans (Q1m x (by omega) (Or.inr (by omega)))
    have a2 : key t0 progId = key s progId := key_of (p := progId) (by omega) fun x a _ => T0m x (Or.inr (by omega))
    rw [a1, a2]
  obtain ⟨K1, K2⟩ := keyCopy_ok (s := W) (dst := b + 76) (src := progId) (by lin) (by lin) (Or.inr (by lin))
  generalize ht2 : keyCopy W (b + 76) progId = t2 at h K1 K2
  have T2sp : t2.stackSp = b - 328 := by rw [← ht2, ← Sp1]; subst hW; rfl
  have T2h : t2.cpiHandler = s.cpiHandler := by rw [← ht2, ← T0h, ← H1]; subst hW; rfl
  have T2m : ∀ x : UInt64, x.toNat < b.toNat + 72 ∨ b.toNat + 108 ≤ x.toNat → t2.mem x = Q1 x := by
    intro x hx; rw [K2 x (by unfold Outside32; lin)]; exact WM x (by omega)
  have T2acc : t2.readU64 b = cfg := by
    rw [← T0acc]; exact rd_of (a := b) (by omega) fun x a c => (T2m x (Or.inl (by omega))).trans
      (Q1m x a (Or.inl (by omega)))
  obtain ⟨t3, H3, Sp3, F3, D3, M3, I3⟩ := cpiExec_ok (Or.inl rfl) (by rw [T2sp, hb328]; omega)
    (by rw [T2sp]; exact ⟨by rw [hb328]; omega, S2⟩) (by rw [T2sp, hb328]; omega)
    (by simp only [accsFrom, UInt64.reduceToNat, List.mem_singleton, forall_eq, T2acc, T2sp]
        exact ⟨by rw [hb328]; omega, C2⟩) h
  rw [T2sp] at Sp3 F3 D3 M3 I3
  rw [hb328] at F3
  simp only [infosFrom, accsFrom, T2acc, UInt64.reduceToNat] at D3
  obtain ⟨Q2, inv2, hinv2, HQ2, E2⟩ := invoke_ok' I3
  rw [D3] at hinv2
  rw [H3, T2h] at HQ2
  have k2 : key { mem := t3.mem } (sys + 8) = (0, 0, 0, 0) := by
    show key t3 (sys + 8) = _
    rw [← hsys]
    exact key_of (p := sys + 8) (by omega) fun x a _ =>
      (F3 x (Or.inr (by omega))).trans ((T2m x (Or.inr (by omega))).trans
        ((Q1m x (by omega) (Or.inr (by omega))).trans (T0m x (Or.inr (by omega)))))
  have op2 : memReadU32 t3.mem (b + 72) = 1 := by
    unfold memReadU32
    have g0 := e72 0 (by decide); have g1 := e72 1 (by decide); have g2 := e72 2 (by decide)
    have g3 := e72 3 (by decide)
    simp only [UInt64.add_zero, UInt64.reduceToNat] at g0 g1 g2 g3
    have o : ∀ k : UInt64, (b + 72 + k).toNat = b.toNat + 72 + k.toNat → k.toNat < 4 →
        t3.mem (b + 72 + k) = W.mem (b + 72 + k) := fun k ek hk => by
      rw [F3 _ (Or.inr (by omega)), K2 _ (by unfold Outside32; lin)]
    have o0 := o 0 (by simpa using g0) (by decide); simp only [UInt64.add_zero] at o0
    rw [o0, o 1 (by simpa using g1) (by decide), o 2 (by simpa using g2) (by decide),
      o 3 (by simpa using g3) (by decide)]
    exact W72
  obtain ⟨w2, kk2, f2⟩ := hAs t3.mem inv2 (infoAt t2 cfg (b - 328 - 328 + 104)) []
    (by rw [hinv2]; exact k2) (by rw [hinv2]; exact UInt64.le_refl _) (by rw [hinv2]; exact op2) (by rw [hinv2])
    (by rw [hinv2]; simp only [infoAt]; lin) (by simp only [infoAt]; lin) (by rw [HQ2])
  rw [HQ2] at kk2 f2
  have iD2 : inv2.dataPtr = b + 72 := by rw [hinv2]
  have iI2 : inv2.infos = [infoAt t2 cfg (b - 328 - 328 + 104)] := by rw [hinv2]
  rw [iD2] at kk2
  simp only [infoAt] at w2 kk2 f2
  have hw2 : ∀ a, Q2 a ≠ t3.mem a → cpiAddrWritable Q2 inv2.infos a = true := by
    intro a ha
    rw [iI2]
    by_cases c : a - (cfg + 40) < 32
    · simp [cpiAddrWritable, cpiAccountWritable, infoAt, w2, c]
    · exact absurd (f2 a c) ha
  rw [merge_eq hw2] at E2
  subst E2
  have eC40 : (cfg + 40).toNat = cfg.toNat + 40 := by lin
  have eC80' : (cfg + 80).toNat = cfg.toNat + 80 := by lin
  have eC2 : (cfg + 2).toNat = cfg.toNat + 2 := by lin
  -- above Config's owner, Q2 is what the allocation left
  have Q2m : ∀ x : UInt64, b.toNat + 120 ≤ x.toNat → (x.toNat < cfg.toNat + 40 ∨ cfg.toNat + 72 ≤ x.toNat) →
      Q2 x = Q1 x := fun x hx hc => by
    rw [f2 x (lt_out (by rw [eC40]; simp; omega) (by rw [eC40]; simp; omega)), F3 x (Or.inr (by omega)),
      T2m x (Or.inr (by omega))]
  refine ⟨?_, H3.trans T2h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show t3.stackSp = _
    rw [Sp3, ← hb]; apply UInt64.eq_of_toBitVec_eq; simp; bv_omega
  · have e := T0m (cfg + 2) (Or.inr (by omega)); rw [e] at w1; simpa using w1
  · rw [← l1]; exact (rd_of (a := cfg + 80) (by omega) fun x a _ => T0m x (Or.inr (by omega))).symm
  · show key { mem := Q2 } (cfg + 40) = _
    simp only [UInt64.add_assoc, UInt64.reduceAdd] at kk2
    rw [kk2, ← WP, ← K1]
    exact key_of (p := b + 76) (by omega) fun x a _ => F3 x (Or.inr (by omega))
  · have e : ({ t1 with mem := Q1 } : SvmState).readU64 (cfg + 80) = 384 := by
      rw [← memRead64]; simpa only [UInt64.add_assoc, UInt64.reduceAdd] using n2
    rw [← e]; exact rd_of (a := cfg + 80) (by omega) fun x a _ => Q2m x (by omega) (Or.inr (by omega))
  · intro i hi
    have e : (cfg + 88 + i).toNat = cfg.toNat + 88 + i.toNat := by lin
    show Q2 _ = 0
    rw [Q2m _ (by omega) (Or.inr (by omega))]; exact z1 i (by simpa using hi)
  · intro x hx h1 h2
    show Q2 x = _
    rw [Q2m x (by omega) h1, Q1m x (by omega) h2]; exact T0m x (Or.inr (by omega))


/-- Two memories that agree on the `n` bytes at `a` give the same bytes there. -/
theorem bytesAt_congr {m m' : Mem} {a : UInt64} {n : Nat} (hn : a.toNat + n < 2 ^ 64)
    (h : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → m x = m' x) :
    Kit.bytesAt m a n = Kit.bytesAt m' a n := by
  unfold Kit.bytesAt
  congr 2
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  have e : (a + i.toUInt64).toNat = a.toNat + i := by
    have h1 : (UInt64.ofNat i).toNat = i := by
      first | (rw [UInt64.toNat_ofNat_of_lt]; omega) | (simp; omega) | simp
    rw [UInt64.toNat_add, Nat.toUInt64_eq, h1]; omega
  exact h _ (by omega) (by omega)

/-- What `checkWsolAccount` tests: an SPL Token account, at least 165 bytes, of wSOL, initialized. -/
theorem checkWsolAccount_keys {a : Ptr} {s s' : SvmState} {u : Unit}
    (h : checkWsolAccount a s = .ok u s') :
    s' = s ∧ key s (a + 40) = tokenProgramKey ∧ 165 ≤ s.readU64 (a + 80) ∧ key s (a + 88) = wsolKey ∧
      s.readU8 (a + 88 + 108) = 1 := by
  obtain ⟨e, w⟩ := checkWsolAccount_ok h
  exact ⟨e, w.owner, w.len, w.mint, w.init⟩

/-! ## InitConfig -/

/-- The accounts InitConfig is given, in order. -/
structure InitAccounts where
  authority : Ptr
  cfg : Ptr
  program : Ptr
  programData : Ptr
  gauth : Ptr
  wsolMint : Ptr
  buybackVault : Ptr
  leanMint : Ptr
  burn : Ptr
  treasury : Ptr
  keeper : Ptr
  sysProg : Ptr
  tokenProg : Ptr
  tok22 : Ptr

/-- The accounts the input walk gives, from the first (the authority), in order. -/
def walkInit (s : SvmState) (a0 : Ptr) : InitAccounts :=
  let w := Spec.skipV s a0
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, w 12, w 13⟩

/-- The upgradeable BPF loader, `BPFLoaderUpgradeab1e11111111111111111111111`, as four little-endian words. -/
def loader3Key : UInt64 × UInt64 × UInt64 × UInt64 :=
  (0xb0a1884e91f6a802, 0x2bae63f73e1510e2, 0xd224c1163db9c200, 0x00008004107a53c0)

/-- What InitConfig checks of its accounts, all in the state it began in. -/
structure InitOk (s : SvmState) (progId : Ptr) (w : InitAccounts) : Prop where
  nonDup : ∀ a ∈ [w.authority, w.cfg, w.program, w.programData, w.gauth, w.wsolMint, w.buybackVault, w.leanMint, w.burn, w.treasury, w.keeper, w.sysProg, w.tokenProg, w.tok22],
    s.readU8 a = 0xFF
  signed : s.readU8 (w.authority + 1) ≠ 0
  sysProg : key s (w.sysProg + 8) = (0, 0, 0, 0)
  tokenProg : key s (w.tokenProg + 8) = tokenProgramKey
  tok22 : key s (w.tok22 + 8) = token2022Key
  wsolMint : key s (w.wsolMint + 8) = wsolKey
  program : key s (w.program + 8) = key s progId
  programOwner : key s (w.program + 40) = loader3Key
  programLen : 36 ≤ s.readU64 (w.program + 80)
  programTag : s.readU32 (w.program + 88) = 2
  programData : key s (w.program + 88 + 4) = key s (w.programData + 8)
  dataOwner : key s (w.programData + 40) = loader3Key
  dataLen : 45 ≤ s.readU64 (w.programData + 80)
  dataTag : s.readU32 (w.programData + 88) = 3
  hasAuthority : s.readU8 (w.programData + 88 + 12) = 1
  upgradeAuthority : key s (w.programData + 88 + 13) = key s (w.authority + 8)
  cfgWritable : s.readU8 (w.cfg + 2) ≠ 0
  cfgEmpty : s.readU64 (w.cfg + 80) = 0
  gauthNotSigner : s.readU8 (w.gauth + 1) = 0
  leanMintOwner : key s (w.leanMint + 40) = key s (w.tok22 + 8)
  leanMintInit : s.readU8 (w.leanMint + 88 + 45) = 1
  buybackVault : VaultOk s w.buybackVault w.wsolMint w.tokenProg w.gauth
  burn : VaultOk s w.burn w.leanMint w.tok22 w.gauth
  treasuryOwner : key s (w.treasury + 40) = tokenProgramKey
  treasuryLen : 165 ≤ s.readU64 (w.treasury + 80)
  treasuryWsol : key s (w.treasury + 88) = wsolKey
  cfgNotSigner : s.readU8 (w.cfg + 1) = 0
  leanMintNoFreeze : s.readU32 (w.leanMint + 88 + 46) = 0
  treasuryInit : s.readU8 (w.treasury + 88 + 108) = 1
  /-- The LEAN mint passed `checkMint`'s extension policy (`AmmProofs.MintHarmless`). -/
  leanMintHarmless : AmmProofs.MintHarmless s.mem (w.leanMint + 88) (s.readU64 (w.leanMint + 80))

/-- Where the runtime puts InitConfig's fourteen accounts and the program id: above a stack with the 976 bytes
the three System calls use, each with 16 MiB to spare before the end of memory; the authority's and Config's
entries, if not duplicates, each followed by its data and 10,336 bytes before the next account; the accounts after
Config in order; and the program id after them, with 64 bytes to spare. -/
def InitLayout (s : SvmState) (a0 progId : Ptr) : Prop :=
  1000 ≤ s.stackSp.toNat ∧ (∀ k ≤ 13, AboveStack s.stackSp (Spec.skipV s a0 k)) ∧
    (s.readU8 a0 = 0xFF → a0.toNat + 10336 ≤ (Spec.skipV s a0 1).toNat) ∧
    (s.readU8 (Spec.skipV s a0 1) = 0xFF →
      (Spec.skipV s a0 1).toNat + (s.readU64 (Spec.skipV s a0 1 + 80)).toNat + 10336 ≤ (Spec.skipV s a0 2).toNat) ∧
    (∀ k, 2 ≤ k → k ≤ 13 → (Spec.skipV s a0 2).toNat ≤ (Spec.skipV s a0 k).toNat) ∧
    (Spec.skipV s a0 13).toNat ≤ progId.toNat ∧ progId.toNat + 64 < 2 ^ 64 ∧
    (s.readU8 (Spec.skipV s a0 7) = 0xFF → (s.readU64 (Spec.skipV s a0 7 + 80)).toNat ≤ 10485760)

/-- `VaultOk` reads only memory: it holds of `s` with any stack pointer. -/
theorem VaultOk.restack {s : SvmState} {sp v m tp a : UInt64} (V : VaultOk { s with stackSp := sp } v m tp a) :
    VaultOk s v m tp a := ⟨V.1, V.2, V.3, V.4, V.5, V.6, V.7, V.8⟩

theorem key_eq_of {s : SvmState} {p w0 w1 w2 w3 : UInt64} (h0 : s.readU64 p = w0) (h1 : s.readU64 (p + 8) = w1)
    (h2 : s.readU64 (p + 16) = w2) (h3 : s.readU64 (p + 24) = w3) : key s p = (w0, w1, w2, w3) := by
  simp only [key, h0, h1, h2, h3]

/-- Config's record after an initialization, from the state `t` the three System calls left, written in the order
the program writes it: magic, layout version, Config's bump, the authority's bump, the admin (the authority that
signed), the keeper, the treasury, the LEAN mint, the buyback vault, the burn account, the global authority, then
the default parameters (`writeDefaults`), the least time between buybacks (an hour) last. -/
def initedConfig (t : SvmState) (w : InitAccounts) (bump authBump : UInt8) : SvmState :=
  let c := w.cfg + 88
  let t1 := (((t.writeU64 c configMagic).writeU8 (c + cVersion) layoutVersion).writeU8 (c + cBump) bump).writeU8
    (c + cAuthBump) authBump
  let t2 := keyCopy (keyCopy (keyCopy (keyCopy (keyCopy (keyCopy (keyCopy t1 (c + cAdmin) (w.authority + 8))
    (c + cKeeper) (w.keeper + 8)) (c + cTreasury) (w.treasury + 8)) (c + cLeanMint) (w.leanMint + 8))
    (c + cBuybackVault) (w.buybackVault + 8)) (c + cBurn) (w.burn + 8)) (c + cAuth) (w.gauth + 8)
  let t3 := (((((((t2.writeU16 (c + cCurveFee) 100).writeU16 (c + cCurveCreator) 5).writeU16 (c + cSnipeStart) 400).writeU16
    (c + cSnipeSlots) 25).writeU16 (c + cDevBuyCap) 500).writeU16 (c + cAmmLp) 25).writeU16 (c + cAmmProtocol) 5).writeU16
    (c + cAmmCreator) 5
  ((t3.writeU64 (c + cGraduation) 50000000000).writeU64 (c + cMaxBuyback) 250000000).writeU64 (c + cBuybackInterval) 3600

/-- What a successful InitConfig did, from the state `s` before to `s'` after (`initConfig_ok`). -/
def InitRun (s s' : SvmState) (a0 progId ixPtr ixLen : UInt64) : Prop :=
    3 ≤ ixLen ∧ InitOk s progId (walkInit s a0) ∧
    (∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
      ¬ cs (bytesAt s.mem ((walkInit s a0).gauth + 8) 32) →
      createProgramAddress [tagBytes tagAuth, bytesAt s.mem ((walkInit s a0).cfg + 8) 32, ⟨#[s.mem (ixPtr + 2)]⟩] pid =
        some (bytesAt s.mem ((walkInit s a0).gauth + 8) 32)) ∧
    (∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
      ¬ cs (bytesAt s.mem ((walkInit s a0).cfg + 8) 32) →
      createProgramAddress [configSeed, ⟨#[s.mem (ixPtr + 1)]⟩] pid =
        some (bytesAt s.mem ((walkInit s a0).cfg + 8) 32)) ∧
    ∃ t : SvmState, t.stackSp = s.stackSp - 976 ∧ t.cpiHandler = s.cpiHandler ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
        (x.toNat < (walkInit s a0).cfg.toNat + 40 ∨ (walkInit s a0).cfg.toNat + 72 ≤ x.toNat) →
        (x.toNat < (walkInit s a0).cfg.toNat + 80 ∨ (walkInit s a0).cfg.toNat + 472 ≤ x.toNat) → t.mem x = s.mem x) ∧
      key t ((walkInit s a0).cfg + 40) = key s progId ∧ t.readU64 ((walkInit s a0).cfg + 80) = 384 ∧
      (∀ i : UInt64, i.toNat < 384 → t.mem ((walkInit s a0).cfg + 88 + i) = 0) ∧
      s' = initedConfig t (walkInit s a0) (s.mem (ixPtr + 1)) (s.mem (ixPtr + 2))

/-- What a successful InitConfig did (`initConfig_ok`): `InitRun`, and nothing changed but memory and the stack pointer. -/
def InitDone (s s' : SvmState) (a0 progId ixPtr ixLen : UInt64) : Prop :=
  InitRun s s' a0 progId ixPtr ixLen ∧ Ends s s' []

set_option maxHeartbeats 16000000 in
/-- InitConfig, whole: for the accounts the input walk gives, a successful initialization checked `InitOk`; the
global authority is the address `["auth", config, authBump]` derives and Config the address `["config", bump]`
derives, each unless the caller held its signature (Agave's rule); the state
`t` the three System calls left differs from the state before, at and above the stack pointer, only in Config's
owner (now this program), length (384) and data (zero); and the state after is exactly `initedConfig` of `t`. -/
theorem initConfig_run {a0 progId ixPtr : Ptr} {ixLen : UInt64} {s s' : SvmState} {u : Unit}
    (L : InitLayout s a0 progId) (hAl : AllocateSpec s.cpiHandler) (hAs : AssignSpec s.cpiHandler)
    (hA0 : AllocateZeroSpec s.cpiHandler)
    (h : Launchpad.initConfig a0 progId ixPtr ixLen s = .ok u s') : InitRun s s' a0 progId ixPtr ixLen := by
  unfold InitRun
  obtain ⟨hsp, Ab, G0, G1, M, hp1, hp2, Ln7⟩ := L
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
  have A11 : AboveStack s.stackSp (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))))) := Ab 11 (by omega)
  have A12 : AboveStack s.stackSp (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))))))))) := Ab 12 (by omega)
  have A13 : AboveStack s.stackSp (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))))))) := Ab 13 (by omega)
  have M3 : (Spec.nextAcc s (Spec.nextAcc s a0)).toNat ≤ (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))).toNat := M 3 (by omega) (by omega)
  have M4 : (Spec.nextAcc s (Spec.nextAcc s a0)).toNat ≤ (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))).toNat := M 4 (by omega) (by omega)
  have M5 : (Spec.nextAcc s (Spec.nextAcc s a0)).toNat ≤ (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))).toNat := M 5 (by omega) (by omega)
  have M6 : (Spec.nextAcc s (Spec.nextAcc s a0)).toNat ≤ (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))).toNat := M 6 (by omega) (by omega)
  have M7 : (Spec.nextAcc s (Spec.nextAcc s a0)).toNat ≤ (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))).toNat := M 7 (by omega) (by omega)
  have M8 : (Spec.nextAcc s (Spec.nextAcc s a0)).toNat ≤ (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))))).toNat := M 8 (by omega) (by omega)
  have M9 : (Spec.nextAcc s (Spec.nextAcc s a0)).toNat ≤ (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))).toNat := M 9 (by omega) (by omega)
  have M10 : (Spec.nextAcc s (Spec.nextAcc s a0)).toNat ≤ (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))))))).toNat := M 10 (by omega) (by omega)
  have M11 : (Spec.nextAcc s (Spec.nextAcc s a0)).toNat ≤ (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))))).toNat := M 11 (by omega) (by omega)
  have M12 : (Spec.nextAcc s (Spec.nextAcc s a0)).toNat ≤ (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))))))))).toNat := M 12 (by omega) (by omega)
  have M13 : (Spec.nextAcc s (Spec.nextAcc s a0)).toNat ≤ (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))))))).toNat := M 13 (by omega) (by omega)
  have G0' : s.readU8 a0 = 0xFF → a0.toNat + 10336 ≤ (Spec.nextAcc s a0).toNat := G0
  have G1' : s.readU8 (Spec.nextAcc s a0) = 0xFF → (Spec.nextAcc s a0).toNat + (s.readU64 ((Spec.nextAcc s a0) + 80)).toNat + 10336 ≤ (Spec.nextAcc s (Spec.nextAcc s a0)).toNat := G1
  have hp1' : (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))))))).toNat ≤ progId.toNat := hp1
  have L7 : s.readU8 (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))) = 0xFF → (s.readU64 ((Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))) + 80)).toNat ≤ 10485760 := Ln7
  clear Ab M G0 G1 hp1 Ln7
  have hw : walkInit s a0 = ⟨a0, (Spec.nextAcc s a0), (Spec.nextAcc s (Spec.nextAcc s a0)), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0))))))))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))))))))), (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s (Spec.nextAcc s a0)))))))))))))⟩ := rfl
  rw [hw]
  unfold Launchpad.initConfig nextDistinct AccountView.requireNonDup checkSystemProg checkTokenProg checkToken2022
    checkWsolMint isWsol isLoader3 keyIs AccountView.isSigner AccountView.ownerPtr
    AccountView.dataLen AccountView.dataPtr AccountView.keyPtr loadU64 loadU8 loadU32 at h
  run_simp at h
  simp only [load32_bind] at h
  run_simp at h
  simp only [ite_err_ok, SvmStep.ok.injEq, ABI.nonDupMarker, UInt64.add_zero, Bool.and_eq_true] at h
  simp only [load32_bind] at h
  run_simp at h
  simp only [ite_err_ok, SvmStep.ok.injEq, ABI.nonDupMarker, UInt64.add_zero, Bool.and_eq_true] at h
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
  obtain ⟨hlen, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, sg, cS, cT, c22, cW, cP, cPo, cPl, cP2,
    cPd, cDo, cDl, cD3, cD12, cDk, cNS, h⟩ := h
  have cNS' : s.readU8 (a1 + 1) = 0 := by
    show s.mem _ = 0; simpa [Bool.not_eq_true', bne_eq_false_iff_eq] using cNS
  have hsys : key s (a11 + 8) = (0, 0, 0, 0) := by
    simp only [UInt64.or_eq_zero_iff] at cS
    obtain ⟨⟨⟨z0, z1⟩, z2⟩, z3⟩ := cS
    simp only [key, UInt64.add_assoc, UInt64.reduceAdd] at z0 z1 z2 z3 ⊢
    rw [z0, z1, z2, z3]
  have g0 := G0' n0
  have g1 := G1' n1
  -- Config: allocated and assigned
  obtain ⟨_, t, hc, h⟩ := bind_ok h
  have Cpda := createConfig_pda hsp A11 A1 hc
  obtain ⟨Csp, Ch, Cw, Ce, Ck, Cl, Cz, Cf⟩ := createConfig_ok hsp A11 A1 hp2 (by omega) (by omega) hsys hAl hAs hc
  obtain ⟨p1, p2⟩ := A0; obtain ⟨q1, q2⟩ := A1; obtain ⟨r1, r2⟩ := A2; obtain ⟨v1, v2⟩ := A4
  obtain ⟨y1, y2⟩ := A11
  have TF : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (x.toNat < a1.toNat + 40 ∨ a1.toNat + 472 ≤ x.toNat) →
      t.mem x = s.mem x := fun x hx hc => Cf x hx (by omega) (by omega)
  have htsp : t.stackSp.toNat = s.stackSp.toNat - 776 := by
    rw [Csp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp
  -- the global authority: not a signer, then allocated with no space, signed for
  run_simp at h
  simp only [ite_err_ok, SvmStep.ok.injEq, Bool.not_eq_true', bne_eq_false_iff_eq] at h
  obtain ⟨gns, h⟩ := h
  rw [TF (a4 + 1) (by lin) (Or.inr (by lin))] at gns
  obtain ⟨_, t2, hal, h⟩ := bind_ok h
  obtain ⟨Asp, Ah, Afr, Apda⟩ := Kit.systemAllocateSigned_ok (by omega) ⟨by omega, y2⟩ ⟨by omega, v2⟩
    ⟨by lin, by lin⟩ (by rw [Ch]; exact hA0)
    (by
      have e : (a11 + 8).toNat = a11.toNat + 8 := by lin
      rw [← hsys]; exact key_of (p := a11 + 8) (by omega) fun x a _ => TF x (by omega) (Or.inr (by omega))) hal
  have T2F : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (x.toNat < a1.toNat + 40 ∨ a1.toNat + 472 ≤ x.toNat) →
      t2.mem x = s.mem x := fun x hx hc => (Afr x (Or.inr (by omega))).trans (TF x hx hc)
  have AG : AgreeAbove { s with stackSp := a2 } t2 := fun x hx => by
    have hx' : a2.toNat ≤ x.toNat := hx
    exact T2F x (by omega) (Or.inr (by omega))
  -- the checks after it
  obtain ⟨_, t3, h3, h⟩ := bind_ok h
  have HL := AmmProofs.checkMint_harmless h3
  obtain ⟨et, -, hoL, hiL⟩ := checkMint_ok h3; subst t3
  unfold AccountView.readDataU32 at h
  simp only [load32_bind] at h
  obtain ⟨_, t3, h3, h⟩ := bind_ok h
  obtain ⟨hfz, et⟩ := require_ok h3; subst t3
  obtain ⟨_, t3, h3, h⟩ := bind_ok h
  obtain ⟨et, VB⟩ := checkVault_ok h3; subst t3
  obtain ⟨_, t3, h3, h⟩ := bind_ok h
  obtain ⟨et, VU⟩ := checkVault_ok h3; subst t3
  obtain ⟨_, t3, h3, h⟩ := bind_ok h
  obtain ⟨et, tO, tL, tW, tI⟩ := checkWsolAccount_keys h3; subst t3
  -- the record
  unfold writeDefaults at h
  unfold storeU64 storeU8 storeU16 at h
  run_simp at h
  simp only [pubkeyCopy_bind] at h
  run_simp at h
  simp only [SvmStep.ok.injEq] at h
  obtain ⟨-, rfl⟩ := h
  have K : ∀ p : UInt64, a2.toNat ≤ p.toNat → p.toNat + 32 < 2 ^ 64 → key t2 p = key s p :=
    fun p h1 h2 => key_of h2 fun x a _ => T2F x (by omega) (Or.inr (by omega))
  have R : ∀ p : UInt64, a2.toNat ≤ p.toNat → p.toNat + 8 < 2 ^ 64 → t2.readU64 p = s.readU64 p :=
    fun p h1 h2 => rd_of h2 fun x a _ => T2F x (by omega) (Or.inr (by omega))
  obtain ⟨w5, w5'⟩ := A5; obtain ⟨w6, w6'⟩ := A6; obtain ⟨w7, w7'⟩ := A7; obtain ⟨w8, w8'⟩ := A8
  obtain ⟨w9, w9'⟩ := A9; obtain ⟨w12, w12'⟩ := A12; obtain ⟨w13, w13'⟩ := A13
  obtain ⟨⟨⟨t0, t1⟩, t2'⟩, t3⟩ := cT
  obtain ⟨⟨⟨u0, u1⟩, u2⟩, u3⟩ := c22
  obtain ⟨⟨⟨x0, x1⟩, x2⟩, x3⟩ := cW
  obtain ⟨⟨⟨y0', y1'⟩, y2'⟩, y3'⟩ := cPo
  obtain ⟨⟨⟨z0, z1⟩, z2⟩, z3⟩ := cDo
  have hHL : AmmProofs.MintHarmless s.mem (a7 + 88) (s.readU64 (a7 + 80)) := by
    have e80 : (a7 + 80).toNat = a7.toNat + 80 := by lin
    have e88 : (a7 + 88).toNat = a7.toNat + 88 := by lin
    have l7 := L7 n7
    rw [R (a7 + 80) (by omega) (by omega)] at HL
    exact AmmProofs.MintHarmless_congr (fun x hx _ => (T2F x (by omega) (Or.inr (by omega))).symm) (by omega) HL
  have e40 : ∀ p : UInt64, p.toNat + 2 ^ 24 < 2 ^ 64 → ∀ c : UInt64, c.toNat ≤ 512 → (p + c).toNat = p.toNat + c.toNat :=
    fun p hp c hc => by rw [UInt64.toNat_add]; omega
  refine ⟨hlen, ⟨?_, sg, hsys, key_eq_of t0 t1 t2' t3, key_eq_of u0 u1 u2 u3, key_eq_of x0 x1 x2 x3, cP,
    key_eq_of y0' y1' y2' y3', cPl, cP2, cPd, key_eq_of z0 z1 z2 z3, cDl, cD3, cD12, cDk, Cw, Ce, gns, ?_, ?_,
    VaultOk.restack <| VB.back (s := { s with stackSp := a2 }) AG ⟨(show a2.toNat ≤ a6.toNat by omega), w6'⟩
      ⟨(show a2.toNat ≤ a5.toNat by omega), w5'⟩ ⟨(show a2.toNat ≤ a12.toNat by omega), w12'⟩
      ⟨(show a2.toNat ≤ a4.toNat by omega), v2⟩,
    VaultOk.restack <| VU.back (s := { s with stackSp := a2 }) AG ⟨(show a2.toNat ≤ a8.toNat by omega), w8'⟩
      ⟨(show a2.toNat ≤ a7.toNat by omega), w7'⟩ ⟨(show a2.toNat ≤ a13.toNat by omega), w13'⟩
      ⟨(show a2.toNat ≤ a4.toNat by omega), v2⟩, ?_, ?_, ?_, cNS', ?_, ?_, hHL⟩,
    ?_, Cpda, t2, ?_, Ah.trans Ch, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩
  · rw [← K (a7 + 40) (by rw [e40 a7 w7' 40 (by decide)]; simp; omega) (by rw [e40 a7 w7' 40 (by decide)]; simp; omega),
      ← K (a13 + 8) (by rw [e40 a13 w13' 8 (by decide)]; simp; omega) (by rw [e40 a13 w13' 8 (by decide)]; simp; omega)]
    exact hoL
  · dsimp only
    show s.mem _ = _; rw [← T2F (a7 + 88 + 45) (by lin) (Or.inr (by lin))]; exact hiL
  · dsimp only; rw [← K (a9 + 40) (by lin) (by lin)]; exact tO
  · dsimp only; rw [← R (a9 + 80) (by lin) (by lin)]; exact tL
  · dsimp only; rw [← K (a9 + 88) (by lin) (by lin)]; exact tW
  · dsimp only
    have hz : t2.readU32 (a7 + 88 + 46) = 0 := by simpa [UInt64.add_assoc, ABI.accDataOffset] using hfz
    rw [← hz]; exact (AG.rd32 (p := a7 + 88 + 46) (by show a2.toNat ≤ _; lin) (by lin)).symm
  · dsimp only
    show s.mem _ = _; rw [← T2F (a9 + 88 + 108) (by lin) (Or.inr (by lin))]; exact tI
  · dsimp only
    intro cs pid hS hn
    have e48 : (a4 + 8).toNat = a4.toNat + 8 := by lin
    have e18 : (a1 + 8).toNat = a1.toNat + 8 := by lin
    have bg : Kit.bytesAt t.mem (a4 + 8) 32 = Kit.bytesAt s.mem (a4 + 8) 32 :=
      bytesAt_congr (by omega) fun x h1 h2 => TF x (by omega) (Or.inr (by omega))
    have bc : Kit.bytesAt t.mem (a1 + 8) 32 = Kit.bytesAt s.mem (a1 + 8) 32 :=
      bytesAt_congr (by omega) fun x h1 h2 => TF x (by omega) (Or.inl (by omega))
    have := Apda cs pid (by rw [Ch]; exact hS) (by rw [bg]; exact hn)
    rw [bg, bc] at this
    exact this
  · rw [Asp, Csp]; apply UInt64.eq_of_toBitVec_eq; simp; bv_omega
  · dsimp only
    intro x hx h1 h2
    exact (Afr x (Or.inr (by omega))).trans (Cf x hx h1 h2)
  · dsimp only
    have e : (a1 + 40).toNat = a1.toNat + 40 := by lin
    rw [← Ck]; exact key_of (p := a1 + 40) (by omega) fun x a _ => Afr x (Or.inr (by omega))
  · dsimp only
    have e : (a1 + 80).toNat = a1.toNat + 80 := by lin
    rw [← Cl]; exact rd_of (a := a1 + 80) (by omega) fun x a _ => Afr x (Or.inr (by omega))
  · dsimp only
    intro i hi
    have e : (a1 + 88 + i).toNat = a1.toNat + 88 + i.toNat := by lin
    rw [Afr _ (Or.inr (by omega))]; exact Cz i hi


/-- The same, and only memory and the stack pointer changed: the CPI handler, the clock, the epoch and the logs
are as they were (nothing is logged). -/
theorem initConfig_ok {a0 progId ixPtr : Ptr} {ixLen : UInt64} {s s' : SvmState} {u : Unit}
    (L : InitLayout s a0 progId) (hAl : AllocateSpec s.cpiHandler)
    (hAs : AssignSpec s.cpiHandler) (hA0 : AllocateZeroSpec s.cpiHandler)
    (h : Launchpad.initConfig a0 progId ixPtr ixLen s = .ok u s') : InitDone s s' a0 progId ixPtr ixLen :=
  ⟨initConfig_run L hAl hAs hA0 h, Logs.ends0 (ko_initConfig _ _ _ _) h⟩

/-- `InitLayout`, from the input's being laid out as the runtime does with fourteen accounts, the loader's stack,
and instruction data of at most 10 KiB (the runtime's limit for a call's data). -/
theorem initLayout_of {s : SvmState} (hP : Spec.InputLaidOut s) (hsp : s.stackSp = 0x200001000)
    (hn : (nAcc s).toNat = 14) (hix : (s.readU64 (ixAt s)).toNat ≤ 10240) :
    InitLayout s 0x400000008 (progIdOf s) := by
  have r14 := acc_inRegion hP (k := 14) (by omega)
  have m := acc_mono hP (i := 13) (j := 14) (by omega) (by omega)
  have ix : ixAt s = acc s 14 := by unfold ixAt; rw [hn]
  have hpid : (progIdOf s).toNat = (acc s 14).toNat + 8 + (s.readU64 (ixAt s)).toNat := by
    unfold progIdOf; rw [ix] at hix ⊢; unfold Spec.InRegion at r14
    rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
  unfold Spec.InRegion at r14
  unfold acc at m r14 hpid
  refine ⟨by rw [hsp]; decide, fun k hk => acc_aboveStack hP hsp (k := k) (by omega), fun hd => ?_, fun hd => ?_,
    fun k h1 h2 => acc_mono hP (i := 2) (j := k) h1 (by omega), by omega, by omega,
    fun hd => (hP.2 7 (by unfold nAcc at hn; omega)).2 (by unfold nAcc at hn; omega) hd⟩
  · exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) ((acc_next hP (k := 0) (by omega)).2 hd)
  · exact (acc_next hP (k := 1) (by omega)).2 hd

/-- The entrypoint: every successful run whose instruction is InitConfig (byte 0) was given fourteen accounts and
is `initConfig_ok` of the input walk's accounts, under `AllocateSpec` and `AssignSpec` (the System program's
`Allocate` and `Assign`, when they succeed, change only their account's record) and `Kit.AllocateZeroSpec`, the
input laid out as the runtime does, the loader's stack, and instruction data of at most 10 KiB. -/
theorem entrypoint_initConfig {s s' : SvmState} {u : Unit}
    (h : Launchpad.entrypoint 0x400000000 s = .ok u s') (hop : opOf s = 0)
    (hP : Spec.InputLaidOut s) (hsp : s.stackSp = 0x200001000) (hix : (s.readU64 (ixAt s)).toNat ≤ 10240)
    (hAl : AllocateSpec s.cpiHandler) (hAs : AssignSpec s.cpiHandler) (hA0 : AllocateZeroSpec s.cpiHandler) :
    nAcc s = 14 ∧ 1 ≤ s.readU64 (ixAt s) ∧
    InitDone s s' (acc s 0) (progIdOf s) (ixAt s + 8) (s.readU64 (ixAt s)) := by
  have hP' := hP
  entry_intro h hop s hlen hn
  have hn' : (nAcc s).toNat = 14 := by unfold nAcc; rw [hn]; rfl
  exact ⟨hn, hlen, initConfig_ok (initLayout_of hP' hsp hn' hix) hAl hAs hA0 h⟩

end LaunchpadProofs
