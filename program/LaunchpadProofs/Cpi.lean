import LaunchpadProofs.OpenPool

/-!
# The program's own call helper

`cpiExec_ok`: `cpiExec`, with one to four accounts, lays out a 328-byte frame below the stack pointer and changes
nothing else before the call; the call it makes is to the program given, with the listed accounts' metas
(`metasFrom`) and infos (`infosFrom`, each `infoAt`: key, lamports, length, data, owner, signer and writable flags
as the runtime gave them), in the same order (`metas_infos_keys`), the data and the signer seeds given; and it
returned 0. The data and seeds are given by pointer and length, decoded after the helper wrote its frame: a call
site that needs their bytes proves them where it built them, apart from that frame.
-/

namespace LaunchpadProofs

open LeanSVM LeanSVM.CPI Kit Launchpad LeanAmm

set_option linter.unusedSimpArgs false

/-- The `SolAccountInfo` `writeAccountInfo` writes at `infoP` for account `a`, as the runtime decodes it. -/
def infoAt (s : SvmState) (a infoP : UInt64) : CpiAccountInfo :=
  { infoPtr := infoP, keyPtr := a + 8, lamportsPtr := a + 72, dataLen := s.readU64 (a + 80), dataPtr := a + 88,
    ownerPtr := a + 40, isSigner := s.mem (a + 1) != 0, isWritable := s.mem (a + 2) != 0 }

/-- The infos of the `k` accounts listed at `accs` (16 bytes each: the account, then its flags). -/
def infosFrom (s : SvmState) (accs infoP : UInt64) : Nat → List CpiAccountInfo
  | 0 => []
  | k + 1 => infoAt s (s.readU64 accs) infoP :: infosFrom s (accs + 16) (infoP + 56) k

/-- The metas of the `k` accounts listed at `accs`: the key, and the writable and signer bytes given. -/
def metasFrom (s : SvmState) (accs : UInt64) : Nat → List Meta
  | 0 => []
  | k + 1 => { keyPtr := s.readU64 accs + 8, isWritable := s.mem (accs + 8) != 0, isSigner := s.mem (accs + 9) != 0 } ::
      metasFrom s (accs + 16) k

/-- The accounts listed at `accs`. -/
def accsFrom (s : SvmState) (accs : UInt64) : Nat → List UInt64
  | 0 => []
  | k + 1 => s.readU64 accs :: accsFrom s (accs + 16) k

/-- The call's metas and infos list the same accounts in the same order: the `i`-th meta's key is the `i`-th info's.
So a contract that names an account by its place among the infos names the account the instruction's metas name
there, which is how Agave resolves them (by key). -/
theorem metas_infos_keys (s : SvmState) :
    ∀ (k : Nat) (accs infoP : UInt64),
      (metasFrom s accs k).map Meta.keyPtr = (infosFrom s accs infoP k).map CpiAccountInfo.keyPtr
  | 0, _, _ => rfl
  | k + 1, accs, infoP => by
    simp only [metasFrom, infosFrom, List.map_cons, infoAt, metas_infos_keys s k (accs + 16) (infoP + 56)]

theorem memRead64 (s : SvmState) (a : UInt64) : memReadU64 s.mem a = s.readU64 a := rfl

set_option maxHeartbeats 16000000 in
/-- The program's own call helper, `cpiExec`, with one to four accounts listed at `accs` (each a 16-byte entry:
the account, then the writable and signer bytes for its meta): it lays out a 328-byte frame below the stack
pointer and nothing else; the call it makes is to `prog`, with those accounts' metas (`metasFrom`) and infos
(`infosFrom`: each account's key, lamports, length, data and owner, and its signer and writable flags as the
runtime gave them), the data given, and the signer seeds given; and that call returned 0. -/
theorem cpiExec_ok {prog accs n data dataLen sig : UInt64} {s s' : SvmState} {u : Unit}
    (hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4)
    (hsp : 328 ≤ s.stackSp.toNat) (hprog : AboveStack s.stackSp prog)
    (haccs : s.stackSp.toNat ≤ accs.toNat ∧ accs.toNat + 4096 < 2 ^ 64)
    (hA : ∀ a ∈ accsFrom s accs n.toNat, AboveStack s.stackSp a)
    (h : cpiExec prog accs n data dataLen sig s = .ok u s') :
    ∃ t : SvmState, t.cpiHandler = s.cpiHandler ∧ t.stackSp = s.stackSp - 328 ∧
      (∀ x : UInt64, x.toNat < (s.stackSp - 328).toNat ∨ s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
      decodeCpiInvocation t.mem (s.stackSp - 328) (s.stackSp - 328 + 104) n sig (if sig == 0 then 0 else 1) =
        { progKeyPtr := prog + 8, metasPtr := s.stackSp - 328 + 40, metasLen := n, dataPtr := data,
          dataLen := dataLen, infos := infosFrom s accs (s.stackSp - 328 + 104) n.toNat, seedsPtr := sig,
          seedsLen := if sig == 0 then 0 else 1 } ∧
      decodeMetas t.mem (s.stackSp - 328 + 40) n.toNat = metasFrom s accs n.toNat ∧
      sysInvokeSignedC (s.stackSp - 328) (s.stackSp - 328 + 104) n sig (if sig == 0 then 0 else 1) t = .ok 0 s' := by
  have hbN : (s.stackSp - 328).toNat + 328 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  have hbR : (s.stackSp - 328).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := hprog; omega
  have fact (a : UInt64) (ha : s.stackSp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 12 < 2 ^ 64) (c : UInt64)
      (hc : c.toNat ≤ 2 ^ 8) :
      (s.stackSp - 328).toNat + 328 ≤ (a + c).toNat ∧ (a + c).toNat + 8 < 2 ^ 64 := by
    obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add]; omega
  have hx (a : UInt64) (ha : s.stackSp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 12 < 2 ^ 64) (c : UInt64)
      (hc : c.toNat ≤ 2 ^ 8) :
      (a + c).toNat < (s.stackSp - 328).toNat ∨ (s.stackSp - 328).toNat + 328 ≤ (a + c).toNat :=
    Or.inr (fact a ha c hc).1
  have haccs' : s.stackSp.toNat ≤ accs.toNat ∧ accs.toNat + 2 ^ 12 < 2 ^ 64 := by omega
  have hacc0 : (s.stackSp - 328).toNat + 328 ≤ accs.toNat := by omega
  have hacc0' : accs.toNat + 8 < 2 ^ 64 := by omega
  unfold cpiExec cpiEntry writeMeta writeAccountInfo writeInstruction storeU64 storeU8 loadU64 loadU8 stackAlloc
    AccountView.dataLen AccountView.keyPtr AccountView.dataPtr AccountView.ownerPtr at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceMul, ABI.accKeyOffset, ABI.accLamportsOffset,
    ABI.accDataLenOffset, ABI.accDataOffset, ABI.accOwnerOffset, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
    ABI.accIsExecutableOffset, bind_assoc', UInt64.add_zero, UInt64.mul_zero] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  rw [show rawStoreU64 (s.stackSp - 328) (prog + 8) = rawStoreU64 (s.stackSp - 328 + 0) (prog + 8) by
    rw [UInt64.add_zero]] at h
  rcases hn with rfl | rfl | rfl | rfl
  · simp only [accsFrom, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, UInt64.reduceToNat, UInt64.add_assoc, UInt64.reduceAdd] at hA
    have hA0 := hA
    have B0 : s.stackSp.toNat ≤ (s.readU64 accs).toNat ∧ (s.readU64 accs).toNat + 2 ^ 12 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := hA0; omega
    obtain ⟨g0, g0'⟩ := fact _ B0 80 (by decide)
    have y0_1 := hx _ B0 1 (by decide)
    have y0_2 := hx _ B0 2 (by decide)
    have y0_3 := hx _ B0 3 (by decide)
    have x0_8 := hx accs haccs' 8 (by decide)
    have x0_9 := hx accs haccs' 9 (by decide)
    clear fact hx
    repeat
      first
      | (rw [ite_cond_eq_false _ _ (by decide)] at h)
      | (rw [ite_cond_eq_true _ _ (by decide)] at h)
      | (obtain ⟨_, _, h1, h⟩ := bind_ok h
         first
         | (simp only [rawStoreU64, rawStoreU8, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1)
         | (simp only [rawLoadU64_apply, rawLoadU8_apply, SvmStep.ok.injEq, SvmState.readU8] at h1
            obtain ⟨hv, rfl⟩ := h1
            try simp (disch := frame_disch) only [rd_w64_above, rd_w8_above, m_w64_out, m_w8_out,
              readU64_setStackSp] at hv
            subst hv))
    obtain ⟨rc, s1, heq, h⟩ := bind_ok h
    have hrc : rc = 0 := by
      by_cases h0 : rc = 0
      · exact h0
      · simp [require_apply, h0] at h
    subst hrc
    simp [require_apply] at h
    subst h
    refine ⟨_, ?_, ?_, ?_, ?_, ?_, heq⟩
    · simp only [cpiHandler_writeU64, cpiHandler_writeU8]
    · simp only [stackSp_writeU64, stackSp_writeU8]
    · intro x hx
      rw [hbN.symm] at hx
      simp (disch := frame_disch) only [m_w64_out, m_w8_out]
      try rfl
    · simp only [decodeCpiInvocation, decodeCpiInfos, infosFrom, infoAt, UInt64.reduceToNat, memRead64,
        CpiInvocation.mk.injEq, List.cons.injEq, CpiAccountInfo.mk.injEq, and_true, UInt64.add_assoc,
        UInt64.reduceAdd]
      rw [← UInt64.add_zero (s.stackSp - 328)]
      simp only [UInt64.add_assoc, UInt64.reduceAdd]
      simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, m_w64_off, m_w8_off,
        mem_writeU8_self, true_and, and_self]
    · simp only [decodeMetas, metasFrom, decodeSeedGroup.readU64m, readU64_mk, UInt64.add_assoc, UInt64.reduceAdd,
        UInt64.reduceToNat]
      simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, m_w64_off, m_w8_off,
        mem_writeU8_self]
  · simp only [accsFrom, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, UInt64.reduceToNat, UInt64.add_assoc, UInt64.reduceAdd] at hA
    obtain ⟨hA0, hA1⟩ := hA
    have B0 : s.stackSp.toNat ≤ (s.readU64 accs).toNat ∧ (s.readU64 accs).toNat + 2 ^ 12 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := hA0; omega
    obtain ⟨g0, g0'⟩ := fact _ B0 80 (by decide)
    have y0_1 := hx _ B0 1 (by decide)
    have y0_2 := hx _ B0 2 (by decide)
    have y0_3 := hx _ B0 3 (by decide)
    have x0_8 := hx accs haccs' 8 (by decide)
    have x0_9 := hx accs haccs' 9 (by decide)
    have B1 : s.stackSp.toNat ≤ (s.readU64 (accs + 16)).toNat ∧ (s.readU64 (accs + 16)).toNat + 2 ^ 12 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := hA1; omega
    obtain ⟨g1, g1'⟩ := fact _ B1 80 (by decide)
    have y1_1 := hx _ B1 1 (by decide)
    have y1_2 := hx _ B1 2 (by decide)
    have y1_3 := hx _ B1 3 (by decide)
    obtain ⟨f1, f1'⟩ := fact accs haccs' 16 (by decide)
    have x1_8 := hx accs haccs' 24 (by decide)
    have x1_9 := hx accs haccs' 25 (by decide)
    clear fact hx
    repeat
      first
      | (rw [ite_cond_eq_false _ _ (by decide)] at h)
      | (rw [ite_cond_eq_true _ _ (by decide)] at h)
      | (obtain ⟨_, _, h1, h⟩ := bind_ok h
         first
         | (simp only [rawStoreU64, rawStoreU8, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1)
         | (simp only [rawLoadU64_apply, rawLoadU8_apply, SvmStep.ok.injEq, SvmState.readU8] at h1
            obtain ⟨hv, rfl⟩ := h1
            try simp (disch := frame_disch) only [rd_w64_above, rd_w8_above, m_w64_out, m_w8_out,
              readU64_setStackSp] at hv
            subst hv))
    obtain ⟨rc, s1, heq, h⟩ := bind_ok h
    have hrc : rc = 0 := by
      by_cases h0 : rc = 0
      · exact h0
      · simp [require_apply, h0] at h
    subst hrc
    simp [require_apply] at h
    subst h
    refine ⟨_, ?_, ?_, ?_, ?_, ?_, heq⟩
    · simp only [cpiHandler_writeU64, cpiHandler_writeU8]
    · simp only [stackSp_writeU64, stackSp_writeU8]
    · intro x hx
      rw [hbN.symm] at hx
      simp (disch := frame_disch) only [m_w64_out, m_w8_out]
      try rfl
    · simp only [decodeCpiInvocation, decodeCpiInfos, infosFrom, infoAt, UInt64.reduceToNat, memRead64,
        CpiInvocation.mk.injEq, List.cons.injEq, CpiAccountInfo.mk.injEq, and_true, UInt64.add_assoc,
        UInt64.reduceAdd]
      rw [← UInt64.add_zero (s.stackSp - 328)]
      simp only [UInt64.add_assoc, UInt64.reduceAdd]
      simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, m_w64_off, m_w8_off,
        mem_writeU8_self, true_and, and_self]
    · simp only [decodeMetas, metasFrom, decodeSeedGroup.readU64m, readU64_mk, UInt64.add_assoc, UInt64.reduceAdd,
        UInt64.reduceToNat]
      simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, m_w64_off, m_w8_off,
        mem_writeU8_self]
  · simp only [accsFrom, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, UInt64.reduceToNat, UInt64.add_assoc, UInt64.reduceAdd] at hA
    obtain ⟨hA0, hA1, hA2⟩ := hA
    have B0 : s.stackSp.toNat ≤ (s.readU64 accs).toNat ∧ (s.readU64 accs).toNat + 2 ^ 12 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := hA0; omega
    obtain ⟨g0, g0'⟩ := fact _ B0 80 (by decide)
    have y0_1 := hx _ B0 1 (by decide)
    have y0_2 := hx _ B0 2 (by decide)
    have y0_3 := hx _ B0 3 (by decide)
    have x0_8 := hx accs haccs' 8 (by decide)
    have x0_9 := hx accs haccs' 9 (by decide)
    have B1 : s.stackSp.toNat ≤ (s.readU64 (accs + 16)).toNat ∧ (s.readU64 (accs + 16)).toNat + 2 ^ 12 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := hA1; omega
    obtain ⟨g1, g1'⟩ := fact _ B1 80 (by decide)
    have y1_1 := hx _ B1 1 (by decide)
    have y1_2 := hx _ B1 2 (by decide)
    have y1_3 := hx _ B1 3 (by decide)
    obtain ⟨f1, f1'⟩ := fact accs haccs' 16 (by decide)
    have x1_8 := hx accs haccs' 24 (by decide)
    have x1_9 := hx accs haccs' 25 (by decide)
    have B2 : s.stackSp.toNat ≤ (s.readU64 (accs + 32)).toNat ∧ (s.readU64 (accs + 32)).toNat + 2 ^ 12 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := hA2; omega
    obtain ⟨g2, g2'⟩ := fact _ B2 80 (by decide)
    have y2_1 := hx _ B2 1 (by decide)
    have y2_2 := hx _ B2 2 (by decide)
    have y2_3 := hx _ B2 3 (by decide)
    obtain ⟨f2, f2'⟩ := fact accs haccs' 32 (by decide)
    have x2_8 := hx accs haccs' 40 (by decide)
    have x2_9 := hx accs haccs' 41 (by decide)
    clear fact hx
    repeat
      first
      | (rw [ite_cond_eq_false _ _ (by decide)] at h)
      | (rw [ite_cond_eq_true _ _ (by decide)] at h)
      | (obtain ⟨_, _, h1, h⟩ := bind_ok h
         first
         | (simp only [rawStoreU64, rawStoreU8, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1)
         | (simp only [rawLoadU64_apply, rawLoadU8_apply, SvmStep.ok.injEq, SvmState.readU8] at h1
            obtain ⟨hv, rfl⟩ := h1
            try simp (disch := frame_disch) only [rd_w64_above, rd_w8_above, m_w64_out, m_w8_out,
              readU64_setStackSp] at hv
            subst hv))
    obtain ⟨rc, s1, heq, h⟩ := bind_ok h
    have hrc : rc = 0 := by
      by_cases h0 : rc = 0
      · exact h0
      · simp [require_apply, h0] at h
    subst hrc
    simp [require_apply] at h
    subst h
    refine ⟨_, ?_, ?_, ?_, ?_, ?_, heq⟩
    · simp only [cpiHandler_writeU64, cpiHandler_writeU8]
    · simp only [stackSp_writeU64, stackSp_writeU8]
    · intro x hx
      rw [hbN.symm] at hx
      simp (disch := frame_disch) only [m_w64_out, m_w8_out]
      try rfl
    · simp only [decodeCpiInvocation, decodeCpiInfos, infosFrom, infoAt, UInt64.reduceToNat, memRead64,
        CpiInvocation.mk.injEq, List.cons.injEq, CpiAccountInfo.mk.injEq, and_true, UInt64.add_assoc,
        UInt64.reduceAdd]
      rw [← UInt64.add_zero (s.stackSp - 328)]
      simp only [UInt64.add_assoc, UInt64.reduceAdd]
      simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, m_w64_off, m_w8_off,
        mem_writeU8_self, true_and, and_self]
    · simp only [decodeMetas, metasFrom, decodeSeedGroup.readU64m, readU64_mk, UInt64.add_assoc, UInt64.reduceAdd,
        UInt64.reduceToNat]
      simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, m_w64_off, m_w8_off,
        mem_writeU8_self]
  · simp only [accsFrom, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, UInt64.reduceToNat, UInt64.add_assoc, UInt64.reduceAdd] at hA
    obtain ⟨hA0, hA1, hA2, hA3⟩ := hA
    have B0 : s.stackSp.toNat ≤ (s.readU64 accs).toNat ∧ (s.readU64 accs).toNat + 2 ^ 12 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := hA0; omega
    obtain ⟨g0, g0'⟩ := fact _ B0 80 (by decide)
    have y0_1 := hx _ B0 1 (by decide)
    have y0_2 := hx _ B0 2 (by decide)
    have y0_3 := hx _ B0 3 (by decide)
    have x0_8 := hx accs haccs' 8 (by decide)
    have x0_9 := hx accs haccs' 9 (by decide)
    have B1 : s.stackSp.toNat ≤ (s.readU64 (accs + 16)).toNat ∧ (s.readU64 (accs + 16)).toNat + 2 ^ 12 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := hA1; omega
    obtain ⟨g1, g1'⟩ := fact _ B1 80 (by decide)
    have y1_1 := hx _ B1 1 (by decide)
    have y1_2 := hx _ B1 2 (by decide)
    have y1_3 := hx _ B1 3 (by decide)
    obtain ⟨f1, f1'⟩ := fact accs haccs' 16 (by decide)
    have x1_8 := hx accs haccs' 24 (by decide)
    have x1_9 := hx accs haccs' 25 (by decide)
    have B2 : s.stackSp.toNat ≤ (s.readU64 (accs + 32)).toNat ∧ (s.readU64 (accs + 32)).toNat + 2 ^ 12 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := hA2; omega
    obtain ⟨g2, g2'⟩ := fact _ B2 80 (by decide)
    have y2_1 := hx _ B2 1 (by decide)
    have y2_2 := hx _ B2 2 (by decide)
    have y2_3 := hx _ B2 3 (by decide)
    obtain ⟨f2, f2'⟩ := fact accs haccs' 32 (by decide)
    have x2_8 := hx accs haccs' 40 (by decide)
    have x2_9 := hx accs haccs' 41 (by decide)
    have B3 : s.stackSp.toNat ≤ (s.readU64 (accs + 48)).toNat ∧ (s.readU64 (accs + 48)).toNat + 2 ^ 12 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := hA3; omega
    obtain ⟨g3, g3'⟩ := fact _ B3 80 (by decide)
    have y3_1 := hx _ B3 1 (by decide)
    have y3_2 := hx _ B3 2 (by decide)
    have y3_3 := hx _ B3 3 (by decide)
    obtain ⟨f3, f3'⟩ := fact accs haccs' 48 (by decide)
    have x3_8 := hx accs haccs' 56 (by decide)
    have x3_9 := hx accs haccs' 57 (by decide)
    clear fact hx
    repeat
      first
      | (rw [ite_cond_eq_false _ _ (by decide)] at h)
      | (rw [ite_cond_eq_true _ _ (by decide)] at h)
      | (obtain ⟨_, _, h1, h⟩ := bind_ok h
         first
         | (simp only [rawStoreU64, rawStoreU8, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1)
         | (simp only [rawLoadU64_apply, rawLoadU8_apply, SvmStep.ok.injEq, SvmState.readU8] at h1
            obtain ⟨hv, rfl⟩ := h1
            try simp (disch := frame_disch) only [rd_w64_above, rd_w8_above, m_w64_out, m_w8_out,
              readU64_setStackSp] at hv
            subst hv))
    obtain ⟨rc, s1, heq, h⟩ := bind_ok h
    have hrc : rc = 0 := by
      by_cases h0 : rc = 0
      · exact h0
      · simp [require_apply, h0] at h
    subst hrc
    simp [require_apply] at h
    subst h
    refine ⟨_, ?_, ?_, ?_, ?_, ?_, heq⟩
    · simp only [cpiHandler_writeU64, cpiHandler_writeU8]
    · simp only [stackSp_writeU64, stackSp_writeU8]
    · intro x hx
      rw [hbN.symm] at hx
      simp (disch := frame_disch) only [m_w64_out, m_w8_out]
      try rfl
    · simp only [decodeCpiInvocation, decodeCpiInfos, infosFrom, infoAt, UInt64.reduceToNat, memRead64,
        CpiInvocation.mk.injEq, List.cons.injEq, CpiAccountInfo.mk.injEq, and_true, UInt64.add_assoc,
        UInt64.reduceAdd]
      rw [← UInt64.add_zero (s.stackSp - 328)]
      simp only [UInt64.add_assoc, UInt64.reduceAdd]
      simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, m_w64_off, m_w8_off,
        mem_writeU8_self, true_and, and_self]
    · simp only [decodeMetas, metasFrom, decodeSeedGroup.readU64m, readU64_mk, UInt64.add_assoc, UInt64.reduceAdd,
        UInt64.reduceToNat]
      simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, m_w64_off, m_w8_off,
        mem_writeU8_self]

end LaunchpadProofs
