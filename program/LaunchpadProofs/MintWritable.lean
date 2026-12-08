import Kit

/-!
# A successful `MintTo` had its mint and destination writable

Kit's `tokenMintToSigned_ok` reports what a successful signed `MintTo` moved, but not that the token program's
success required the mint and the destination to be writable in the call's account infos (`MintToDone`).
`cpiExecMT_writable` is Kit's `cpiExecMT_ok` with two more facts: the infos' writable bytes are the accounts'
header bytes (offset 2) as the caller had them. `tokenMintToSigned_writable` puts them together with the handler's
`MintToSpec`: a successful signed `MintTo` was given a writable mint and a writable destination.
-/

namespace LaunchpadProofs

open LeanSVM LeanSVM.CPI Kit

set_option maxHeartbeats 2000000 in
/-- Kit's `cpiExecMT_ok`, with the writable bytes of the first two account infos: the mint's and the
destination's header bytes. -/
theorem cpiExecMT_writable {tp mint dest auth : AccountView} {accs amt sig : UInt64} {s s' : SvmState} {u : Unit}
    (hsp : 272 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hmint : AboveStack s.stackSp mint) (hdst : AboveStack s.stackSp dest)
    (hauth : AboveStack s.stackSp auth)
    (a0 : s.readU64 (accs + 0) = mint) (a1 : s.readU64 (accs + 8) = dest) (a2 : s.readU64 (accs + 16) = auth)
    (h : cpiExecMT tp accs amt sig s = .ok u s') :
    ∃ t : SvmState, t.cpiHandler = s.cpiHandler ∧ t.stackSp = s.stackSp - 272 ∧
      (∀ x : UInt64, x.toNat < (s.stackSp - 272).toNat ∨ s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
      t.readU64 (s.stackSp - 272 + 0) = tp + 8 ∧
      t.readU64 (s.stackSp - 272 + 24) = s.stackSp - 272 + 256 ∧
      t.readU64 (s.stackSp - 272 + 32) = 9 ∧ t.mem (s.stackSp - 272 + 256) = 7 ∧
      t.readU64 (s.stackSp - 272 + 88) = mint + 8 ∧ t.readU64 (s.stackSp - 272 + 104) = s.readU64 (mint + 80) ∧
      t.readU64 (s.stackSp - 272 + 112) = mint + 88 ∧ t.readU64 (s.stackSp - 272 + 160) = s.readU64 (dest + 80) ∧
      t.readU64 (s.stackSp - 272 + 168) = dest + 88 ∧ t.readU64 (s.stackSp - 272 + 200) = auth + 8 ∧
      t.mem (s.stackSp - 272 + 137) = s.mem (mint + 2) ∧ t.mem (s.stackSp - 272 + 193) = s.mem (dest + 2) ∧
      sysInvokeSignedC (s.stackSp - 272) (s.stackSp - 272 + 88) 3 sig 1 t = .ok 0 s' := by
  have hbN : (s.stackSp - 272).toNat + 272 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  have fact (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (s.stackSp - 272).toNat + 272 ≤ (a + c).toNat ∧ (a + c).toNat + 8 < 2 ^ 64 := by
    obtain ⟨h1, h2⟩ := ha; rw [UInt64.toNat_add]; omega
  have hbR : (s.stackSp - 272).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := htp; omega
  have hx (a : UInt64) (ha : AboveStack s.stackSp a) (c : UInt64) (hc : c.toNat ≤ 2 ^ 20) :
      (a + c).toNat < (s.stackSp - 272).toNat ∨ (s.stackSp - 272).toNat + 272 ≤ (a + c).toNat :=
    Or.inr (fact a ha c hc).1
  obtain ⟨hm80, hm80'⟩ := fact _ hmint 80 (by decide)
  have xm1 := hx _ hmint 1 (by decide); have xm2 := hx _ hmint 2 (by decide); have xm3 := hx _ hmint 3 (by decide)
  obtain ⟨hd80, hd80'⟩ := fact _ hdst 80 (by decide)
  have xd1 := hx _ hdst 1 (by decide); have xd2 := hx _ hdst 2 (by decide); have xd3 := hx _ hdst 3 (by decide)
  obtain ⟨ha80, ha80'⟩ := fact _ hauth 80 (by decide)
  have xa1 := hx _ hauth 1 (by decide); have xa2 := hx _ hauth 2 (by decide); have xa3 := hx _ hauth 3 (by decide)
  clear fact hx
  unfold cpiExecMT writeMeta writeAccountInfo writeInstruction storeU64 storeU8 loadU64 stackAlloc
    AccountView.dataLen AccountView.keyPtr AccountView.dataPtr AccountView.ownerPtr at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd, ABI.accKeyOffset, ABI.accLamportsOffset, ABI.accDataLenOffset,
    ABI.accDataOffset, ABI.accOwnerOffset, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
    ABI.accIsExecutableOffset, bind_assoc'] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h1
  obtain ⟨hv, rfl⟩ := h1; rw [a0] at hv; subst hv
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h1
  obtain ⟨hv, rfl⟩ := h1; rw [a1] at hv; subst hv
  obtain ⟨_, _, h1, h⟩ := bind_ok h; simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h1
  obtain ⟨hv, rfl⟩ := h1; rw [a2] at hv; subst hv
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  repeat
    obtain ⟨_, _, h1, h⟩ := bind_ok h
    first
    | (simp only [rawStoreU64, rawStoreU8, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1)
    | (simp only [rawLoadU64_apply, rawLoadU8_apply, SvmStep.ok.injEq, SvmState.readU8] at h1
       obtain ⟨hv, rfl⟩ := h1
       simp (disch := frame_disch) only [rd_w64_above, rd_w8_above, m_w64_out, m_w8_out,
         readU64_setStackSp] at hv
       subst hv)
  obtain ⟨rc, s1, heq, h⟩ := bind_ok h
  have hrc : rc = 0 := by
    by_cases h0 : rc = 0
    · exact h0
    · simp [require_apply, h0] at h
  subst hrc
  simp [require_apply] at h
  subst h
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, heq⟩
  · simp only [cpiHandler_writeU64, cpiHandler_writeU8]
  · simp only [stackSp_writeU64, stackSp_writeU8]
  · intro x hx
    rw [hbN.symm] at hx
    simp (disch := frame_disch) only [m_w64_out, m_w8_out]
  all_goals simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, m_w64_off,
    m_w8_off, mem_writeU8_self]

set_option maxHeartbeats 2000000 in
/-- A successful signed `MintTo`, under the token program's spec, was given a writable mint and a writable
destination: their header bytes (offset 2) were nonzero before the call. -/
theorem tokenMintToSigned_writable {tp mint dest pda : AccountView} {amt : UInt64} {tag : UInt32} {keySeed : Ptr}
    {bump : UInt8} {s s' : SvmState} {u : Unit} {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hsp : 368 ≤ s.stackSp.toNat)
    (htp : AboveStack s.stackSp tp) (hmint : AboveStack s.stackSp mint) (hdst : AboveStack s.stackSp dest)
    (hpda : AboveStack s.stackSp pda)
    (hT : MintToSpec s.cpiHandler K) (hprog : key s (tp + 8) = K)
    (h : tokenMintToSigned tp mint dest pda amt tag keySeed bump s = .ok u s') :
    s.readU8 (mint + 2) ≠ 0 ∧ s.readU8 (dest + 2) ≠ 0 := by
  have h368 : (s.stackSp - 368).toNat + 368 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]; simp; omega
  have e : s.stackSp - 96 - 272 = s.stackSp - 368 := by
    rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl
  rw [tokenMintToSigned_eq] at h
  unfold stackAlloc storeU64 storeU32 storeU8 at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  have hbN : (s.stackSp - 96).toNat + 96 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hbR : (s.stackSp - 96).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := htp; omega
  rw [← e] at h368
  generalize s.stackSp - 96 = b at h hbN hbR h368
  repeat
    obtain ⟨_, _, h1, h⟩ := bind_ok h
    simp only [rawStoreU64, rawStoreU32, rawStoreU8, SvmStep.ok.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
  have hsp' : b.toNat ≤ s.stackSp.toNat := by omega
  obtain ⟨S1, hS1, h⟩ : ∃ S1 : SvmState, S1 = _ ∧ cpiExecMT tp b amt (b + 80) S1 = .ok u s' := ⟨_, rfl, h⟩
  have frS : ∀ x : UInt64, x.toNat < b.toNat ∨ s.stackSp.toNat ≤ x.toNat → S1.mem x = s.mem x := by
    intro x hx; rw [← hbN] at hx; rw [hS1]
    simp (disch := frame_disch) only [m_w64_out, m_w8_out, m_w32_out]
  have fw : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat ∧ a.toNat + 2 ^ 23 < 2 ^ 64 → S1.readU64 a = s.readU64 a :=
    fun a ha => frame_word frS (by omega)
  have hsS : S1.stackSp = b := by rw [hS1]; simp
  have hhS : S1.cpiHandler = s.cpiHandler := by rw [hS1]; simp
  have hsp'' : S1.stackSp.toNat ≤ s.stackSp.toNat := hsS ▸ hsp'
  obtain ⟨t, hh, hts, frT, f0, f1, f2, f3, i0k, i0l, i0d, i1l, i1d, i2k, w0, w1, heq⟩ :=
    cpiExecMT_writable (s := S1) (by rw [hS1]; simp; omega) (htp.mono hsp'') (hmint.mono hsp'') (hdst.mono hsp'')
      (hpda.mono hsp'')
      (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off])
      (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off])
      (by rw [hS1]; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]) h
  rw [UInt64.add_zero] at f0
  rw [hsS] at hts frT f0 f1 f2 f3 i0k i0l i0d i1l i1d i2k w0 w1 heq
  -- the handler succeeded, so the token program's checks held of the infos the call passed
  obtain ⟨h0, -⟩ := sysInvoke_ran heq
  have r : ∀ p, memReadU64 t.mem p = t.readU64 p := fun _ => rfl
  have ea (a : UInt64) (c d : UInt64) : a + c + d = a + (c + d) := UInt64.add_assoc _ _ _
  have hinfos : (decodeCpiInvocation t.mem (b - 272) (b - 272 + 88) 3 (b + 80) 1).infos =
      decodeCpiInfos t.mem (b - 272 + 88) 3 := rfl
  simp only [decodeCpiInfos, r, ea, UInt64.reduceAdd] at hinfos
  have D := hT t.mem _ _ _ _ _
    (by
      show key t (memReadU64 t.mem (b - 272)) = _
      rw [r, f0, ← hprog]; unfold key
      simp only [ea, UInt64.reduceAdd]
      rw [frame_word frT (by have := htp.add 8 (by decide); omega),
        frame_word frT (by have := htp.add 16 (by decide); omega),
        frame_word frT (by have := htp.add 24 (by decide); omega),
        frame_word frT (by have := htp.add 32 (by decide); omega),
        fw _ (htp.add 8 (by decide)), fw _ (htp.add 16 (by decide)), fw _ (htp.add 24 (by decide)),
        fw _ (htp.add 32 (by decide))])
    (by show 9 ≤ memReadU64 t.mem (b - 272 + 32); rw [r, f2]; decide)
    (by show t.mem (memReadU64 t.mem (b - 272 + 24)) = 7; rw [r, f1, f3])
    hinfos (by rw [← hhS, ← hh]; exact h0)
  obtain ⟨-, -, -, wm, wd, -⟩ := D
  simp only [bne_iff_ne, ne_eq] at wm wd
  rw [w0] at wm; rw [w1] at wd
  have m2 := frS (mint + 2) (Or.inr (hmint.add 2 (by decide)).1)
  have d2 := frS (dest + 2) (Or.inr (hdst.add 2 (by decide)).1)
  exact ⟨by show s.mem _ ≠ 0; rw [← m2]; exact wm, by show s.mem _ ≠ 0; rw [← d2]; exact wd⟩

end LaunchpadProofs
