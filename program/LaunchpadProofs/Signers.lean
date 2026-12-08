import LaunchpadProofs.Cpi

/-!
# Config's address, and how to use the signer clauses

`createConfig` allocates Config with a call that asks Config's signature (its meta's signer byte is 1) and passes
one seed group, `["config", bump]`. Under Agave's signer rule (`Kit.AgaveSigners`), a successful call's signer is
one the caller holds or one its seeds derive: `createConfig_pda` says Config's key is the address
`["config", bump]` derives with the program's id, unless the caller held Config's signature. InitConfig refuses a
Config that signed (`InitOk.cfgNotSigner`), which is what makes the second case one of the caller's other accounts.

Every signer clause in this library (`InitRun`, `OpenRun`, `LaunchDone`, the transfer and burn records) has the
form `∀ cs pid, AgaveSigners s.cpiHandler cs pid → ¬ cs key → createProgramAddress seeds pid = some key`. To use
one for an invocation, take `cs := Kit.InputSigners s accs`, the keys of the instruction's input accounts whose
signer flag is set as the instruction began, and `pid` the program's id (the 32 bytes at `progIdOf s` when the
input is the loader's). That `AgaveSigners s.cpiHandler (InputSigners s accs) pid` holds is Agave's signer rule
for this invocation (`invoke_context.rs`): an assumption about the runtime, not proven here. `not_inputSigner`
discharges `¬ cs key` from what the program checked: the account's signer flag clear, and no other input record
with its key (the loader serializes each distinct key once, and a duplicate entry points to that record).
-/

namespace LaunchpadProofs

open LeanSVM LeanSVM.CPI Kit Launchpad LeanAmm

set_option linter.unusedSimpArgs false

/-- An input account whose signer flag is clear, when no other input record has its key, is not one of the
caller's signers. -/
theorem not_inputSigner {s : SvmState} {accs : List AccountView} {a : AccountView}
    (hns : s.readU8 (a + 1) = 0)
    (huniq : ∀ b ∈ accs, bytesAt s.mem (b + 8) 32 = bytesAt s.mem (a + 8) 32 → b = a) :
    ¬ InputSigners s accs (bytesAt s.mem (a + 8) 32) := by
  rintro ⟨b, hb, hs, hk⟩
  rw [huniq b hb hk] at hs
  exact hs hns

/-- Config's first seed: the six bytes of `config`. -/
def configSeed : ByteArray := ⟨#[0x63, 0x6f, 0x6e, 0x66, 0x69, 0x67]⟩

set_option maxHeartbeats 8000000 in
/-- The address Config was allocated at: the one `["config", bump]` derives with the program's id, unless the
caller held Config's signature. -/
theorem createConfig_pda {sys cfg progId : Ptr} {bump : UInt8} {s s' : SvmState} {u : Unit}
    (hsp : 1000 ≤ s.stackSp.toNat) (hS : AboveStack s.stackSp sys) (hC : AboveStack s.stackSp cfg)
    (h : createConfig sys cfg progId bump s = .ok u s') :
    ∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
      ¬ cs (bytesAt s.mem (cfg + 8) 32) →
      createProgramAddress [configSeed, ⟨#[bump]⟩] pid = some (bytesAt s.mem (cfg + 8) 32) := by
  intro cs pid hA hns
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
  have T0sig : t0.mem (b + 9) = 1 := by
    subst ht0; simp (disch := frame_disch) only [m_w64_off, m_w8_off, m_w32_off, mem_writeU8_self]
  -- the seeds the call passes
  have T0w : t0.readU64 (b + 56) = b + 24 ∧ t0.readU64 (b + 64) = 2 ∧ t0.readU64 (b + 24) = b + 16 ∧
      t0.readU64 (b + 32) = 6 ∧ t0.readU64 (b + 40) = b + 22 ∧ t0.readU64 (b + 48) = 1 := by
    subst ht0; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have T0b : t0.mem (b + 16) = 0x63 ∧ t0.mem (b + 17) = 0x6f ∧ t0.mem (b + 18) = 0x6e ∧ t0.mem (b + 19) = 0x66 ∧
      t0.mem (b + 20) = 0x69 ∧ t0.mem (b + 21) = 0x67 ∧ t0.mem (b + 22) = bump := by
    subst ht0; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := frame_disch) only [m_w64_off, m_w8_off, m_w32_off, mem_writeU8_self] <;>
      (try simp only [SvmState.writeU64, UInt64.add_assoc, UInt64.reduceAdd]) <;>
      (try simp (disch := frame_disch) only [m_w32_b0, m_w32_b1, m_w32_b2, m_w32_b3, m_w32_off]) <;>
      decide
  clear ht0
  obtain ⟨S1, S2⟩ := hS; obtain ⟨C1, C2⟩ := hC
  obtain ⟨t1, H1, Sp1, F1, D1, M1, I1⟩ := cpiExec_ok (Or.inl rfl) (by rw [T0sp]; omega)
    (by rw [T0sp]; exact ⟨by omega, S2⟩) (by rw [T0sp]; omega)
    (by simp only [accsFrom, UInt64.reduceToNat, List.mem_singleton, forall_eq, T0acc, T0sp]; exact ⟨by omega, C2⟩) h1
  rw [T0sp] at Sp1 F1 D1 M1 I1
  have e8 : (cfg + 8).toNat = cfg.toNat + 8 := by lin
  have hkey : bytesAt t1.mem (cfg + 8) 32 = bytesAt s.mem (cfg + 8) 32 :=
    (bytes_of (by omega) fun x h1 h2 => F1 x (Or.inr (by omega))).trans
      (bytes_of (by omega) fun x h1 h2 => T0m x (Or.inr (by omega)))
  have hseed : (b + 56 == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro e
    have := congrArg UInt64.toNat e; rw [UInt64.toNat_add] at this; simp at this; omega
  rw [hseed] at D1 I1
  simp only [Bool.false_eq_true, ite_false] at D1 I1
  rw [← hkey] at hns ⊢
  obtain ⟨g, hg, hd⟩ := sysInvokeSignedC_signer_derived (s := t1) (by rw [H1, T0h]; exact hA) I1 (by
    unfold signerKeys
    rw [D1]; dsimp only
    rw [M1]
    simp only [metasFrom, UInt64.reduceToNat, T0acc, T0sig, List.filter_cons, List.filter_nil, List.map_cons,
      List.map_nil, List.mem_singleton]
    simp) hns
  -- the seeds, read back: `["config", bump]`
  have R : ∀ c : UInt64, c.toNat < 100 → t1.readU64 (b + c) = t0.readU64 (b + c) := fun c hc =>
    frame_word F1 ⟨by rw [UInt64.toNat_add]; omega, by rw [UInt64.toNat_add]; omega⟩
  have Mb : ∀ c : UInt64, c.toNat < 100 → t1.mem (b + c) = t0.mem (b + c) := fun c hc =>
    F1 _ (Or.inr (by rw [UInt64.toNat_add]; omega))
  simp only [UInt64.reduceToNat, decodeSeeds, List.mem_singleton, decodeSeedGroup.readU64m, readU64_mk,
    UInt64.add_assoc, UInt64.reduceAdd] at hg
  rw [R 56 (by decide), R 64 (by decide), T0w.1, T0w.2.1] at hg
  simp only [UInt64.reduceToNat, decodeSeedGroup, decodeSeedGroup.readU64m, readU64_mk, UInt64.add_assoc,
    UInt64.reduceAdd] at hg
  rw [R 24 (by decide), R 32 (by decide), R 40 (by decide), R 48 (by decide), T0w.2.2.1, T0w.2.2.2.1,
    T0w.2.2.2.2.1, T0w.2.2.2.2.2] at hg
  simp only [UInt64.reduceToNat, show min 6 33 = 6 from rfl, show min 1 33 = 1 from rfl] at hg
  subst hg
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := T0b
  have b6 : bytesAt t1.mem (b + 16) 6 = configSeed := by
    have : bytesAt t1.mem (b + 16) 6 = ⟨#[t1.mem (b + 16), t1.mem (b + 16 + 1), t1.mem (b + 16 + 2),
        t1.mem (b + 16 + 3), t1.mem (b + 16 + 4), t1.mem (b + 16 + 5)]⟩ := by
      simp [bytesAt, List.range_succ]
    rw [this]; simp only [UInt64.add_assoc, UInt64.reduceAdd]
    rw [Mb 16 (by decide), Mb 17 (by decide), Mb 18 (by decide), Mb 19 (by decide), Mb 20 (by decide),
      Mb 21 (by decide), c0, c1, c2, c3, c4, c5]
    rfl
  have b1 : bytesAt t1.mem (b + 22) 1 = ⟨#[bump]⟩ := by
    rw [bytesAt_one, Mb 22 (by decide), c6]
  rw [b6, b1] at hd
  exact hd

end LaunchpadProofs
