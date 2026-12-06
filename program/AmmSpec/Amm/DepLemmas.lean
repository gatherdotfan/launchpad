import AmmSpec.Amm.WLemmas
import AmmSpec.Amm.MulDivCeil
import AmmSpec.Amm.Isqrt
import AmmSpec.Amm.CheckMint

/-!
# The source's signed mint, as a deposit uses it

`tmts_facts`: lean-svm's `tokenMintToSigned` lays out its 96 bytes (the three accounts, then the seeds) and calls
`cpiExecMT`; the seeds lie as `seedView_layout` reads them, 8 bytes below the frame (`b + 8` is the frame).
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

theorem tmts_src (tp mint dst pda amt : UInt64) (tag : UInt32) (key : UInt64) (bump : UInt8) (t : SvmState) :
    CPI.tokenMintToSigned tp mint dst pda amt tag key bump t =
      Kit.cpiExecMT tp (t.stackSp - 96) amt (t.stackSp - 96 + 80)
        (((((((((((((({ t with stackSp := t.stackSp - 96 } : SvmState).writeU64 (t.stackSp - 96 + 0) mint).writeU64
          (t.stackSp - 96 + 8) dst).writeU64 (t.stackSp - 96 + 16) pda).writeU32
          (t.stackSp - 96 + 24 + 0) tag).writeU8 (t.stackSp - 96 + 24 + 4) bump).writeU64
          (t.stackSp - 96 + 32 + 0) (t.stackSp - 96 + 24)).writeU64 (t.stackSp - 96 + 32 + 8) 4).writeU64
          (t.stackSp - 96 + 32 + 16) key).writeU64 (t.stackSp - 96 + 32 + 24) 32).writeU64 (t.stackSp - 96 + 32 + 32)
          (t.stackSp - 96 + 24 + 4)).writeU64 (t.stackSp - 96 + 32 + 40) 1).writeU64 (t.stackSp - 96 + 80 + 0)
          (t.stackSp - 96 + 32)).writeU64 (t.stackSp - 96 + 80 + 8) 3) := by
  rw [Kit.tokenMintToSigned_eq]
  simp (config := { implicitDefEqProofs := false }) only [↓bind_apply, stackAlloc, rawStackAlloc, storeU64, storeU32,
    storeU8, rawStoreU64, rawStoreU32, rawStoreU8, andThen_ok, UInt64.reduceAdd, UInt64.reduceAnd]

/-- The source's signed mint: its frame from `b + 8` (accounts, then the seeds as `seedView_layout` reads them from
`b`), then `cpiExecMT`. -/
theorem tmts_facts (tp mint dst pda amt : UInt64) (tag : UInt32) (key : UInt64) (bump : UInt8)
    (t : SvmState) (hsp : 1024 ≤ t.stackSp.toNat) (hsp' : t.stackSp.toNat ≤ inputStart.toNat) :
    ∃ S2 : SvmState, CPI.tokenMintToSigned tp mint dst pda amt tag key bump t =
      Kit.cpiExecMT tp (t.stackSp - 104 + 8) amt (t.stackSp - 104 + 88) S2 ∧
      S2.cpiHandler = t.cpiHandler ∧ S2.stackSp = t.stackSp - 104 + 8 ∧ AgreeFrom inputStart S2 t ∧
      S2.readU64 (t.stackSp - 104 + 8) = mint ∧ S2.readU64 (t.stackSp - 104 + 16) = dst ∧
      S2.readU64 (t.stackSp - 104 + 24) = pda ∧
      memReadU64 S2.mem (t.stackSp - 104 + 88) = t.stackSp - 104 + 40 ∧ memReadU64 S2.mem (t.stackSp - 104 + 96) = 3 ∧
      memReadU64 S2.mem (t.stackSp - 104 + 40) = t.stackSp - 104 + 32 ∧ memReadU64 S2.mem (t.stackSp - 104 + 48) = 4 ∧
      memReadU64 S2.mem (t.stackSp - 104 + 56) = key ∧ memReadU64 S2.mem (t.stackSp - 104 + 64) = 32 ∧
      memReadU64 S2.mem (t.stackSp - 104 + 72) = t.stackSp - 104 + 36 ∧ memReadU64 S2.mem (t.stackSp - 104 + 80) = 1 ∧
      S2.mem (t.stackSp - 104 + 32) = tag.toUInt8 ∧ S2.mem (t.stackSp - 104 + 33) = (tag >>> 8).toUInt8 ∧
      S2.mem (t.stackSp - 104 + 34) = (tag >>> 16).toUInt8 ∧ S2.mem (t.stackSp - 104 + 35) = (tag >>> 24).toUInt8 ∧
      S2.mem (t.stackSp - 104 + 36) = bump := by
  have hinN : inputStart.toNat = 17179869184 := rfl
  have e96 : t.stackSp - 96 = t.stackSp - 104 + 8 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega)), UInt64.toNat_add,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hs := tmts_src tp mint dst pda amt tag key bump t
  rw [e96] at hs
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at hs
  refine ⟨_, hs, ?_⟩
  have hbN : (t.stackSp - 104).toNat + 104 = t.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hin := inputStart.toNat_lt
  clear hs
  generalize t.stackSp - 104 = b at *
  have hb : b.toNat + 4096 < 2 ^ 64 := by omega
  try simp only [UInt64.add_assoc, UInt64.reduceAdd]
  have wb := Kit.mem_writeU32_bytes
    (((({ t with stackSp := b + 8 } : SvmState).writeU64 (b + 8) mint).writeU64 (b + 16) dst).writeU64 (b + 24) pda)
    (b + 32) tag
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at wb
  obtain ⟨w0, w1, w2, w3⟩ := wb
  refine ⟨rfl, rfl, ?_, ?_⟩
  · refine (((((((((((((((AgreeFrom.refl _ t).setStackSp (b + 8)).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_
      ).write32_left _ ?_).write8_left _ ?_).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_
      ).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_) <;>
      (rw [UInt64.toNat_add]; simp; omega)
  simp only [memReadU64_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | assumption) only [Kit.readU64_writeU64_same, Kit.rd_w64_off, Kit.rd_w8_off,
      Kit.rd_w32_off, Kit.m_w64_off, Kit.m_w8_off, Kit.mem_writeU8_self, w0, w1, w2, w3]

/-- The invocation is a `TransferChecked` to SPL Token or Token-2022: its program id (read as lean-svm's
`checkTokenOr2022Prog` reads it, four little-endian words) is one of the two token programs, and its data is 10
bytes starting with 12 (`TransferChecked`: the tag, the amount, the decimals). -/
def TokenTransferCall (m : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  ((memReadU64 m inv.progKeyPtr = CPI.TOKEN_PROG_W0 ∧ memReadU64 m (inv.progKeyPtr + 8) = CPI.TOKEN_PROG_W1 ∧
      memReadU64 m (inv.progKeyPtr + 16) = CPI.TOKEN_PROG_W2 ∧ memReadU64 m (inv.progKeyPtr + 24) = CPI.TOKEN_PROG_W3) ∨
    (memReadU64 m inv.progKeyPtr = CPI.TOKEN_2022_W0 ∧ memReadU64 m (inv.progKeyPtr + 8) = CPI.TOKEN_2022_W1 ∧
      memReadU64 m (inv.progKeyPtr + 16) = CPI.TOKEN_2022_W2 ∧ memReadU64 m (inv.progKeyPtr + 24) = CPI.TOKEN_2022_W3)) ∧
  inv.dataLen = 10 ∧ m inv.dataPtr = 12

/-- A token transfer leaves every account's data length as it found it: when a `TransferChecked` to SPL Token or
Token-2022 succeeds, and its account infos all point where Agave serializes accounts (`SerialInfo`), in what the
handler proposes, the 8 bytes of a writable info's length word (past its lamports) are the memory's, when they
held the info's length and no other account's info may write them (`OwnLenWord`).

Only these calls are constrained: the deposit relies on this for its transfers and nothing else. Agave plausibly
satisfies it: neither token program resizes an account in `TransferChecked` (it moves an amount between two token
accounts and never changes their lengths; resizing is `Reallocate`, a different instruction); a Token-2022
transfer hook it may call gets the accounts read-only and does not own them, so it cannot resize them either; and
with the infos laid out as Agave serializes accounts, the word is the account's serialized length, which
`cpi_common` writes back only as the account's new length, here the info's own. Without the premises it would not
hold of Agave: other instructions (System `Allocate`, `Reallocate`) resize accounts, and for an info pointing
elsewhere the word is not the account's length. -/
def CpiKeepsLens (h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)) : Prop :=
  ∀ m inv, TokenTransferCall m inv → (h m inv).1 = 0 → (∀ j ∈ inv.infos, SerialInfo j) → ∀ i ∈ inv.infos,
    i.isWritable = true → OwnLenWord m (h m inv).2 inv.infos i → ∀ k : UInt64, k < 8 →
    (h m inv).2 (i.lamportsPtr + 8 + k) = m (i.lamportsPtr + 8 + k)

theorem tokenProg_of_spl {s : SvmState} {acc : UInt64} (h : splToken s acc = true) : tokenProg s acc = true := by
  unfold splToken at h; unfold tokenProg; simp only at h ⊢; simp [h]

/-- The frame `tcBuf` of a transfer to an account checked to be a token program is a `TokenTransferCall`. -/
theorem tcBuf_call (m : SvmState) {b : UInt64} (tp src mint dst auth amt : UInt64) (dec : UInt8) (ip il sp sl : UInt64)
    (hb : b.toNat + 4096 < 2 ^ 64) (hb' : b.toNat + 344 ≤ inputStart.toNat) (htp : InInput tp)
    (ht : tokenProg m tp = true) :
    TokenTransferCall (tcBuf m b tp src mint dst auth amt dec).mem
      (decodeCpiInvocation (tcBuf m b tp src mint dst auth amt dec).mem b ip il sp sl) := by
  obtain ⟨h0, -, -, h3, h4⟩ := tcBuf_hdr m tp src mint dst auth amt dec hb
  have w : ∀ c : UInt64, c.toNat ≤ 32 → (tcBuf m b tp src mint dst auth amt dec).readU64 (tp + 8 + c) =
      m.readU64 (tp + 8 + c) := fun c hc => by
    refine Kit.readU64_congr fun k hk => tcBuf_frame _ _ _ _ _ _ _ _ hb _ (Or.inr ?_)
    have := htp.1; have := htp.2; have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add]; simp; omega
  unfold TokenTransferCall decodeCpiInvocation
  simp only [memReadU64_eq] at h0 h3 h4 ⊢
  rw [h0, h3, h4, tcBuf_tag _ _ _ _ _ _ _ _ hb]
  have w0 := w 0 (by decide); rw [UInt64.add_zero] at w0
  rw [w0, w 8 (by decide), w 16 (by decide), w 24 (by decide)]
  unfold tokenProg at ht
  simp only [UInt64.add_assoc, UInt64.reduceAdd, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc] at ht ⊢
  simpa using ht

/-- After a call that keeps lengths, the length word of an account `y` whose own info (if any) is the only one that
may write it. -/
theorem invoke_len_kept {ix ip il sp sl rc : UInt64} {s t : SvmState} {y : UInt64}
    (h : sysInvokeSignedC ix ip il sp sl s = .ok rc t) (hK : CpiKeepsLens s.cpiHandler)
    (hT : TokenTransferCall s.mem (decodeCpiInvocation s.mem ix ip il sp sl))
    (hS : ∀ i ∈ (decodeCpiInvocation s.mem ix ip il sp sl).infos, SerialInfo i)
    (hi : ∀ i ∈ (decodeCpiInvocation s.mem ix ip il sp sl).infos,
      (i.isWritable = true ∧ i.lamportsPtr = y + 72 ∧ i.dataLen = s.readU64 (y + 80)) ∨
      ∀ k : UInt64, k < 8 →
        cpiAccountWritable (s.cpiHandler s.mem (decodeCpiInvocation s.mem ix ip il sp sl)).2 i (y + 80 + k) = false) :
    t.readU64 (y + 80) = s.readU64 (y + 80) := by
  unfold sysInvokeSignedC at h
  split at h
  · cases h; rfl
  · try dsimp only at h
    generalize hinv : decodeCpiInvocation s.mem ix ip il sp sl = inv at h hi hT hS
    generalize hr : s.cpiHandler s.mem inv = r at h
    obtain ⟨rc', P⟩ := r
    try dsimp only at h
    split at h
    · cases h; rfl
    · rename_i hrc
      simp only [SvmStep.ok.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have hrc0 : (s.cpiHandler s.mem inv).1 = 0 := by simpa using hrc
      have hP : (s.cpiHandler s.mem inv).2 = P := by rw [hr]
      rw [hP] at hi
      apply Kit.readU64_congr
      intro k hk
      show (if cpiAddrWritable (s.cpiHandler s.mem inv).2 inv.infos (y + 80 + k) = true then
        (s.cpiHandler s.mem inv).2 (y + 80 + k) else s.mem (y + 80 + k)) = _
      rw [hP]
      split
      · rename_i hw
        obtain ⟨i, hmem, hwi⟩ := List.any_eq_true.mp hw
        rcases hi i hmem with ⟨hw', hl, hdl⟩ | hno
        · have e : y + 72 + 8 = y + 80 := by rw [UInt64.add_assoc]; rfl
          have own : OwnLenWord s.mem (s.cpiHandler s.mem inv).2 inv.infos i := by
            refine ⟨by rw [hl, e, hdl]; rfl, fun j hj hne k hk => ?_⟩
            rcases hi j hj with ⟨-, hl', -⟩ | hno
            · exact absurd (hl'.trans hl.symm) hne
            · rw [hP, hl, e]; exact hno k hk
          have := hK s.mem inv hT hrc0 hS i hmem hw' own k hk
          rw [hP, hl, e] at this
          exact this
        · rw [hno k hk] at hwi; cases hwi
      · rfl

/-- A source transfer leaves the length of each account `y` it was passed (as its `j`-th) as it was, under
`CpiKeepsLens`, when the other three lie apart from `y`'s length word. -/
theorem tc_len_kept {tp accs amt sig y : UInt64} {dec : UInt8} {S : SvmState} (j : UInt64) (hj : j < 4)
    (hK : CpiKeepsLens S.cpiHandler) (ht : tokenProg S tp = true) (htp : InInput tp)
    (hsp : 1024 ≤ S.stackSp.toNat) (hsp' : S.stackSp.toNat ≤ inputStart.toNat)
    (hy : S.readU64 (accs + 8 * j) = y)
    (hacc : ∀ k : UInt64, k < 4 → InInput (S.readU64 (accs + 8 * k)) ∧
      (S.readU64 (S.readU64 (accs + 8 * k) + 80)).toNat ≤ 10485760 ∧
      (k ≠ j → ∀ a : UInt64, y.toNat + 80 ≤ a.toNat → a.toNat < y.toNat + 88 → Away S a (S.readU64 (accs + 8 * k)))) :
    (after (Kit.cpiExecTC tp accs amt dec sig S)).readU64 (y + 80) = S.readU64 (y + 80) := by
  have hin := inputStart.toNat_lt
  have hinN : inputStart.toNat = 17179869184 := rfl
  have hY : InInput y := by have := (hacc j hj).1; rwa [hy] at this
  obtain ⟨i0, l0, w0⟩ := hacc 0 (by decide)
  obtain ⟨i1, l1, w1⟩ := hacc 1 (by decide)
  obtain ⟨i2, l2, w2⟩ := hacc 2 (by decide)
  obtain ⟨i3, l3, w3⟩ := hacc 3 (by decide)
  simp only [UInt64.reduceMul, UInt64.add_zero] at i0 l0 w0 i1 l1 w1 i2 l2 w2 i3 l3 w3
  rw [cpiExecTC_eq]
  have hbN : (S.stackSp - 344).toNat + 344 = S.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := lt4_cases hj
  have hy' : (j = 0 → S.readU64 accs = y) ∧ (j = 1 → S.readU64 (accs + 8) = y) ∧
      (j = 2 → S.readU64 (accs + 16) = y) ∧ (j = 3 → S.readU64 (accs + 24) = y) := by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;> simpa using hy
  clear hy
  generalize S.stackSp - 344 = b at *
  generalize S.readU64 accs = src at *
  generalize S.readU64 (accs + 8) = mint at *
  generalize S.readU64 (accs + 16) = dst at *
  generalize S.readU64 (accs + 24) = auth at *
  obtain ⟨rc, t, hI⟩ := sysInvoke_ok b (b + 104) 4 sig (if (sig == 0) = true then 0 else 1)
    (tcBuf { S with stackSp := b } b tp src mint dst auth amt dec)
  have hafter : after (andThen (SvmStep.ok rc t) fun rc => SolanaM.require (rc == 0) rc) = t := by
    simp only [andThen_ok, SolanaM.require]; split <;> rfl
  rw [hI, hafter]
  have f80 : ∀ c : UInt64, InInput c → b.toNat + 344 ≤ (c + 80).toNat ∧ (c + 80).toNat + 8 < 2 ^ 64 :=
    fun c hc => by have := hc.1; have := hc.2; rw [UInt64.toNat_add]; simp; omega
  obtain ⟨⟨i0l, i0d, i0p, i0o⟩, ⟨i1l, i1d, i1p, i1o⟩, ⟨i2l, i2d, i2p, i2o⟩, ⟨i3l, i3d, i3p, i3o⟩⟩ :=
    tcBuf_infos { S with stackSp := b } tp src mint dst auth amt dec (by omega)
      (f80 _ i0).1 (f80 _ i0).2 (f80 _ i1).1 (f80 _ i1).2 (f80 _ i2).1 (f80 _ i2).2 (f80 _ i3).1 (f80 _ i3).2
  have rd : ∀ c : UInt64, ({ S with stackSp := b } : SvmState).readU64 c = S.readU64 c := fun _ => rfl
  rw [rd] at i0d i1d i2d i3d
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at i0l i0d i0p i0o i1l i1d i1p i1o i2l i2d i2p i2o i3l i3d i3p i3o
  have ip : ∀ c : UInt64, c.toNat ≤ 400 → (b + c).toNat = b.toNat + c.toNat := fun c hc => by
    rw [UInt64.toNat_add]; omega
  have hM : (tcBuf { S with stackSp := b } b tp src mint dst auth amt dec).readU64 (y + 80) = S.readU64 (y + 80) := by
    rw [Kit.readU64_congr (s := S) fun k hk => by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
      exact tcBuf_frame _ _ _ _ _ _ _ _ (by omega) _ (by
        right; have := hY.1; have := hY.2; rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega)]
  rw [← hM]
  have hk4 := tcBuf_ikeys { S with stackSp := b } tp src mint dst auth amt dec (b := b) (by omega)
  obtain ⟨k0, k1, k2, k3⟩ := hk4
  refine invoke_len_kept hI (by rw [tcBuf_cpiHandler]; exact hK)
    (tcBuf_call _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) htp ht) ?_ ?_
  · have u4 : UInt64.toNat 4 = 4 := rfl
    intro i hi
    simp only [decodeCpiInvocation, u4, decodeCpiInfos, List.mem_cons, List.not_mem_nil, or_false, memReadU64_eq,
      UInt64.add_assoc, UInt64.reduceAdd] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact serial_of i0 k0 i0l i0o i0p (by show (b + 104).toNat + 24 ≤ _; rw [ip 104 (by decide)]; have : (104 : UInt64).toNat = 104 := rfl; omega)
    · exact serial_of i1 k1 i1l i1o i1p (by show (b + 160).toNat + 24 ≤ _; rw [ip 160 (by decide)]; have : (160 : UInt64).toNat = 160 := rfl; omega)
    · exact serial_of i2 k2 i2l i2o i2p (by show (b + 216).toNat + 24 ≤ _; rw [ip 216 (by decide)]; have : (216 : UInt64).toNat = 216 := rfl; omega)
    · exact serial_of i3 k3 i3l i3o i3p (by show (b + 272).toNat + 24 ≤ _; rw [ip 272 (by decide)]; have : (272 : UInt64).toNat = 272 := rfl; omega)
  have u4 : UInt64.toNat 4 = 4 := rfl
  simp only [decodeCpiInvocation, u4, decodeCpiInfos, List.mem_cons, List.not_mem_nil, or_false, memReadU64_eq,
    UInt64.add_assoc, UInt64.reduceAdd]
  have win : ∀ k : UInt64, k < 8 → y.toNat + 80 ≤ (y + 80 + k).toNat ∧ (y + 80 + k).toNat < y.toNat + 88 := by
    intro k hk
    have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
    have := hY.1; have := hY.2
    rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
  -- one info: the account `y` itself (writable or not), or another, apart from `y`'s length word
  have one : ∀ (acc : UInt64) (c : UInt64) (i : CpiAccountInfo) (P : UInt64 → UInt8), InInput acc →
      i.lamportsPtr = acc + 72 → i.ownerPtr = acc + 40 → i.dataPtr = acc + 88 →
      i.dataLen.toNat ≤ 10485760 → i.infoPtr = b + c → c.toNat ≤ 400 →
      (acc = y ∨ ∀ a : UInt64, y.toNat + 80 ≤ a.toNat → a.toNat < y.toNat + 88 → Away S a acc) →
      i.dataLen = S.readU64 (acc + 80) →
      (i.isWritable = true ∧ i.lamportsPtr = y + 72 ∧
        i.dataLen = (tcBuf { S with stackSp := b } b tp src mint dst auth amt dec).readU64 (y + 80)) ∨
        ∀ k : UInt64, k < 8 → cpiAccountWritable P i (y + (80 + k)) = false := by
    intro acc c i P hacc hl ho hdp hdl hip hc hor hdl'
    simp only [← UInt64.add_assoc]
    rcases hor with rfl | haw
    · by_cases hw : i.isWritable = true
      · exact Or.inl ⟨hw, hl, hdl'.trans hM.symm⟩
      · right; intro k _; unfold cpiAccountWritable; simp [hw]
    · right; intro k hk
      have := haw _ (win k hk).1 (win k hk).2
      unfold Away at this; rw [← hdl'] at this
      exact accountWritable_away hacc hl ho hdp hdl this (by rw [hip, ip c hc]; have := hY.1; have := (win k hk).1; omega)
  intro i hi
  rcases hi with hi | hi | hi | hi
  · refine one src 104 i _ i0 ?_ ?_ ?_ ?_ (by rw [hi]) (by decide)
      (if e : (0 : UInt64) = j then Or.inl (hy'.1 e.symm) else Or.inr (w0 e)) ?_
    · rw [hi]; exact i0l
    · rw [hi]; exact i0o
    · rw [hi]; exact i0p
    · rw [hi]; show (UInt64.toNat _) ≤ _; rw [i0d]; exact l0
    · rw [hi]; exact i0d
  · refine one mint 160 i _ i1 ?_ ?_ ?_ ?_ (by rw [hi]) (by decide)
      (if e : (1 : UInt64) = j then Or.inl (hy'.2.1 e.symm) else Or.inr (w1 e)) ?_
    · rw [hi]; exact i1l
    · rw [hi]; exact i1o
    · rw [hi]; exact i1p
    · rw [hi]; show (UInt64.toNat _) ≤ _; rw [i1d]; exact l1
    · rw [hi]; exact i1d
  · refine one dst 216 i _ i2 ?_ ?_ ?_ ?_ (by rw [hi]) (by decide)
      (if e : (2 : UInt64) = j then Or.inl (hy'.2.2.1 e.symm) else Or.inr (w2 e)) ?_
    · rw [hi]; exact i2l
    · rw [hi]; exact i2o
    · rw [hi]; exact i2p
    · rw [hi]; show (UInt64.toNat _) ≤ _; rw [i2d]; exact l2
    · rw [hi]; exact i2d
  · refine one auth 272 i _ i3 ?_ ?_ ?_ ?_ (by rw [hi]) (by decide)
      (if e : (3 : UInt64) = j then Or.inl (hy'.2.2.2 e.symm) else Or.inr (w3 e)) ?_
    · rw [hi]; exact i3l
    · rw [hi]; exact i3o
    · rw [hi]; exact i3p
    · rw [hi]; show (UInt64.toNat _) ≤ _; rw [i3d]; exact l3
    · rw [hi]; exact i3d


end Spec.Amm
