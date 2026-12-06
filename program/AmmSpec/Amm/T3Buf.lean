import AmmSpec.Amm.SwapLemmas
import Kit.TokenMint

/-!
# The frame of a three-account token call: `Burn` and `MintTo`

lean-svm's `tokenBurn` and `cpiExecMintTo` lay out the same 272-byte frame below the stack pointer: the data
(`[op, amount]`), three metas (two writable, the third a signer), three account infos, the instruction's header.
`t3Buf` is that frame; the lemmas are `TcBuf`'s, for it: two such frames over memories agreeing from `inputStart` up
give the called program the same invocation (`invoke_t3Buf`).
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

/-- The 272-byte frame of lean-svm's `tokenBurn` / `cpiExecMintTo` at `b`, in their order: the data, the three
metas, the three account infos, the instruction's header. -/
def t3Buf (m : SvmState) (b tp x y z : UInt64) (op : UInt8) (amt : UInt64) : SvmState :=
  let m := (m.writeU8 (b + 256) op).writeU64 (b + 257) amt
  let m := ((m.writeU64 (b + 40) (x + 8)).writeU8 (b + 48) 1).writeU8 (b + 49) 0
  let m := ((m.writeU64 (b + 56) (y + 8)).writeU8 (b + 64) 1).writeU8 (b + 65) 0
  let m := ((m.writeU64 (b + 72) (z + 8)).writeU8 (b + 80) 0).writeU8 (b + 81) 1
  let m := writeInfo (writeInfo (writeInfo m (b + 88) x) (b + 144) y) (b + 200) z
  ((((m.writeU64 b (tp + 8)).writeU64 (b + 8) (b + 40)).writeU64 (b + 16) 3).writeU64 (b + 24) (b + 256)).writeU64
    (b + 32) 9

/-- The source's `tokenBurn`: the frame `t3Buf` below its stack pointer, then the invocation. -/
theorem tokenBurn_eq (tp acct mint auth amt : UInt64) (s : SvmState) :
    CPI.tokenBurn tp acct mint auth amt s =
      andThen (sysInvokeSignedC (s.stackSp - 272) (s.stackSp - 272 + 88) 3 0 0
        (t3Buf { s with stackSp := s.stackSp - 272 } (s.stackSp - 272) tp acct mint auth 8 amt))
        (fun rc => SolanaM.require (rc == 0) rc) := by
  unfold CPI.tokenBurn CPI.writeMeta CPI.writeInstruction storeU64 storeU8 stackAlloc
  simp (config := { implicitDefEqProofs := false }) only [↓bind_apply, rawStoreU64, rawStoreU8,
    rawStackAlloc, andThen_ok, writeAccountInfo_src, UInt64.add_assoc, UInt64.reduceAdd, UInt64.add_zero,
    UInt64.reduceAnd, AccountView.keyPtr, ABI.accKeyOffset]
  rfl

/-- The source's `cpiExecMintTo` (Kit's copy): the frame `t3Buf` below its stack pointer, then the invocation. -/
theorem cpiExecMT_eq (tp accs amt sig : UInt64) (s : SvmState) :
    Kit.cpiExecMT tp accs amt sig s =
      andThen (sysInvokeSignedC (s.stackSp - 272) (s.stackSp - 272 + 88) 3 sig 1
        (t3Buf { s with stackSp := s.stackSp - 272 } (s.stackSp - 272) tp (s.readU64 accs) (s.readU64 (accs + 8))
          (s.readU64 (accs + 16)) 7 amt))
        (fun rc => SolanaM.require (rc == 0) rc) := by
  unfold Kit.cpiExecMT CPI.writeMeta CPI.writeInstruction storeU64 storeU8 loadU64 stackAlloc
  simp (config := { implicitDefEqProofs := false }) only [↓bind_apply, rawLoadU64, rawStoreU64, rawStoreU8,
    rawStackAlloc, andThen_ok, writeAccountInfo_src, UInt64.add_assoc, UInt64.reduceAdd, UInt64.add_zero,
    UInt64.reduceAnd, AccountView.keyPtr, ABI.accKeyOffset]
  rfl

/-- The offsets of `t3Buf` a decoder reads by value: the metas, the infos, the data. -/
def t3Read (k : Nat) : Bool :=
  (40 ≤ k && k < 50) || (56 ≤ k && k < 66) || (72 ≤ k && k < 82) || (88 ≤ k && k < 139) ||
  (144 ≤ k && k < 195) || (200 ≤ k && k < 251) || (256 ≤ k && k < 265)

theorem t3Buf_sh {m1 m2 : SvmState} {b1 b2 tp x y z amt : UInt64} {op : UInt8}
    (hb1 : b1.toNat + 344 ≤ inputStart.toNat) (hb2 : b2.toNat + 344 ≤ inputStart.toNat)
    (hag : ∀ a : UInt64, inputStart.toNat ≤ a.toNat → m1.mem a = m2.mem a)
    (hx : InInput x) (hy : InInput y) (hz : InInput z) :
    Sh t3Read b1 b2 (t3Buf m1 b1 tp x y z op amt) (t3Buf m2 b2 tp x y z op amt) := by
  unfold t3Buf; dsimp only
  have z1 : b1 = b1 + 0 := (UInt64.add_zero _).symm
  have z2 : b2 = b2 + 0 := (UInt64.add_zero _).symm
  refine ((((((((((((((((((((Sh.init (b1 := b1) (b2 := b2) hag).w8 hb1 hb2 rfl rfl (c := 256) (by decide) _
    ).w64 hb1 hb2 rfl rfl (c := 257) (by decide) _
    ).w64 hb1 hb2 rfl rfl (c := 40) (by decide) _).w8 hb1 hb2 rfl rfl (c := 48) (by decide) _
    ).w8 hb1 hb2 rfl rfl (c := 49) (by decide) _
    ).w64 hb1 hb2 rfl rfl (c := 56) (by decide) _).w8 hb1 hb2 rfl rfl (c := 64) (by decide) _
    ).w8 hb1 hb2 rfl rfl (c := 65) (by decide) _
    ).w64 hb1 hb2 rfl rfl (c := 72) (by decide) _).w8 hb1 hb2 rfl rfl (c := 80) (by decide) _
    ).w8 hb1 hb2 rfl rfl (c := 81) (by decide) _
    ).wInfo hb1 hb2 rfl rfl (c := 88) (by decide) hx.1 hx.2
    ).wInfo hb1 hb2 rfl rfl (c := 144) (by decide) hy.1 hy.2
    ).wInfo hb1 hb2 rfl rfl (c := 200) (by decide) hz.1 hz.2
    ).w64x hb1 hb2 z1 z2 (by decide) _ _
    ).w64x hb1 hb2 rfl rfl (c := 8) (by decide) _ _
    ).w64x hb1 hb2 rfl rfl (c := 16) (by decide) _ _
    ).w64x hb1 hb2 rfl rfl (c := 24) (by decide) _ _
    ).w64x hb1 hb2 rfl rfl (c := 32) (by decide) _ _).congrP ?_
  intro k hk
  simp only [t3Read, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt64.reduceToNat, Bool.false_eq_true, false_or]
  omega

section frame
open Kit

/-- `t3Buf` writes nothing outside its 272 bytes. -/
theorem t3Buf_frame (m : SvmState) {b : UInt64} (tp x y z : UInt64) (op : UInt8) (amt : UInt64)
    (hb : b.toNat + 4096 < 2 ^ 64) (a : UInt64) (ha : a.toNat < b.toNat ∨ b.toNat + 272 ≤ a.toNat) :
    (t3Buf m b tp x y z op amt).mem a = m.mem a := by
  unfold t3Buf writeInfo; dsimp only
  rw [m_w64_out ha hb (c := 32) (by decide) (by decide), m_w64_out ha hb (c := 24) (by decide) (by decide),
    m_w64_out ha hb (c := 16) (by decide) (by decide), m_w64_out ha hb (c := 8) (by decide) (by decide),
    mem_writeU64_outside _ _ _ _ (by region_omega) (by region_omega)]
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  simp (disch := frame_disch) only [m_w64_out, m_w8_out]

/-- The instruction's header, read back. -/
theorem t3Buf_hdr (m : SvmState) {b : UInt64} (tp x y z : UInt64) (op : UInt8) (amt : UInt64)
    (hb : b.toNat + 4096 < 2 ^ 64) :
    (t3Buf m b tp x y z op amt).readU64 b = tp + 8 ∧
    (t3Buf m b tp x y z op amt).readU64 (b + 8) = b + 40 ∧
    (t3Buf m b tp x y z op amt).readU64 (b + 16) = 3 ∧
    (t3Buf m b tp x y z op amt).readU64 (b + 24) = b + 256 ∧
    (t3Buf m b tp x y z op amt).readU64 (b + 32) = 9 := by
  have z : ∀ s : SvmState, s.readU64 b = s.readU64 (b + 0) := fun _ => by rw [UInt64.add_zero]
  unfold t3Buf; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [z, rd_w64_off hb (c := 32) (by decide) (by decide) (by decide),
      rd_w64_off hb (c := 24) (by decide) (by decide) (by decide),
      rd_w64_off hb (c := 16) (by decide) (by decide) (by decide),
      rd_w64_off hb (c := 8) (by decide) (by decide) (by decide), UInt64.add_zero, readU64_writeU64_same]
  · rw [rd_w64_off hb (c := 32) (by decide) (by decide) (by decide),
      rd_w64_off hb (c := 24) (by decide) (by decide) (by decide),
      rd_w64_off hb (c := 16) (by decide) (by decide) (by decide), readU64_writeU64_same]
  · rw [rd_w64_off hb (c := 32) (by decide) (by decide) (by decide),
      rd_w64_off hb (c := 24) (by decide) (by decide) (by decide), readU64_writeU64_same]
  · rw [rd_w64_off hb (c := 32) (by decide) (by decide) (by decide), readU64_writeU64_same]
  · rw [readU64_writeU64_same]

theorem t3_hdr_below {b : UInt64} (hb : b.toNat + 4096 < 2 ^ 64) : ∀ (s : SvmState) (d : UInt64) (v0 v1 v2 v3 v4 : UInt64),
    40 ≤ d.toNat → d.toNat < 4000 →
    (((((s.writeU64 b v0).writeU64 (b + 8) v1).writeU64 (b + 16) v2).writeU64 (b + 24) v3).writeU64
      (b + 32) v4).readU64 (b + d) = s.readU64 (b + d) := by
  intro s d v0 v1 v2 v3 v4 h1 h2
  rw [rd_w64_off hb (c := 32) (by decide) h2 (by simp; omega),
    rd_w64_off hb (c := 24) (by decide) h2 (by simp; omega),
    rd_w64_off hb (c := 16) (by decide) h2 (by simp; omega),
    rd_w64_off hb (c := 8) (by decide) h2 (by simp; omega),
    readU64_writeU64_disjoint _ _ _ _ (by region_omega) (by region_omega) (by region_omega)]

/-- The three metas' keys, read back. -/
theorem t3Buf_keys (m : SvmState) {b : UInt64} (tp x y z : UInt64) (op : UInt8) (amt : UInt64)
    (hb : b.toNat + 4096 < 2 ^ 64) :
    (t3Buf m b tp x y z op amt).readU64 (b + 40) = x + 8 ∧
    (t3Buf m b tp x y z op amt).readU64 (b + 56) = y + 8 ∧
    (t3Buf m b tp x y z op amt).readU64 (b + 72) = z + 8 := by
  unfold t3Buf writeInfo; dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> rw [t3_hdr_below hb _ _ _ _ _ _ _ (by decide) (by decide)] <;>
    simp only [UInt64.add_assoc, UInt64.reduceAdd] <;>
    simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off]

theorem t3Buf_infos (m : SvmState) {b : UInt64} (tp x y z : UInt64) (op : UInt8) (amt : UInt64)
    (hb : b.toNat + 4096 < 2 ^ 64)
    (hx : b.toNat + 344 ≤ (x + 80).toNat) (hx' : (x + 80).toNat + 8 < 2 ^ 64)
    (hy : b.toNat + 344 ≤ (y + 80).toNat) (hy' : (y + 80).toNat + 8 < 2 ^ 64)
    (hz : b.toNat + 344 ≤ (z + 80).toNat) (hz' : (z + 80).toNat + 8 < 2 ^ 64) :
    InfoAt (t3Buf m b tp x y z op amt) m (b + 88) x ∧
    InfoAt (t3Buf m b tp x y z op amt) m (b + 144) y ∧
    InfoAt (t3Buf m b tp x y z op amt) m (b + 200) z := by
  unfold InfoAt t3Buf writeInfo; dsimp only
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    rw [t3_hdr_below hb _ _ _ _ _ _ _ (by decide) (by decide)] <;>
    simp (disch := frame_disch) only [Kit.readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w64_above, rd_w8_above]

/-- The three account infos' key pointers, read back. -/
theorem t3Buf_ikeys (m : SvmState) {b : UInt64} (tp x y z : UInt64) (op : UInt8) (amt : UInt64)
    (hb : b.toNat + 4096 < 2 ^ 64) :
    (t3Buf m b tp x y z op amt).readU64 (b + 88) = x + 8 ∧
    (t3Buf m b tp x y z op amt).readU64 (b + 144) = y + 8 ∧
    (t3Buf m b tp x y z op amt).readU64 (b + 200) = z + 8 := by
  unfold t3Buf writeInfo; dsimp only
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  refine ⟨?_, ?_, ?_⟩ <;> rw [t3_hdr_below hb _ _ _ _ _ _ _ (by decide) (by decide)] <;>
    simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off]

end frame

/-- Two frames written by `t3Buf` over memories agreeing from `inputStart` up, with the same accounts and signer
seeds of the same bytes: the called program sees the same invocation. -/
theorem view_t3Buf {m1 m2 : SvmState} {b1 b2 tp x y z amt sp1 sl1 sp2 sl2 : UInt64} {op : UInt8}
    (hb1 : b1.toNat + 344 ≤ inputStart.toNat) (hb2 : b2.toNat + 344 ≤ inputStart.toNat)
    (hag : ∀ a : UInt64, inputStart.toNat ≤ a.toNat → m1.mem a = m2.mem a)
    (ht : InInput tp) (hx : InInput x) (hy : InInput y) (hz : InInput z)
    (hseed : seedView (t3Buf m1 b1 tp x y z op amt).mem sp1 sl1 =
      seedView (t3Buf m2 b2 tp x y z op amt).mem sp2 sl2) :
    cpiView (t3Buf m1 b1 tp x y z op amt).mem
        (decodeCpiInvocation (t3Buf m1 b1 tp x y z op amt).mem b1 (b1 + 88) 3 sp1 sl1) =
      cpiView (t3Buf m2 b2 tp x y z op amt).mem
        (decodeCpiInvocation (t3Buf m2 b2 tp x y z op amt).mem b2 (b2 + 88) 3 sp2 sl2) := by
  have hin := inputStart.toNat_lt
  have hS := t3Buf_sh (tp := tp) (amt := amt) (op := op) hb1 hb2 hag hx hy hz
  have hr1 : b1.toNat + 4096 < 2 ^ 64 := by simp [inputStart] at hb1 ⊢; omega
  have hr2 : b2.toNat + 4096 < 2 ^ 64 := by simp [inputStart] at hb2 ⊢; omega
  obtain ⟨h10, h11, h12, h13, h14⟩ := t3Buf_hdr m1 tp x y z op amt hr1
  obtain ⟨h20, h21, h22, h23, h24⟩ := t3Buf_hdr m2 tp x y z op amt hr2
  obtain ⟨k10, k11, k12⟩ := t3Buf_keys m1 tp x y z op amt hr1
  obtain ⟨k20, k21, k22⟩ := t3Buf_keys m2 tp x y z op amt hr2
  generalize t3Buf m1 b1 tp x y z op amt = M1 at *
  generalize t3Buf m2 b2 tp x y z op amt = M2 at *
  have kb : ∀ w : UInt64, InInput w → bytesAt M1.mem (w + 8) 32 = bytesAt M2.mem (w + 8) 32 := fun w hw =>
    hS.bytes (by rw [UInt64.toNat_add]; have := hw.1; have := hw.2; simp; omega)
      (by rw [UInt64.toNat_add]; have := hw.1; have := hw.2; simp; omega)
  have r3 : List.range 3 = [0, 1, 2] := rfl
  have r9 : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := rfl
  have u9 : UInt64.toNat 9 = 9 := rfl
  have u3 : UInt64.toNat 3 = 3 := rfl
  have n0 : Nat.toUInt64 0 = 0 := rfl
  have n1 : Nat.toUInt64 1 = 1 := rfl
  have n2 : Nat.toUInt64 2 = 2 := rfl
  have n3 : Nat.toUInt64 3 = 3 := rfl
  have n4 : Nat.toUInt64 4 = 4 := rfl
  have n5 : Nat.toUInt64 5 = 5 := rfl
  have n6 : Nat.toUInt64 6 = 6 := rfl
  have n7 : Nat.toUInt64 7 = 7 := rfl
  have n8 : Nat.toUInt64 8 = 8 := rfl
  unfold cpiView decodeCpiInvocation metaView
  simp only [memReadU64_eq, h10, h11, h12, h13, h14, h20, h21, h22, h23, h24, hseed, kb tp ht, u3, u9, r3,
    List.map_cons, List.map_nil, n0, n1, n2, n3, n4, n5, n6, n7, n8, UInt64.reduceMul, UInt64.reduceAdd,
    UInt64.add_zero, UInt64.add_assoc]
  simp only [k10, k11, k12, k20, k21, k22, kb x hx, kb y hy, kb z hz]
  unfold bytesAt
  simp only [r9, List.map_cons, List.map_nil, decodeCpiInfos, infoView, UInt64.add_assoc, UInt64.reduceAdd,
    n0, n1, n2, n3, n4, n5, n6, n7, n8, UInt64.add_zero, memReadU64_eq]
  simp (disch := decide) only [hS.mem', hS.read64]

set_option maxRecDepth 20000 in
theorem t3Buf_eta (m : SvmState) (b tp x y z : UInt64) (op : UInt8) (amt : UInt64) :
    { m with mem := (t3Buf m b tp x y z op amt).mem } = t3Buf m b tp x y z op amt := rfl

set_option maxRecDepth 20000 in
theorem t3Buf_cpiHandler (m : SvmState) (b tp x y z : UInt64) (op : UInt8) (amt : UInt64) :
    (t3Buf m b tp x y z op amt).cpiHandler = m.cpiHandler := rfl

set_option maxRecDepth 20000 in
theorem t3Buf_stackSp (m : SvmState) (b tp x y z : UInt64) (op : UInt8) (amt : UInt64) :
    (t3Buf m b tp x y z op amt).stackSp = m.stackSp := rfl

/-- The invocations of two `t3Buf` frames over memories agreeing from `inputStart` up: the same code, and memories
still agreeing from `inputStart` up. -/
theorem invoke_t3Buf {m1 m2 : SvmState} {b1 b2 tp x y z amt sp1 sl1 sp2 sl2 : UInt64} {op : UInt8}
    (hH : CpiSeesContents m1.cpiHandler) (hh : m1.cpiHandler = m2.cpiHandler)
    (hb1 : b1.toNat + 344 ≤ inputStart.toNat) (hb2 : b2.toNat + 344 ≤ inputStart.toNat)
    (hb1' : 1 ≤ b1.toNat) (hb2' : 1 ≤ b2.toNat)
    (hag : ∀ a : UInt64, inputStart.toNat ≤ a.toNat → m1.mem a = m2.mem a)
    (ht : InInput tp) (hx : InInput x) (hy : InInput y) (hz : InInput z)
    (hseed : seedView (t3Buf m1 b1 tp x y z op amt).mem sp1 sl1 =
      seedView (t3Buf m2 b2 tp x y z op amt).mem sp2 sl2) :
    ∃ rc t1 t2, sysInvokeSignedC b1 (b1 + 88) 3 sp1 sl1 (t3Buf m1 b1 tp x y z op amt) = .ok rc t1 ∧
      sysInvokeSignedC b2 (b2 + 88) 3 sp2 sl2 (t3Buf m2 b2 tp x y z op amt) = .ok rc t2 ∧
      AgreeFrom inputStart t1 t2 ∧ { m1 with mem := t1.mem } = t1 ∧ { m2 with mem := t2.mem } = t2 := by
  have hin := inputStart.toNat_lt
  have pre : ∀ b : UInt64, 1 ≤ b.toNat → b.toNat + 344 ≤ inputStart.toNat →
      (b == 0 || ((3 : UInt64) != 0 && b + 88 == 0) || (3 : UInt64) > 255) = false := by
    intro b h1 h2
    have n0 : b ≠ 0 := fun e => by subst e; simp at h1
    have n1 : b + 88 ≠ 0 := fun e => by
      have := congrArg UInt64.toNat e; rw [UInt64.toNat_add] at this; simp at this; omega
    simp [n0, n1]
  have stk : ∀ (M : SvmState) (b : UInt64) (sp sl : UInt64), b.toNat + 344 ≤ inputStart.toNat →
      ∀ i ∈ (decodeCpiInvocation M.mem b (b + 88) 3 sp sl).infos, i.infoPtr.toNat + 24 ≤ inputStart.toNat := by
    intro M b sp sl hb i hi
    have u3 : UInt64.toNat 3 = 3 := rfl
    simp only [decodeCpiInvocation, u3, decodeCpiInfos, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.toNat_add] <;>
      simp <;> omega
  have ser : ∀ i ∈ (decodeCpiInvocation (t3Buf m1 b1 tp x y z op amt).mem b1 (b1 + 88) 3 sp1 sl1).infos,
      SerialInfo i := by
    have hr : b1.toNat + 4096 < 2 ^ 64 := by simp [inputStart] at hb1 ⊢; omega
    have f80 : ∀ c : UInt64, InInput c → b1.toNat + 344 ≤ (c + 80).toNat ∧ (c + 80).toNat + 8 < 2 ^ 64 :=
      fun c hc => by have := hc.1; have := hc.2; rw [UInt64.toNat_add]; simp; omega
    obtain ⟨⟨i0l, -, i0p, i0o⟩, ⟨i1l, -, i1p, i1o⟩, ⟨i2l, -, i2p, i2o⟩⟩ :=
      t3Buf_infos m1 tp x y z op amt hr (f80 _ hx).1 (f80 _ hx).2 (f80 _ hy).1 (f80 _ hy).2 (f80 _ hz).1 (f80 _ hz).2
    obtain ⟨k0, k1, k2⟩ := t3Buf_ikeys m1 tp x y z op amt hr
    simp only [UInt64.add_assoc, UInt64.reduceAdd] at i0l i0p i0o i1l i1p i1o i2l i2p i2o
    intro i hi
    have hst := stk _ _ _ _ hb1 i hi
    have u3 : UInt64.toNat 3 = 3 := rfl
    simp only [decodeCpiInvocation, u3, decodeCpiInfos, List.mem_cons, List.not_mem_nil, or_false, memReadU64_eq,
      UInt64.add_assoc, UInt64.reduceAdd] at hi
    rcases hi with rfl | rfl | rfl
    · exact serial_of hx k0 i0l i0o i0p hst
    · exact serial_of hy k1 i1l i1o i1p hst
    · exact serial_of hz k2 i2l i2o i2p hst
  obtain ⟨rc, t1, t2, e1, e2, hagt, ht1, ht2⟩ := invoke_agree (s1 := t3Buf m1 b1 tp x y z op amt)
    (s2 := t3Buf m2 b2 tp x y z op amt) (by rw [t3Buf_cpiHandler]; exact hH)
    (by rw [t3Buf_cpiHandler, t3Buf_cpiHandler]; exact hh)
    (t3Buf_sh (tp := tp) (amt := amt) (op := op) hb1 hb2 hag hx hy hz).2
    (by rw [pre b1 hb1' hb1, pre b2 hb2' hb2])
    (view_t3Buf hb1 hb2 hag ht hx hy hz hseed) ser (stk _ _ _ _ hb1) (stk _ _ _ _ hb2)
  refine ⟨rc, t1, t2, e1, e2, hagt, ?_, ?_⟩
  · rw [← ht1, ← t3Buf_eta m1]
  · rw [← ht2, ← t3Buf_eta m2]

/-- An invocation of a `t3Buf` frame whose three accounts lie in the input region with at most 10 MiB of data
writes back nothing below `inputStart` outside the frame's... (nothing below its infos): the build's stack and
the source's are kept. -/
theorem t3Buf_preserves {m : SvmState} {b tp x y z amt sp sl rc : UInt64} {op : UInt8} {t : SvmState}
    (hb : b.toNat + 344 ≤ inputStart.toNat) (hx : InInput x) (hy : InInput y) (hz : InInput z)
    (hlx : (m.readU64 (x + 80)).toNat ≤ 10485760) (hly : (m.readU64 (y + 80)).toNat ≤ 10485760)
    (hlz : (m.readU64 (z + 80)).toNat ≤ 10485760)
    (hI : sysInvokeSignedC b (b + 88) 3 sp sl (t3Buf m b tp x y z op amt) = .ok rc t) :
    ∀ a : UInt64, a.toNat < b.toNat + 104 → t.mem a = (t3Buf m b tp x y z op amt).mem a := by
  intro a ha
  have hin := inputStart.toNat_lt
  have hinN : inputStart.toNat = 17179869184 := rfl
  have pres := (sysInvokeSignedC_preserves_non_writable _ _ _ _ _ _ _ _ hI).2 a
  refine pres ?_
  have f80 : ∀ c : UInt64, InInput c → b.toNat + 344 ≤ (c + 80).toNat ∧ (c + 80).toNat + 8 < 2 ^ 64 :=
    fun c hc => by have := hc.1; have := hc.2; rw [UInt64.toNat_add]; simp; omega
  obtain ⟨⟨i0l, i0d, i0p, i0o⟩, ⟨i1l, i1d, i1p, i1o⟩, ⟨i2l, i2d, i2p, i2o⟩⟩ :=
    t3Buf_infos m tp x y z op amt (by omega) (f80 _ hx).1 (f80 _ hx).2 (f80 _ hy).1 (f80 _ hy).2
      (f80 _ hz).1 (f80 _ hz).2
  have u3 : UInt64.toNat 3 = 3 := rfl
  have ip : ∀ c : UInt64, c.toNat ≤ 400 → (b + c).toNat = b.toNat + c.toNat := fun c hc => by
    rw [UInt64.toNat_add]; omega
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at i0l i0d i0p i0o i1l i1d i1p i1o i2l i2d i2p i2o
  simp only [decodeCpiInvocation, u3, decodeCpiInfos, cpiAddrWritable, List.any_cons, List.any_nil,
    Bool.or_false, Bool.or_eq_false_iff, memReadU64_eq, UInt64.add_assoc, UInt64.reduceAdd]
  refine ⟨accountWritable_below hx i0l i0o i0p (by rw [i0d]; exact hlx) (by omega)
      (by simp only; rw [ip 88 (by decide)]; simp; omega) (by simp only; rw [ip 88 (by decide)]; simp; omega),
    accountWritable_below hy i1l i1o i1p (by rw [i1d]; exact hly) (by omega)
      (by simp only; rw [ip 144 (by decide)]; simp; omega) (by simp only; rw [ip 144 (by decide)]; simp; omega),
    accountWritable_below hz i2l i2o i2p (by rw [i2d]; exact hlz) (by omega)
      (by simp only; rw [ip 200 (by decide)]; simp; omega) (by simp only; rw [ip 200 (by decide)]; simp; omega)⟩

/-- An invocation of a `t3Buf` frame changes nothing in the input region outside what the called program may write
back into its three accounts. -/
theorem t3Buf_keep {m : SvmState} {b tp x y z amt sp sl rc : UInt64} {op : UInt8} {t : SvmState} {a : UInt64}
    (hb : b.toNat + 344 ≤ inputStart.toNat) (hb' : 1024 ≤ b.toNat) (ha : inputStart.toNat ≤ a.toNat)
    (hx : InInput x) (hy : InInput y) (hz : InInput z)
    (hlx : (m.readU64 (x + 80)).toNat ≤ 10485760) (hly : (m.readU64 (y + 80)).toNat ≤ 10485760)
    (hlz : (m.readU64 (z + 80)).toNat ≤ 10485760)
    (wx : Away m a x) (wy : Away m a y) (wz : Away m a z)
    (hI : sysInvokeSignedC b (b + 88) 3 sp sl (t3Buf m b tp x y z op amt) = .ok rc t) :
    t.mem a = m.mem a := by
  have hin := inputStart.toNat_lt
  have hinN : inputStart.toNat = 17179869184 := rfl
  have pres := (sysInvokeSignedC_preserves_non_writable _ _ _ _ _ _ _ _ hI).2 a
  refine (pres ?_).trans (t3Buf_frame _ _ _ _ _ _ _ (by omega) a (by omega))
  have f80 : ∀ c : UInt64, InInput c → b.toNat + 344 ≤ (c + 80).toNat ∧ (c + 80).toNat + 8 < 2 ^ 64 :=
    fun c hc => by have := hc.1; have := hc.2; rw [UInt64.toNat_add]; simp; omega
  obtain ⟨⟨i0l, i0d, i0p, i0o⟩, ⟨i1l, i1d, i1p, i1o⟩, ⟨i2l, i2d, i2p, i2o⟩⟩ :=
    t3Buf_infos m tp x y z op amt (by omega) (f80 _ hx).1 (f80 _ hx).2 (f80 _ hy).1 (f80 _ hy).2
      (f80 _ hz).1 (f80 _ hz).2
  have u3 : UInt64.toNat 3 = 3 := rfl
  have ip : ∀ c : UInt64, c.toNat ≤ 400 → (b + c).toNat = b.toNat + c.toNat := fun c hc => by
    rw [UInt64.toNat_add]; omega
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at i0l i0d i0p i0o i1l i1d i1p i1o i2l i2d i2p i2o
  simp only [decodeCpiInvocation, u3, decodeCpiInfos, cpiAddrWritable, List.any_cons, List.any_nil,
    Bool.or_false, Bool.or_eq_false_iff, memReadU64_eq, UInt64.add_assoc, UInt64.reduceAdd]
  unfold Away at wx wy wz
  refine ⟨accountWritable_away hx i0l i0o i0p (by rw [i0d]; exact hlx) (by rw [i0d]; exact wx)
      (by simp only; rw [ip 88 (by decide)]; simp; omega),
    accountWritable_away hy i1l i1o i1p (by rw [i1d]; exact hly) (by rw [i1d]; exact wy)
      (by simp only; rw [ip 144 (by decide)]; simp; omega),
    accountWritable_away hz i2l i2o i2p (by rw [i2d]; exact hlz) (by rw [i2d]; exact wz)
      (by simp only; rw [ip 200 (by decide)]; simp; omega)⟩

end Spec.Amm
