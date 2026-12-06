import AmmSpec.Amm.OpenHelpers
import AmmSpec.Amm.MintProof
import Kit.System

/-!
# The frame of the System program's signed `Allocate`

lean-svm's `systemAllocateSigned` (Kit's copy `Kit.sysAllocCopy`) lays out 200 bytes below the stack pointer: the
instruction's header, one meta, one account info, the data (`[8 u32, space u64]`) and the signer seeds. `a1Buf` is
that frame; two such frames over memories agreeing from `inputStart` up give the called program the same invocation.
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

/-- The 200-byte frame of lean-svm's `systemAllocateSigned` at `b`, in its order. -/
def a1Buf (m : SvmState) (b sys pda space : UInt64) (tag : UInt32) (key : UInt64) (bump : UInt8) : SvmState :=
  let m := (m.writeU32 (b + 112) 8).writeU64 (b + 116) space
  let m := ((m.writeU64 (b + 40) (pda + 8)).writeU8 (b + 48) 1).writeU8 (b + 49) 1
  let m := writeInfo m (b + 56) pda
  let m := ((((m.writeU64 b (sys + 8)).writeU64 (b + 8) (b + 40)).writeU64 (b + 16) 1).writeU64 (b + 24) (b + 112)).writeU64
    (b + 32) 12
  let m := (m.writeU32 (b + 128) tag).writeU8 (b + 132) bump
  let m := (((((m.writeU64 (b + 136) (b + 128)).writeU64 (b + 144) 4).writeU64 (b + 152) key).writeU64 (b + 160) 32).writeU64
    (b + 168) (b + 132)).writeU64 (b + 176) 1
  (m.writeU64 (b + 184) (b + 136)).writeU64 (b + 192) 3

theorem sysAlloc_eq (sys pda space : UInt64) (tag : UInt32) (key : UInt64) (bump : UInt8) (s : SvmState) :
    Kit.sysAllocCopy sys pda space tag key bump s =
      andThen (sysInvokeSignedC (s.stackSp - 200) (s.stackSp - 200 + 56) 1 (s.stackSp - 200 + 184) 1
        (a1Buf { s with stackSp := s.stackSp - 200 } (s.stackSp - 200) sys pda space tag key bump))
        (fun rc => SolanaM.require (rc == 0) rc) := by
  unfold Kit.sysAllocCopy CPI.writeMeta CPI.writeInstruction storeU64 storeU32 storeU8 stackAlloc
  simp (config := { implicitDefEqProofs := false }) only [↓bind_apply, rawStoreU64, rawStoreU32, rawStoreU8,
    rawStackAlloc, andThen_ok, writeAccountInfo_src, UInt64.add_assoc, UInt64.reduceAdd, UInt64.add_zero,
    UInt64.reduceAnd, AccountView.keyPtr, ABI.accKeyOffset]
  rfl

namespace Sh
variable {P : Nat → Bool} {b1 b2 : UInt64} {s1 s2 : SvmState}

theorem w32 (h : Sh P b1 b2 s1 s2) (hb1 : b1.toNat + 344 ≤ inputStart.toNat) (hb2 : b2.toNat + 344 ≤ inputStart.toNat)
    {a1 a2 c : UInt64} (e1 : a1 = b1 + c) (e2 : a2 = b2 + c) (hc : c.toNat + 4 ≤ 344) (v : UInt32) :
    Sh (fun k => P k || (c.toNat ≤ k && k < c.toNat + 4)) b1 b2 (s1.writeU32 a1 v) (s2.writeU32 a2 v) := by
  have t : ∀ i : UInt64, i.toNat < 4 → (c + i).toNat = c.toNat + i.toNat := fun i hi => by
    rw [UInt64.toNat_add]; omega
  unfold SvmState.writeU32 SvmState.writeU16
  refine (((((h.w8 hb1 hb2 e1 e2 (by omega) _).w8 hb1 hb2 (c := c + 1) (by rw [e1]; simp only [UInt64.add_assoc, UInt64.reduceAdd]) (by rw [e2]; simp only [UInt64.add_assoc, UInt64.reduceAdd])
    (by rw [t 1 (by decide)]; simp; omega) _).w8 hb1 hb2 (c := c + 2) (by rw [e1]; simp only [UInt64.add_assoc, UInt64.reduceAdd]) (by rw [e2]; simp only [UInt64.add_assoc, UInt64.reduceAdd])
    (by rw [t 2 (by decide)]; simp; omega) _).w8 hb1 hb2 (c := c + 3) (by rw [e1]; simp only [UInt64.add_assoc, UInt64.reduceAdd]) (by rw [e2]; simp only [UInt64.add_assoc, UInt64.reduceAdd])
    (by rw [t 3 (by decide)]; simp; omega) _).congrP ?_)
  intro k hk
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk ⊢
  rw [t 1 (by decide), t 2 (by decide), t 3 (by decide)]
  simp only [UInt64.reduceToNat]
  by_cases hp : P k = true <;> simp only [hp] at hk ⊢ <;> simp at hk ⊢ <;> (try obtain ⟨hk1, hk2⟩ := hk) <;> omega

end Sh

/-- The offsets of `a1Buf` a decoder reads by value: the meta, the info, the data. -/
def a1Read (k : Nat) : Bool := (40 ≤ k && k < 50) || (56 ≤ k && k < 107) || (112 ≤ k && k < 124)

theorem a1Buf_sh {m1 m2 : SvmState} {b1 b2 sys pda space key : UInt64} {tag : UInt32} {bump : UInt8}
    (hb1 : b1.toNat + 344 ≤ inputStart.toNat) (hb2 : b2.toNat + 344 ≤ inputStart.toNat)
    (hag : ∀ a : UInt64, inputStart.toNat ≤ a.toNat → m1.mem a = m2.mem a) (hp : InInput pda) :
    Sh a1Read b1 b2 (a1Buf m1 b1 sys pda space tag key bump) (a1Buf m2 b2 sys pda space tag key bump) := by
  unfold a1Buf; dsimp only
  have z1 : b1 = b1 + 0 := (UInt64.add_zero _).symm
  have z2 : b2 = b2 + 0 := (UInt64.add_zero _).symm
  refine ((((((((((((((((((((((Sh.init (b1 := b1) (b2 := b2) hag).w32 hb1 hb2 rfl rfl (c := 112) (by decide) _
    ).w64 hb1 hb2 rfl rfl (c := 116) (by decide) _
    ).w64 hb1 hb2 rfl rfl (c := 40) (by decide) _).w8 hb1 hb2 rfl rfl (c := 48) (by decide) _
    ).w8 hb1 hb2 rfl rfl (c := 49) (by decide) _
    ).wInfo hb1 hb2 rfl rfl (c := 56) (by decide) hp.1 hp.2
    ).w64x hb1 hb2 z1 z2 (by decide) _ _
    ).w64x hb1 hb2 rfl rfl (c := 8) (by decide) _ _
    ).w64x hb1 hb2 rfl rfl (c := 16) (by decide) _ _
    ).w64x hb1 hb2 rfl rfl (c := 24) (by decide) _ _
    ).w64x hb1 hb2 rfl rfl (c := 32) (by decide) _ _
    ).w32 hb1 hb2 rfl rfl (c := 128) (by decide) _
    ).w8 hb1 hb2 rfl rfl (c := 132) (by decide) _
    ).w64x hb1 hb2 rfl rfl (c := 136) (by decide) _ _
    ).w64x hb1 hb2 rfl rfl (c := 144) (by decide) _ _
    ).w64x hb1 hb2 rfl rfl (c := 152) (by decide) _ _
    ).w64x hb1 hb2 rfl rfl (c := 160) (by decide) _ _
    ).w64x hb1 hb2 rfl rfl (c := 168) (by decide) _ _
    ).w64x hb1 hb2 rfl rfl (c := 176) (by decide) _ _
    ).w64x hb1 hb2 rfl rfl (c := 184) (by decide) _ _
    ).w64x hb1 hb2 rfl rfl (c := 192) (by decide) _ _).congrP ?_
  intro k hk
  simp only [a1Read, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt64.reduceToNat, Bool.false_eq_true, false_or]
  omega

section frame
open Kit

theorem a1Buf_frame (m : SvmState) {b : UInt64} (sys pda space : UInt64) (tag : UInt32) (key : UInt64) (bump : UInt8)
    (hb : b.toNat + 4096 < 2 ^ 64) (a : UInt64) (ha : a.toNat < b.toNat ∨ b.toNat + 200 ≤ a.toNat) :
    (a1Buf m b sys pda space tag key bump).mem a = m.mem a := by
  unfold a1Buf writeInfo; dsimp only
  have z : b = b + 0 := (UInt64.add_zero _).symm
  rw [show (m.writeU32 (b + 112) 8) = m.writeU32 (b + 112) 8 from rfl]
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  rw [m_w64_out ha hb (c := 192) (by decide) (by decide), m_w64_out ha hb (c := 184) (by decide) (by decide),
    m_w64_out ha hb (c := 176) (by decide) (by decide), m_w64_out ha hb (c := 168) (by decide) (by decide),
    m_w64_out ha hb (c := 160) (by decide) (by decide), m_w64_out ha hb (c := 152) (by decide) (by decide),
    m_w64_out ha hb (c := 144) (by decide) (by decide), m_w64_out ha hb (c := 136) (by decide) (by decide),
    m_w8_out ha hb (c := 132) (by decide) (by decide), m_w32_out ha hb (c := 128) (by decide) (by decide),
    m_w64_out ha hb (c := 32) (by decide) (by decide), m_w64_out ha hb (c := 24) (by decide) (by decide),
    m_w64_out ha hb (c := 16) (by decide) (by decide), m_w64_out ha hb (c := 8) (by decide) (by decide),
    mem_writeU64_outside _ _ _ _ (by region_omega) (by region_omega)]
  simp (disch := frame_disch) only [m_w64_out, m_w8_out, m_w32_out]

end frame

section frame2
open Kit

theorem rd_w64_base {s : SvmState} {b d v : UInt64} (hb : b.toNat + 4096 < 2 ^ 64) (hd : 8 ≤ d.toNat)
    (hd' : d.toNat < 4000) : (s.writeU64 b v).readU64 (b + d) = s.readU64 (b + d) :=
  readU64_writeU64_disjoint _ _ _ _ (by region_omega) (by region_omega) (by region_omega)

theorem m_w64_base {s : SvmState} {b d v : UInt64} (hb : b.toNat + 4096 < 2 ^ 64) (hd : 8 ≤ d.toNat)
    (hd' : d.toNat < 4000) : (s.writeU64 b v).mem (b + d) = s.mem (b + d) :=
  mem_writeU64_outside _ _ _ _ (by region_omega) (by region_omega)

/-- What `a1Buf` reads back: the header, the meta's key, the info's fields, the seeds' words and bytes. -/
theorem a1Buf_facts (m : SvmState) {b : UInt64} (sys pda space : UInt64) (tag : UInt32) (key : UInt64) (bump : UInt8)
    (hb : b.toNat + 4096 < 2 ^ 64)
    (hp : b.toNat + 344 ≤ (pda + 80).toNat) (hp' : (pda + 80).toNat + 8 < 2 ^ 64) :
    let M := a1Buf m b sys pda space tag key bump
    M.readU64 b = sys + 8 ∧ M.readU64 (b + 8) = b + 40 ∧ M.readU64 (b + 16) = 1 ∧ M.readU64 (b + 24) = b + 112 ∧
    M.readU64 (b + 32) = 12 ∧ M.readU64 (b + 40) = pda + 8 ∧ InfoAt M m (b + 56) pda ∧
    M.readU64 (b + 96 + 88) = b + 96 + 40 ∧ M.readU64 (b + 96 + 96) = 3 ∧ M.readU64 (b + 96 + 40) = b + 96 + 32 ∧
    M.readU64 (b + 96 + 48) = 4 ∧ M.readU64 (b + 96 + 56) = key ∧ M.readU64 (b + 96 + 64) = 32 ∧
    M.readU64 (b + 96 + 72) = b + 96 + 36 ∧ M.readU64 (b + 96 + 80) = 1 ∧
    M.mem (b + 96 + 32) = tag.toUInt8 ∧ M.mem (b + 96 + 33) = (tag >>> 8).toUInt8 ∧
    M.mem (b + 96 + 34) = (tag >>> 16).toUInt8 ∧ M.mem (b + 96 + 35) = (tag >>> 24).toUInt8 ∧
    M.mem (b + 96 + 36) = bump := by
  intro M
  have wb := Kit.mem_writeU32_bytes
    (((((((((((m.writeU32 (b + 112) 8).writeU64 (b + 116) space).writeU64 (b + 40) (pda + 8)).writeU8 (b + 48) 1).writeU8
      (b + 49) 1) |> fun m => writeInfo m (b + 56) pda).writeU64 b (sys + 8)).writeU64 (b + 8) (b + 40)).writeU64 (b + 16) 1).writeU64
      (b + 24) (b + 112)).writeU64 (b + 32) 12) (b + 128) tag
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at wb
  obtain ⟨w0, w1, w2, w3⟩ := wb
  have z : ∀ t : SvmState, t.readU64 b = t.readU64 (b + 0) := fun _ => by rw [UInt64.add_zero]
  simp only [M, a1Buf, UInt64.add_assoc, UInt64.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [z]; simp (disch := frame_disch) only [rd_w64_off, rd_w8_off, rd_w32_off]
    simp only [UInt64.add_zero, readU64_writeU64_same]
  · simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  · simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  · simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  · simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  · unfold writeInfo
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off, rd_w64_base]
  · unfold InfoAt writeInfo
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off, rd_w64_above,
      rd_w8_above, rd_w32_above, rd_w64_base]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off, m_w64_off, m_w8_off,
      Kit.mem_writeU8_self, w0, w1, w2, w3, rd_w64_base, m_w64_base]

/-- The account info's key pointer, read back. -/
theorem a1Buf_ikey (m : SvmState) {b : UInt64} (sys pda space : UInt64) (tag : UInt32) (key : UInt64) (bump : UInt8)
    (hb : b.toNat + 4096 < 2 ^ 64) : (a1Buf m b sys pda space tag key bump).readU64 (b + 56) = pda + 8 := by
  simp only [a1Buf, UInt64.add_assoc, UInt64.reduceAdd]
  unfold writeInfo
  simp only [UInt64.add_assoc, UInt64.reduceAdd]
  simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off, rd_w64_base]

end frame2

theorem a1Buf_seeds (m : SvmState) {b : UInt64} (sys pda space : UInt64) (tag : UInt32) (key : UInt64) (bump : UInt8)
    (hb : b.toNat + 4096 < 2 ^ 64)
    (hp : b.toNat + 344 ≤ (pda + 80).toNat) (hp' : (pda + 80).toNat + 8 < 2 ^ 64) :
    seedView (a1Buf m b sys pda space tag key bump).mem (b + 96 + 88) 1 =
      [[[tag.toUInt8, (tag >>> 8).toUInt8, (tag >>> 16).toUInt8, (tag >>> 24).toUInt8],
        bytesAt (a1Buf m b sys pda space tag key bump).mem key 32, [bump]]] := by
  obtain ⟨-, -, -, -, -, -, -, f1, f2, f3, f4, f5, f6, f7, f8, m0, m1, m2, m3, m4⟩ :=
    a1Buf_facts m sys pda space tag key bump hb hp hp'
  exact seedView_layout f1 f2 f3 f4 f5 f6 f7 f8 m0 m1 m2 m3 m4

/-- Two frames written by `a1Buf` over memories agreeing from `inputStart` up: the called program sees the same
invocation. -/
theorem view_a1Buf {m1 m2 : SvmState} {b1 b2 sys pda space key : UInt64} {tag : UInt32} {bump : UInt8}
    (hb1 : b1.toNat + 344 ≤ inputStart.toNat) (hb2 : b2.toNat + 344 ≤ inputStart.toNat)
    (hag : ∀ a : UInt64, inputStart.toNat ≤ a.toNat → m1.mem a = m2.mem a)
    (hs : InInput sys) (hp : InInput pda) (hk : inputStart.toNat ≤ key.toNat ∧ key.toNat + 32 < 2 ^ 64) :
    cpiView (a1Buf m1 b1 sys pda space tag key bump).mem
        (decodeCpiInvocation (a1Buf m1 b1 sys pda space tag key bump).mem b1 (b1 + 56) 1 (b1 + 96 + 88) 1) =
      cpiView (a1Buf m2 b2 sys pda space tag key bump).mem
        (decodeCpiInvocation (a1Buf m2 b2 sys pda space tag key bump).mem b2 (b2 + 56) 1 (b2 + 96 + 88) 1) := by
  have hin := inputStart.toNat_lt
  have hS := a1Buf_sh (sys := sys) (space := space) (tag := tag) (key := key) (bump := bump) hb1 hb2 hag hp
  have hr1 : b1.toNat + 4096 < 2 ^ 64 := by simp [inputStart] at hb1 ⊢; omega
  have hr2 : b2.toNat + 4096 < 2 ^ 64 := by simp [inputStart] at hb2 ⊢; omega
  have f80 : ∀ b : UInt64, b.toNat + 344 ≤ inputStart.toNat → b.toNat + 344 ≤ (pda + 80).toNat ∧ (pda + 80).toNat + 8 < 2 ^ 64 :=
    fun b hb => by have := hp.1; have := hp.2; rw [UInt64.toNat_add]; simp; omega
  have sd1 := a1Buf_seeds m1 sys pda space tag key bump hr1 (f80 _ hb1).1 (f80 _ hb1).2
  have sd2 := a1Buf_seeds m2 sys pda space tag key bump hr2 (f80 _ hb2).1 (f80 _ hb2).2
  obtain ⟨h10, h11, h12, h13, h14, k1, -⟩ := a1Buf_facts m1 sys pda space tag key bump hr1 (f80 _ hb1).1 (f80 _ hb1).2
  obtain ⟨h20, h21, h22, h23, h24, k2, -⟩ := a1Buf_facts m2 sys pda space tag key bump hr2 (f80 _ hb2).1 (f80 _ hb2).2
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at sd1 sd2
  generalize a1Buf m1 b1 sys pda space tag key bump = M1 at *
  generalize a1Buf m2 b2 sys pda space tag key bump = M2 at *
  have kb : ∀ w : UInt64, InInput w → bytesAt M1.mem (w + 8) 32 = bytesAt M2.mem (w + 8) 32 := fun w hw =>
    hS.bytes (by rw [UInt64.toNat_add]; have := hw.1; have := hw.2; simp; omega)
      (by rw [UInt64.toNat_add]; have := hw.1; have := hw.2; simp; omega)
  have kk : bytesAt M1.mem key 32 = bytesAt M2.mem key 32 := hS.bytes hk.1 (by omega)
  have r1 : List.range 1 = [0] := rfl
  have r12 : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := rfl
  have u12 : UInt64.toNat 12 = 12 := rfl
  have u1 : UInt64.toNat 1 = 1 := rfl
  have n0 : Nat.toUInt64 0 = 0 := rfl
  have n1 : Nat.toUInt64 1 = 1 := rfl
  have n2 : Nat.toUInt64 2 = 2 := rfl
  have n3 : Nat.toUInt64 3 = 3 := rfl
  have n4 : Nat.toUInt64 4 = 4 := rfl
  have n5 : Nat.toUInt64 5 = 5 := rfl
  have n6 : Nat.toUInt64 6 = 6 := rfl
  have n7 : Nat.toUInt64 7 = 7 := rfl
  have n8 : Nat.toUInt64 8 = 8 := rfl
  have n9 : Nat.toUInt64 9 = 9 := rfl
  have n10 : Nat.toUInt64 10 = 10 := rfl
  have n11 : Nat.toUInt64 11 = 11 := rfl
  unfold cpiView decodeCpiInvocation metaView
  simp only [memReadU64_eq, h10, h11, h12, h13, h14, h20, h21, h22, h23, h24, sd1, sd2, kk, kb sys hs, u1, u12, r1,
    List.map_cons, List.map_nil, n0, UInt64.reduceMul, UInt64.reduceAdd, UInt64.add_zero, UInt64.add_assoc]
  simp only [k1, k2, kb pda hp]
  unfold bytesAt
  simp only [r12, List.map_cons, List.map_nil, decodeCpiInfos, infoView, UInt64.add_assoc, UInt64.reduceAdd,
    n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, UInt64.add_zero, memReadU64_eq]
  simp (disch := decide) only [hS.mem', hS.read64]

set_option maxRecDepth 20000 in
theorem a1Buf_eta (m : SvmState) (b sys pda space : UInt64) (tag : UInt32) (key : UInt64) (bump : UInt8) :
    { m with mem := (a1Buf m b sys pda space tag key bump).mem } = a1Buf m b sys pda space tag key bump := rfl

set_option maxRecDepth 20000 in
theorem a1Buf_cpiHandler (m : SvmState) (b sys pda space : UInt64) (tag : UInt32) (key : UInt64) (bump : UInt8) :
    (a1Buf m b sys pda space tag key bump).cpiHandler = m.cpiHandler := rfl

set_option maxRecDepth 20000 in
theorem a1Buf_stackSp (m : SvmState) (b sys pda space : UInt64) (tag : UInt32) (key : UInt64) (bump : UInt8) :
    (a1Buf m b sys pda space tag key bump).stackSp = m.stackSp := rfl

theorem invoke_a1Buf {m1 m2 : SvmState} {b1 b2 sys pda space key : UInt64} {tag : UInt32} {bump : UInt8}
    (hH : CpiSeesContents m1.cpiHandler) (hh : m1.cpiHandler = m2.cpiHandler)
    (hb1 : b1.toNat + 344 ≤ inputStart.toNat) (hb2 : b2.toNat + 344 ≤ inputStart.toNat)
    (hb1' : 1 ≤ b1.toNat) (hb2' : 1 ≤ b2.toNat)
    (hag : ∀ a : UInt64, inputStart.toNat ≤ a.toNat → m1.mem a = m2.mem a)
    (hs : InInput sys) (hp : InInput pda) (hk : inputStart.toNat ≤ key.toNat ∧ key.toNat + 32 < 2 ^ 64) :
    ∃ rc t1 t2, sysInvokeSignedC b1 (b1 + 56) 1 (b1 + 96 + 88) 1 (a1Buf m1 b1 sys pda space tag key bump) = .ok rc t1 ∧
      sysInvokeSignedC b2 (b2 + 56) 1 (b2 + 96 + 88) 1 (a1Buf m2 b2 sys pda space tag key bump) = .ok rc t2 ∧
      AgreeFrom inputStart t1 t2 ∧ { m1 with mem := t1.mem } = t1 ∧ { m2 with mem := t2.mem } = t2 := by
  have hin := inputStart.toNat_lt
  have pre : ∀ b : UInt64, 1 ≤ b.toNat → b.toNat + 344 ≤ inputStart.toNat →
      (b == 0 || ((1 : UInt64) != 0 && b + 56 == 0) || (1 : UInt64) > 255) = false := by
    intro b h1 h2
    have n0 : b ≠ 0 := fun e => by subst e; simp at h1
    have n1 : b + 56 ≠ 0 := fun e => by
      have := congrArg UInt64.toNat e; rw [UInt64.toNat_add] at this; simp at this; omega
    simp [n0, n1]
  have stk : ∀ (M : SvmState) (b : UInt64) (sp sl : UInt64), b.toNat + 344 ≤ inputStart.toNat →
      ∀ i ∈ (decodeCpiInvocation M.mem b (b + 56) 1 sp sl).infos, i.infoPtr.toNat + 24 ≤ inputStart.toNat := by
    intro M b sp sl hb i hi
    have u1 : UInt64.toNat 1 = 1 := rfl
    simp only [decodeCpiInvocation, u1, decodeCpiInfos, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi; simp only [UInt64.toNat_add]; simp; omega
  have ser : ∀ i ∈ (decodeCpiInvocation (a1Buf m1 b1 sys pda space tag key bump).mem b1 (b1 + 56) 1 (b1 + 96 + 88) 1).infos,
      SerialInfo i := by
    have hr : b1.toNat + 4096 < 2 ^ 64 := by simp [inputStart] at hb1 ⊢; omega
    have f80 : b1.toNat + 344 ≤ (pda + 80).toNat ∧ (pda + 80).toNat + 8 < 2 ^ 64 := by
      have := hp.1; have := hp.2; rw [UInt64.toNat_add]; simp; omega
    obtain ⟨-, -, -, -, -, -, ⟨il, -, ip, io⟩, -⟩ := a1Buf_facts m1 sys pda space tag key bump hr f80.1 f80.2
    have k0 := a1Buf_ikey m1 sys pda space tag key bump hr
    simp only [UInt64.add_assoc, UInt64.reduceAdd] at il ip io
    intro i hi
    have hst := stk _ _ _ _ hb1 i hi
    have u1 : UInt64.toNat 1 = 1 := rfl
    simp only [decodeCpiInvocation, u1, decodeCpiInfos, List.mem_cons, List.not_mem_nil, or_false, memReadU64_eq,
      UInt64.add_assoc, UInt64.reduceAdd] at hi
    subst hi
    exact serial_of hp k0 il io ip hst
  obtain ⟨rc, t1, t2, e1, e2, hagt, ht1, ht2⟩ := invoke_agree (s1 := a1Buf m1 b1 sys pda space tag key bump)
    (s2 := a1Buf m2 b2 sys pda space tag key bump) (by rw [a1Buf_cpiHandler]; exact hH)
    (by rw [a1Buf_cpiHandler, a1Buf_cpiHandler]; exact hh)
    (a1Buf_sh (sys := sys) (space := space) (tag := tag) (key := key) (bump := bump) hb1 hb2 hag hp).2
    (by rw [pre b1 hb1' hb1, pre b2 hb2' hb2])
    (view_a1Buf hb1 hb2 hag hs hp hk) ser (stk _ _ _ _ hb1) (stk _ _ _ _ hb2)
  refine ⟨rc, t1, t2, e1, e2, hagt, ?_, ?_⟩
  · rw [← ht1, ← a1Buf_eta m1]
  · rw [← ht2, ← a1Buf_eta m2]

/-- An invocation of an `a1Buf` frame whose account lies in the input region with at most 10 MiB of data keeps every
byte below its info. -/
theorem a1Buf_preserves {m : SvmState} {b sys pda space key sp sl rc : UInt64} {tag : UInt32} {bump : UInt8}
    {t : SvmState} (hb : b.toNat + 344 ≤ inputStart.toNat) (hp : InInput pda)
    (hlp : (m.readU64 (pda + 80)).toNat ≤ 10485760)
    (hI : sysInvokeSignedC b (b + 56) 1 sp sl (a1Buf m b sys pda space tag key bump) = .ok rc t) :
    ∀ a : UInt64, a.toNat < b.toNat + 72 → t.mem a = (a1Buf m b sys pda space tag key bump).mem a := by
  intro a ha
  have hin := inputStart.toNat_lt
  have hinN : inputStart.toNat = 17179869184 := rfl
  refine (sysInvokeSignedC_preserves_non_writable _ _ _ _ _ _ _ _ hI).2 a ?_
  have f80 : b.toNat + 344 ≤ (pda + 80).toNat ∧ (pda + 80).toNat + 8 < 2 ^ 64 := by
    have := hp.1; have := hp.2; rw [UInt64.toNat_add]; simp; omega
  obtain ⟨-, -, -, -, -, -, ⟨il, id, ip, io⟩, -⟩ := a1Buf_facts m sys pda space tag key bump (by omega) f80.1 f80.2
  have u1 : UInt64.toNat 1 = 1 := rfl
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at il id ip io
  simp only [decodeCpiInvocation, u1, decodeCpiInfos, cpiAddrWritable, List.any_cons, List.any_nil,
    Bool.or_false, memReadU64_eq, UInt64.add_assoc, UInt64.reduceAdd]
  exact accountWritable_below hp il io ip (by rw [id]; exact hlp) (by omega)
    (by simp only; rw [UInt64.toNat_add]; simp; omega) (by simp only; rw [UInt64.toNat_add]; simp; omega)

end Spec.Amm
