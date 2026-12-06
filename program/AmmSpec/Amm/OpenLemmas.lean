import AmmSpec.Amm.AllocProof
import AmmSpec.Amm.DepositP4f

/-!
# Lemmas for opening a pool: the source's `Allocate`, what it keeps, and the checks on agreeing memories
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

/-- The source's `systemAllocateSigned` ends in success or in its invocation's nonzero code; either way its handler
is the state's own and its stack pointer 200 below. -/
theorem alloc_cases (sys pda space : UInt64) (tag : UInt32) (key : UInt64) (bump : UInt8) (s : SvmState) :
    ((CPI.systemAllocateSigned sys pda space tag key bump s =
        .ok () (after (CPI.systemAllocateSigned sys pda space tag key bump s)) ∧
        code (CPI.systemAllocateSigned sys pda space tag key bump s) = 0) ∨
      (CPI.systemAllocateSigned sys pda space tag key bump s =
        .err (code (CPI.systemAllocateSigned sys pda space tag key bump s))
          (after (CPI.systemAllocateSigned sys pda space tag key bump s)) ∧
        code (CPI.systemAllocateSigned sys pda space tag key bump s) ≠ 0)) ∧
    (after (CPI.systemAllocateSigned sys pda space tag key bump s)).cpiHandler = s.cpiHandler ∧
    (after (CPI.systemAllocateSigned sys pda space tag key bump s)).stackSp = s.stackSp - 200 := by
  obtain ⟨rc, t, hI⟩ := sysInvoke_ok (s.stackSp - 200) (s.stackSp - 200 + 56) 1 (s.stackSp - 200 + 184) 1
    (a1Buf { s with stackSp := s.stackSp - 200 } (s.stackSp - 200) sys pda space tag key bump)
  obtain ⟨e1, e2⟩ := Kit.sysInvokeSignedC_fields hI
  have h := (Kit.systemAllocateSigned_eq sys pda space tag key bump ▸ sysAlloc_eq sys pda space tag key bump s :
    CPI.systemAllocateSigned sys pda space tag key bump s = _)
  rw [hI] at h
  obtain ⟨hc, ha⟩ := cases_of_invoke h
  refine ⟨hc, ?_, ?_⟩ <;> rw [ha]
  · rw [e2, a1Buf_cpiHandler]
  · rw [e1, a1Buf_stackSp]

/-- The source's `systemAllocateSigned` changes nothing in the input region outside what the called program may write
back into its account. -/
theorem alloc_keep {sys pda space key a : UInt64} {tag : UInt32} {bump : UInt8} {S : SvmState}
    (hsp : 1224 ≤ S.stackSp.toNat) (hsp' : S.stackSp.toNat + 144 ≤ inputStart.toNat) (ha : inputStart.toNat ≤ a.toNat)
    (hp : InInput pda) (hlp : (S.readU64 (pda + 80)).toNat ≤ 10485760) (wp : Away S a pda) :
    (after (CPI.systemAllocateSigned sys pda space tag key bump S)).mem a = S.mem a := by
  have hin := inputStart.toNat_lt
  have hinN : inputStart.toNat = 17179869184 := rfl
  have hbN : (S.stackSp - 200).toNat + 200 = S.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  obtain ⟨rc, t, hI⟩ := sysInvoke_ok (S.stackSp - 200) (S.stackSp - 200 + 56) 1 (S.stackSp - 200 + 184) 1
    (a1Buf { S with stackSp := S.stackSp - 200 } (S.stackSp - 200) sys pda space tag key bump)
  rw [Kit.systemAllocateSigned_eq, sysAlloc_eq, hI, after_andThen_require]
  refine ((sysInvokeSignedC_preserves_non_writable _ _ _ _ _ _ _ _ hI).2 a ?_).trans
    (a1Buf_frame _ _ _ _ _ _ _ (by omega) a (by omega))
  have f80 : (S.stackSp - 200).toNat + 344 ≤ (pda + 80).toNat ∧ (pda + 80).toNat + 8 < 2 ^ 64 := by
    have := hp.1; have := hp.2; rw [UInt64.toNat_add]; simp; omega
  obtain ⟨-, -, -, -, -, -, ⟨il, id, ip, io⟩, -⟩ :=
    a1Buf_facts { S with stackSp := S.stackSp - 200 } sys pda space tag key bump (by omega) f80.1 f80.2
  have u1 : UInt64.toNat 1 = 1 := rfl
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at il id ip io
  simp only [decodeCpiInvocation, u1, decodeCpiInfos, cpiAddrWritable, List.any_cons, List.any_nil,
    Bool.or_false, memReadU64_eq, UInt64.add_assoc, UInt64.reduceAdd]
  have rd : ∀ c, ({ S with stackSp := S.stackSp - 200 } : SvmState).readU64 c = S.readU64 c := fun _ => rfl
  rw [rd] at id
  unfold Away at wp
  exact accountWritable_away hp il io ip (by rw [id]; exact hlp) (by rw [id]; exact wp)
    (by simp only; rw [UInt64.toNat_add]; simp; omega)

theorem alloc_keep_len {sys pda space key w : UInt64} {tag : UInt32} {bump : UInt8} {S : SvmState}
    (hsp : 1224 ≤ S.stackSp.toNat) (hsp' : S.stackSp.toNat + 144 ≤ inputStart.toNat) (hw : InInput w)
    (hp : InInput pda) (hlp : (S.readU64 (pda + 80)).toNat ≤ 10485760)
    (wp : ∀ a : UInt64, w.toNat + 80 ≤ a.toNat → a.toNat < w.toNat + 88 → Away S a pda) :
    (after (CPI.systemAllocateSigned sys pda space tag key bump S)).readU64 (w + 80) = S.readU64 (w + 80) :=
  Kit.readU64_congr fun k hk => by
    have hk' := UInt64.lt_iff_toNat_lt.mp hk; simp at hk'
    have hw1 := hw.1; have hw2 := hw.2
    have e : (w + 80 + k).toNat = w.toNat + 80 + k.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
    exact alloc_keep hsp hsp' (by omega) hp hlp (wp _ (by omega) (by omega))

section agree
variable {e s : SvmState}

theorem vaultCode_agree (h : AgreeFrom inputStart e s) {v mint tp auth : UInt64} (hv : InInput v) (hm : InInput mint)
    (ht : InInput tp) (ha : InInput auth) : vaultCode e v mint tp auth = vaultCode s v mint tp auth := by
  unfold vaultCode
  have h40 := inIn_add hv 40 (by decide); have h80 := inIn_add hv 80 (by decide)
  have h88 := inIn_add hv 88 (by decide); have h120 := inIn_add hv 120 (by decide)
  have h152 := inIn_add hv 152 (by decide); have h160 := inIn_add hv 160 (by decide)
  have h196 := inIn_add hv 196 (by decide); have h217 := inIn_add hv 217 (by decide)
  have r32 : ∀ x : UInt64, inputStart.toNat ≤ x.toNat → x.toNat + 4 ≤ 2 ^ 64 → e.readU32 x = s.readU32 x := by
    intro x hx hx'
    unfold SvmState.readU32
    rw [h x hx, h (x + 1) (by rw [UInt64.toNat_add]; simp; omega), h (x + 2) (by rw [UInt64.toNat_add]; simp; omega),
      h (x + 3) (by rw [UInt64.toNat_add]; simp; omega)]
  rw [keyEq_agree h h40 (inIn_add ht 8 (by decide)), readU64_agree h h80.1 (by omega),
    keyEq_agree h h88 (inIn_add hm 8 (by decide)), keyEq_agree h h120 (inIn_add ha 8 (by decide)),
    readU64_agree h h152.1 (by omega), r32 _ h160.1 (by omega), readU8_agree h h196.1, r32 _ h217.1 (by omega)]

theorem lpCode_agree (h : AgreeFrom inputStart e s) {lp tp auth : UInt64} (hl : InInput lp)
    (ht : InInput tp) (ha : InInput auth) : lpCode e lp tp auth = lpCode s lp tp auth := by
  unfold lpCode
  have h40 := inIn_add hl 40 (by decide); have h80 := inIn_add hl 80 (by decide)
  have h88 := inIn_add hl 88 (by decide); have h92 := inIn_add hl 92 (by decide)
  have h124 := inIn_add hl 124 (by decide); have h133 := inIn_add hl 133 (by decide)
  have h134 := inIn_add hl 134 (by decide)
  have r32 : ∀ x : UInt64, inputStart.toNat ≤ x.toNat → x.toNat + 4 ≤ 2 ^ 64 → e.readU32 x = s.readU32 x := by
    intro x hx hx'
    unfold SvmState.readU32
    rw [h x hx, h (x + 1) (by rw [UInt64.toNat_add]; simp; omega), h (x + 2) (by rw [UInt64.toNat_add]; simp; omega),
      h (x + 3) (by rw [UInt64.toNat_add]; simp; omega)]
  rw [keyEq_agree h h40 (inIn_add ht 8 (by decide)), readU64_agree h h80.1 (by omega), r32 _ h88.1 (by omega),
    keyEq_agree h h92 (inIn_add ha 8 (by decide)), readU64_agree h h124.1 (by omega), readU8_agree h h133.1,
    r32 _ h134.1 (by omega)]

theorem keyCopy_agree (h : AgreeFrom inputStart e s) {d src : UInt64}
    (hs : inputStart.toNat ≤ src.toNat ∧ src.toNat + 2 ^ 20 ≤ 2 ^ 64) :
    AgreeFrom inputStart (keyCopy e d src) (keyCopy s d src) := by
  unfold keyCopy; dsimp only
  have t : ∀ (a b : SvmState), AgreeFrom inputStart a b → ∀ c : UInt64, c.toNat ≤ 24 →
      a.readU64 (src + c) = b.readU64 (src + c) := fun a b hab c hc =>
    readU64_agree hab (by rw [UInt64.toNat_add]; omega) (by rw [UInt64.toNat_add]; omega)
  have t0 : e.readU64 src = s.readU64 src := by have := t e s h 0 (by decide); simpa using this
  rw [t0]
  have h1 := h.write64 d (s.readU64 src)
  rw [t _ _ h1 8 (by decide)]
  have h2 := h1.write64 (d + 8) ((s.writeU64 d (s.readU64 src)).readU64 (src + 8))
  rw [t _ _ h2 16 (by decide)]
  have h3 := h2.write64 (d + 16) (((s.writeU64 d (s.readU64 src)).writeU64 (d + 8)
    ((s.writeU64 d (s.readU64 src)).readU64 (src + 8))).readU64 (src + 16))
  rw [t _ _ h3 24 (by decide)]
  exact h3.write64 _ _

end agree

end Spec.Amm
