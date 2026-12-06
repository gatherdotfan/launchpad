import AmmSpec.Amm.CpiLen

/-!
# The source's burn and mint, as the liquidity instructions use them

How a source `tokenBurn` or `cpiExecMT` ends (`burn_cases`, `mt_cases`), and what it keeps in the input region
(`burn_keep_len`, `mt_keep_len`: the length of an account apart from its three).
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

theorem after_andThen_require (rc : UInt64) (t : SvmState) :
    after (andThen (SvmStep.ok rc t) fun rc => SolanaM.require (rc == 0) rc) = t := by
  simp only [andThen_ok, SolanaM.require]; split <;> rfl

theorem cases_of_invoke {r : SvmStep Unit} {rc : UInt64} {t : SvmState}
    (h : r = andThen (SvmStep.ok rc t) fun rc => SolanaM.require (rc == 0) rc) :
    ((r = .ok () (after r) ∧ code r = 0) ∨ (r = .err (code r) (after r) ∧ code r ≠ 0)) ∧ after r = t := by
  subst h
  simp only [andThen_ok, SolanaM.require]
  by_cases h0 : rc = 0
  · subst h0; simp [SolanaM.pure, after, code]
  · have : (rc == 0) = false := by simpa using h0
    simp only [this, Bool.false_eq_true, ite_false, SolanaM.fail, after, code]
    simp [h0]

/-- The source's `tokenBurn` ends in success, or in its invocation's nonzero code; either way its handler is the
state's own and its stack pointer 272 below. -/
theorem burn_cases (tp x y z amt : UInt64) (s : SvmState) :
    ((CPI.tokenBurn tp x y z amt s = .ok () (after (CPI.tokenBurn tp x y z amt s)) ∧
        code (CPI.tokenBurn tp x y z amt s) = 0) ∨
      (CPI.tokenBurn tp x y z amt s = .err (code (CPI.tokenBurn tp x y z amt s)) (after (CPI.tokenBurn tp x y z amt s)) ∧
        code (CPI.tokenBurn tp x y z amt s) ≠ 0)) ∧
    (after (CPI.tokenBurn tp x y z amt s)).cpiHandler = s.cpiHandler ∧
    (after (CPI.tokenBurn tp x y z amt s)).stackSp = s.stackSp - 272 := by
  obtain ⟨rc, t, hI⟩ := sysInvoke_ok (s.stackSp - 272) (s.stackSp - 272 + 88) 3 0 0
    (t3Buf { s with stackSp := s.stackSp - 272 } (s.stackSp - 272) tp x y z 8 amt)
  obtain ⟨e1, e2⟩ := Kit.sysInvokeSignedC_fields hI
  have h := tokenBurn_eq tp x y z amt s
  rw [hI] at h
  obtain ⟨hc, ha⟩ := cases_of_invoke h
  refine ⟨hc, ?_, ?_⟩ <;> rw [ha]
  · rw [e2, t3Buf_cpiHandler]
  · rw [e1, t3Buf_stackSp]

/-- The source's `cpiExecMT` ends in success, or in its invocation's nonzero code; either way its handler is the
state's own and its stack pointer 272 below. -/
theorem mt_cases (tp accs amt sig : UInt64) (s : SvmState) :
    ((Kit.cpiExecMT tp accs amt sig s = .ok () (after (Kit.cpiExecMT tp accs amt sig s)) ∧
        code (Kit.cpiExecMT tp accs amt sig s) = 0) ∨
      (Kit.cpiExecMT tp accs amt sig s = .err (code (Kit.cpiExecMT tp accs amt sig s)) (after (Kit.cpiExecMT tp accs amt sig s)) ∧
        code (Kit.cpiExecMT tp accs amt sig s) ≠ 0)) ∧
    (after (Kit.cpiExecMT tp accs amt sig s)).cpiHandler = s.cpiHandler ∧
    (after (Kit.cpiExecMT tp accs amt sig s)).stackSp = s.stackSp - 272 := by
  obtain ⟨rc, t, hI⟩ := sysInvoke_ok (s.stackSp - 272) (s.stackSp - 272 + 88) 3 sig 1
    (t3Buf { s with stackSp := s.stackSp - 272 } (s.stackSp - 272) tp (s.readU64 accs) (s.readU64 (accs + 8))
      (s.readU64 (accs + 16)) 7 amt)
  obtain ⟨e1, e2⟩ := Kit.sysInvokeSignedC_fields hI
  have h := cpiExecMT_eq tp accs amt sig s
  rw [hI] at h
  obtain ⟨hc, ha⟩ := cases_of_invoke h
  refine ⟨hc, ?_, ?_⟩ <;> rw [ha]
  · rw [e2, t3Buf_cpiHandler]
  · rw [e1, t3Buf_stackSp]

/-- `Away` depends on the account's length only. -/
theorem away_len {S T : SvmState} {a x : UInt64} (he : T.readU64 (x + 80) = S.readU64 (x + 80)) (h : Away S a x) :
    Away T a x := by
  unfold Away at *; rw [he]; exact h

theorem gap_len {S T : SvmState} {x y : UInt64} (he : T.readU64 (x + 80) = S.readU64 (x + 80)) (h : Gap S x y) :
    Gap T x y := by
  unfold Gap at *; rw [he]; exact h

/-- A source burn changes nothing in the input region outside what the called program may write back into its
three accounts. -/
theorem burn_keep {tp x y z amt a : UInt64} {S : SvmState}
    (hsp : 1296 ≤ S.stackSp.toNat) (hsp' : S.stackSp.toNat + 72 ≤ inputStart.toNat) (ha : inputStart.toNat ≤ a.toNat)
    (hx : InInput x) (hy : InInput y) (hz : InInput z)
    (hlx : (S.readU64 (x + 80)).toNat ≤ 10485760) (hly : (S.readU64 (y + 80)).toNat ≤ 10485760)
    (hlz : (S.readU64 (z + 80)).toNat ≤ 10485760) (wx : Away S a x) (wy : Away S a y) (wz : Away S a z) :
    (after (CPI.tokenBurn tp x y z amt S)).mem a = S.mem a := by
  have hbN : (S.stackSp - 272).toNat + 272 = S.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  obtain ⟨rc, t, hI⟩ := sysInvoke_ok (S.stackSp - 272) (S.stackSp - 272 + 88) 3 0 0
    (t3Buf { S with stackSp := S.stackSp - 272 } (S.stackSp - 272) tp x y z 8 amt)
  rw [tokenBurn_eq, hI, after_andThen_require]
  have rd : ∀ c, ({ S with stackSp := S.stackSp - 272 } : SvmState).readU64 c = S.readU64 c := fun _ => rfl
  exact t3Buf_keep (m := { S with stackSp := S.stackSp - 272 }) (by omega) (by omega) ha hx hy hz
    (by rw [rd]; exact hlx) (by rw [rd]; exact hly) (by rw [rd]; exact hlz) (away_len (rd _) wx) (away_len (rd _) wy)
    (away_len (rd _) wz) hI

/-- A source burn leaves the length of an account `w` apart from its three accounts. -/
theorem burn_keep_len {tp x y z amt w : UInt64} {S : SvmState}
    (hsp : 1296 ≤ S.stackSp.toNat) (hsp' : S.stackSp.toNat + 72 ≤ inputStart.toNat) (hw : InInput w)
    (hx : InInput x) (hy : InInput y) (hz : InInput z)
    (hlx : (S.readU64 (x + 80)).toNat ≤ 10485760) (hly : (S.readU64 (y + 80)).toNat ≤ 10485760)
    (hlz : (S.readU64 (z + 80)).toNat ≤ 10485760)
    (wx : ∀ a : UInt64, w.toNat + 80 ≤ a.toNat → a.toNat < w.toNat + 88 → Away S a x)
    (wy : ∀ a : UInt64, w.toNat + 80 ≤ a.toNat → a.toNat < w.toNat + 88 → Away S a y)
    (wz : ∀ a : UInt64, w.toNat + 80 ≤ a.toNat → a.toNat < w.toNat + 88 → Away S a z) :
    (after (CPI.tokenBurn tp x y z amt S)).readU64 (w + 80) = S.readU64 (w + 80) :=
  Kit.readU64_congr fun k hk => by
    have hk' := UInt64.lt_iff_toNat_lt.mp hk; simp at hk'
    have hw1 := hw.1; have hw2 := hw.2
    have e : (w + 80 + k).toNat = w.toNat + 80 + k.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
    exact burn_keep hsp hsp' (by omega) hx hy hz hlx hly hlz (wx _ (by omega) (by omega)) (wy _ (by omega) (by omega))
      (wz _ (by omega) (by omega))

/-- A source `cpiExecMT` changes nothing in the input region outside what the called program may write back into its
three accounts. -/
theorem mt_keep {tp accs amt sig a : UInt64} {S : SvmState}
    (hsp : 1296 ≤ S.stackSp.toNat) (hsp' : S.stackSp.toNat + 72 ≤ inputStart.toNat) (ha : inputStart.toNat ≤ a.toNat)
    (hacc : ∀ k : UInt64, k < 3 → InInput (S.readU64 (accs + 8 * k)) ∧
      (S.readU64 (S.readU64 (accs + 8 * k) + 80)).toNat ≤ 10485760 ∧ Away S a (S.readU64 (accs + 8 * k))) :
    (after (Kit.cpiExecMT tp accs amt sig S)).mem a = S.mem a := by
  have hbN : (S.stackSp - 272).toNat + 272 = S.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  obtain ⟨i0, l0, w0⟩ := hacc 0 (by decide)
  obtain ⟨i1, l1, w1⟩ := hacc 1 (by decide)
  obtain ⟨i2, l2, w2⟩ := hacc 2 (by decide)
  simp only [UInt64.reduceMul, UInt64.add_zero] at i0 l0 w0 i1 l1 w1 i2 l2 w2
  obtain ⟨rc, t, hI⟩ := sysInvoke_ok (S.stackSp - 272) (S.stackSp - 272 + 88) 3 sig 1
    (t3Buf { S with stackSp := S.stackSp - 272 } (S.stackSp - 272) tp (S.readU64 accs) (S.readU64 (accs + 8))
      (S.readU64 (accs + 16)) 7 amt)
  rw [cpiExecMT_eq, hI, after_andThen_require]
  have rd : ∀ c, ({ S with stackSp := S.stackSp - 272 } : SvmState).readU64 c = S.readU64 c := fun _ => rfl
  exact t3Buf_keep (m := { S with stackSp := S.stackSp - 272 }) (by omega) (by omega) ha i0 i1 i2
    (by rw [rd]; exact l0) (by rw [rd]; exact l1) (by rw [rd]; exact l2) (away_len (rd _) w0) (away_len (rd _) w1)
    (away_len (rd _) w2) hI

/-- A source `cpiExecMT` leaves the length of an account `w` apart from its three accounts. -/
theorem mt_keep_len {tp accs amt sig w : UInt64} {S : SvmState}
    (hsp : 1296 ≤ S.stackSp.toNat) (hsp' : S.stackSp.toNat + 72 ≤ inputStart.toNat) (hw : InInput w)
    (hacc : ∀ k : UInt64, k < 3 → InInput (S.readU64 (accs + 8 * k)) ∧
      (S.readU64 (S.readU64 (accs + 8 * k) + 80)).toNat ≤ 10485760 ∧
      ∀ a : UInt64, w.toNat + 80 ≤ a.toNat → a.toNat < w.toNat + 88 → Away S a (S.readU64 (accs + 8 * k))) :
    (after (Kit.cpiExecMT tp accs amt sig S)).readU64 (w + 80) = S.readU64 (w + 80) :=
  Kit.readU64_congr fun k hk => by
    have hk' := UInt64.lt_iff_toNat_lt.mp hk; simp at hk'
    have hw1 := hw.1; have hw2 := hw.2
    have e : (w + 80 + k).toNat = w.toNat + 80 + k.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
    exact mt_keep hsp hsp' (by omega) fun j hj =>
      ⟨(hacc j hj).1, (hacc j hj).2.1, (hacc j hj).2.2 _ (by omega) (by omega)⟩

end Spec.Amm
