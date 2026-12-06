import AmmSpec.Amm.LiqHelpers

/-!
# Account lengths across a call

A called program may write an account's length word (it is part of what a writable account info lets it change).
`CpiLensBounded`: it never leaves one above Solana's 10 MiB (`MAX_PERMITTED_DATA_LENGTH`; Agave refuses a call that
grows an account past it). `tc_len_bounded`: after a source transfer, an account it was passed still has at most
10 MiB of data, so it may be passed to a second call (deposits and withdrawals pass the same account to two).
-/

set_option linter.unusedSimpArgs false

namespace Spec.Amm
open LeanSVM

/-- A called program leaves each account it may write with at most 10 MiB of data: after a successful call whose
account infos all point where Agave serializes accounts (`SerialInfo`), in what the handler proposes, the length
word of a writable info (8 bytes past its lamports) is at most 10 MiB, when it held the info's length, that length
was at most 10 MiB, and no other account's info may write the word (`OwnLenWord`).

Agave plausibly satisfies it: with the infos laid out as it serializes accounts, the word is the account's
serialized length, which after the call `cpi_common` sets to the account's new length (or leaves at the info's
length if unchanged); a callee changes a length only through `BorrowedAccount::set_data_length`, which refuses
one above `MAX_PERMITTED_DATA_LENGTH` (10 MiB); and no other account's write-back reaches the word. A failed call
constrains nothing here. Without the premises it would not hold of Agave: for an info pointing elsewhere, Agave
writes the length elsewhere and leaves whatever the word held. -/
def CpiLensBounded (h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)) : Prop :=
  ∀ m inv, (h m inv).1 = 0 → (∀ j ∈ inv.infos, SerialInfo j) → ∀ i ∈ inv.infos, i.isWritable = true →
    OwnLenWord m (h m inv).2 inv.infos i → i.dataLen.toNat ≤ 10485760 →
    (memReadU64 (h m inv).2 (i.lamportsPtr + 8)).toNat ≤ 10485760

theorem accountWritable_len_window {p : UInt64 → UInt8} {i : CpiAccountInfo} {y k : UInt64}
    (hw : i.isWritable = true) (hl : i.lamportsPtr = y + 72) (hk : k < 8) :
    cpiAccountWritable p i (y + 80 + k) = true := by
  unfold cpiAccountWritable
  have e : y + 80 + k - (y + 72 + 8) = k := by
    rw [show y + 72 + 8 = y + 80 by rw [UInt64.add_assoc]; rfl, UInt64.add_comm (y + 80) k, UInt64.add_sub_cancel]
  simp [hw, hl, e, hk]

/-- After a call, the length word of an account `y`: either the call's info for it is writable and the proposal's
word is taken (bounded by `CpiLensBounded`), or no info may write it. -/
theorem invoke_len {ix ip il sp sl rc : UInt64} {s t : SvmState} {y : UInt64}
    (h : sysInvokeSignedC ix ip il sp sl s = .ok rc t) (hL : CpiLensBounded s.cpiHandler)
    (hM : (s.readU64 (y + 80)).toNat ≤ 10485760)
    (hS : ∀ i ∈ (decodeCpiInvocation s.mem ix ip il sp sl).infos, SerialInfo i)
    (hi : ∀ i ∈ (decodeCpiInvocation s.mem ix ip il sp sl).infos,
      (i.isWritable = true ∧ i.lamportsPtr = y + 72 ∧ i.dataLen = s.readU64 (y + 80)) ∨
      ∀ k : UInt64, k < 8 →
        cpiAccountWritable (s.cpiHandler s.mem (decodeCpiInvocation s.mem ix ip il sp sl)).2 i (y + 80 + k) = false) :
    (t.readU64 (y + 80)).toNat ≤ 10485760 := by
  unfold sysInvokeSignedC at h
  split at h
  · cases h; exact hM
  · try dsimp only at h
    generalize hinv : decodeCpiInvocation s.mem ix ip il sp sl = inv at h hi hS
    generalize hr : s.cpiHandler s.mem inv = r at h
    obtain ⟨rc', P⟩ := r
    try dsimp only at h
    split at h
    · cases h; exact hM
    · rename_i hrc
      simp only [SvmStep.ok.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have hrc0 : (s.cpiHandler s.mem inv).1 = 0 := by simpa using hrc
      have hP : (s.cpiHandler s.mem inv).2 = P := by rw [hr]
      rw [hP] at hi
      by_cases hex : ∃ i ∈ inv.infos, i.isWritable = true ∧ i.lamportsPtr = y + 72 ∧ i.dataLen = s.readU64 (y + 80)
      · obtain ⟨i, hmem, hw, hl, hdl⟩ := hex
        have e : y + 72 + 8 = y + 80 := by rw [UInt64.add_assoc]; rfl
        have own : OwnLenWord s.mem (s.cpiHandler s.mem inv).2 inv.infos i := by
          refine ⟨by rw [hl, e, hdl]; rfl, fun j hj hne k hk => ?_⟩
          rcases hi j hj with ⟨-, hl', -⟩ | hno
          · exact absurd (hl'.trans hl.symm) hne
          · rw [hP, hl, e]; exact hno k hk
        have := hL s.mem inv hrc0 hS i hmem hw own (by rw [hdl]; exact hM)
        rw [hP, hl] at this
        rw [e] at this
        show (memReadU64 _ (y + 80)).toNat ≤ 10485760
        rw [memReadU64_congr (M := P) fun k hk => by
          simp only [hP]
          rw [show cpiAddrWritable P inv.infos (y + 80 + k) = true from
            List.any_eq_true.mpr ⟨i, hmem, accountWritable_len_window hw hl hk⟩]
          rfl]
        exact this
      · have hall : ∀ k : UInt64, k < 8 → cpiAddrWritable P inv.infos (y + 80 + k) = false := by
          intro k hk
          unfold cpiAddrWritable
          rw [List.any_eq_false]
          intro i hmem
          rcases hi i hmem with ⟨hw, hl, hd⟩ | hno
          · exact absurd ⟨i, hmem, hw, hl, hd⟩ hex
          · simp [hno k hk]
        show (memReadU64 _ (y + 80)).toNat ≤ 10485760
        rw [memReadU64_congr (M := s.mem) fun k hk => by simp only [hP]; rw [hall k hk]; rfl]
        exact hM

/-- A source transfer leaves each account `y` it was passed (as its `j`-th) with at most 10 MiB of data, when the
other three accounts lie apart from `y`'s length word. -/
theorem tc_len_bounded {tp accs amt sig y : UInt64} {dec : UInt8} {S : SvmState} (j : UInt64) (hj : j < 4)
    (hL : CpiLensBounded S.cpiHandler)
    (hsp : 1024 ≤ S.stackSp.toNat) (hsp' : S.stackSp.toNat ≤ inputStart.toNat)
    (hy : S.readU64 (accs + 8 * j) = y)
    (hacc : ∀ k : UInt64, k < 4 → InInput (S.readU64 (accs + 8 * k)) ∧
      (S.readU64 (S.readU64 (accs + 8 * k) + 80)).toNat ≤ 10485760 ∧
      (k ≠ j → ∀ a : UInt64, y.toNat + 80 ≤ a.toNat → a.toNat < y.toNat + 88 → Away S a (S.readU64 (accs + 8 * k)))) :
    ((after (Kit.cpiExecTC tp accs amt dec sig S)).readU64 (y + 80)).toNat ≤ 10485760 := by
  have hin := inputStart.toNat_lt
  have hinN : inputStart.toNat = 17179869184 := rfl
  have hY : InInput y := by have := (hacc j hj).1; rwa [hy] at this
  have hYl : (S.readU64 (y + 80)).toNat ≤ 10485760 := by have := (hacc j hj).2.1; rwa [hy] at this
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
  have hM : ((tcBuf { S with stackSp := b } b tp src mint dst auth amt dec).readU64 (y + 80)).toNat ≤ 10485760 := by
    rw [Kit.readU64_congr (s := S) fun k hk => by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
      exact tcBuf_frame _ _ _ _ _ _ _ _ (by omega) _ (by
        right; have := hY.1; have := hY.2; rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega)]
    exact hYl
  have hMe : (tcBuf { S with stackSp := b } b tp src mint dst auth amt dec).readU64 (y + 80) = S.readU64 (y + 80) :=
    Kit.readU64_congr (s := S) fun k hk => by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
      exact tcBuf_frame _ _ _ _ _ _ _ _ (by omega) _ (by
        right; have := hY.1; have := hY.2; rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega)
  have hk4 := tcBuf_ikeys { S with stackSp := b } tp src mint dst auth amt dec (b := b) (by omega)
  obtain ⟨k0, k1, k2, k3⟩ := hk4
  refine invoke_len hI (by rw [tcBuf_cpiHandler]; exact hL) hM ?_ ?_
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
      · exact Or.inl ⟨hw, hl, hdl'.trans hMe.symm⟩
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
