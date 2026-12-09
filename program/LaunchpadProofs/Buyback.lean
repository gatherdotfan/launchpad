import LaunchpadProofs.InitConfig
import LaunchpadProofs.Keeps

set_option launchpad.aomega true

/-!
# BuybackAndBurn, whole (Layer 2)

`buybackAndBurn_ok`: a successful BuybackAndBurn was given the thirteen accounts Config and the LEAN pool record,
by Config's keeper, with SPL Token and Token-2022 where they must be (`BuybackOk`). It spent `buyIn` SOL (the
amount asked, at most the buyback vault's balance and Config's cap; more than 0) on the LEAN pool, lean-amm's
`swapStep` giving at least the minimum asked; the buyback vault paid that wSOL into the pool's SOL vault (signed
for Config's authority); the pool's LEAN vault paid the LEAN out into the burn account (signed for the pool's
authority), which burnt it at once (`BurnChecked`, signed for Config's authority), so the burn account ends as
it began and the supply fell by that much; the pool's reserves are the swap's and its volume rose by the SOL;
Config's totals rose by the SOL, the LEAN and one buyback, and the time of the last buyback is the clock's
(`KeepsClock`: no call in between moves it); nothing else above the stack changed (`BuybackDone`).
`entrypoint_buybackAndBurn` states it from the entrypoint (byte 14, 13 accounts).

Assumed, as hypotheses: SPL Token's `TransferChecked` (`TransferSpecAll`), and Token-2022's `TransferChecked` and
`BurnChecked` on mints whose bytes have some property `P` (`TransferSpec P`, `TokenBurnCheckedSpec P`), the LEAN
mint having it (`MintLocal P`). Both contracts have the owner and delegate paths; the burn also the path on which
the account is `Unowned` (owned by the System program or the incinerator) and no authority is checked.
-/

namespace LaunchpadProofs

open LeanSVM LeanSVM.CPI Kit Launchpad LeanAmm

set_option linter.unusedSimpArgs false

/-! ## The clock's Unix time -/

theorem currentTime_ok {s s' : SvmState} {v : UInt64} (hsp : 48 ≤ s.stackSp.toNat)
    (h : currentTime s = .ok v s') : v = s.unixTimestamp ∧ StackOnly s s' ∧ s.stackSp.toNat = s'.stackSp.toNat + 40 := by
  unfold currentTime stackAlloc rawStackAlloc getClock sysGetClock loadU64 at h
  simp only [UInt64.reduceAdd, UInt64.reduceAnd] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  simp only [SvmStep.ok.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
  have e : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
  have hne : (s.stackSp - 40 == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h0
    have h1 := congrArg UInt64.toNat h0; rw [e] at h1
    have h2 : (0 : UInt64).toNat = 0 := rfl
    have h3 : s.stackSp.toNat - 40 = 0 := h1.trans h2
    omega
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  simp only [hne, Bool.false_eq_true, ite_false, SvmStep.ok.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok h; obtain ⟨-, rfl⟩ := require_ok h3
  simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  have hlt := s.stackSp.toNat_lt
  generalize hB : s.stackSp - 40 = b at e ⊢
  have w : ∀ (t : SvmState) (c : UInt64) (v : UInt64), c.toNat ≤ 32 →
      ∀ x : UInt64, (x.toNat < b.toNat + c.toNat ∨ b.toNat + c.toNat + 8 ≤ x.toNat) →
      (t.writeU64 (b + c) v).mem x = t.mem x := by
    intro t c v hc x hx
    apply mem_writeU64_outside
    · exact UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add]; simp; omega)
    · rcases hx with hx | hx
      · left; exact UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_add]; omega)
      · right; exact UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega)
  have w0 : ∀ (t : SvmState) (v : UInt64) (x : UInt64), (x.toNat < b.toNat ∨ b.toNat + 8 ≤ x.toNat) →
      (t.writeU64 b v).mem x = t.mem x := fun t v x hx => by
    have := w t 0 v (by simp) x (by simpa using hx); simpa using this
  refine ⟨?_, ⟨⟨_, b, rfl⟩, by simp only [stackSp_writeU64]; omega, fun x hx => ?_⟩, by simp only [stackSp_writeU64]; omega⟩
  · exact readU64_writeU64_same _ _ _
  · rw [w _ 32 _ (by simp) _ (by simp; omega), w _ 24 _ (by simp) _ (by simp; omega),
      w _ 16 _ (by simp) _ (by simp; omega), w _ 8 _ (by simp) _ (by simp; omega), w0 _ _ _ (by omega)]

/-! ## What keeps the clock -/

/-- A computation that, when it succeeds, leaves the clock (its Unix time and its slot) as it was. -/
def KeepsClock {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', m s = .ok a s' → s'.unixTimestamp = s.unixTimestamp ∧ s'.slot = s.slot

theorem KeepsClock.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : KeepsClock m)
    (hf : ∀ a, KeepsClock (f a)) : KeepsClock (m >>= f) := by
  intro s b s' h
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  obtain ⟨c1, d1⟩ := hm s a s1 h1
  obtain ⟨c2, d2⟩ := hf a s1 b s' h2
  exact ⟨c2.trans c1, d2.trans d1⟩

theorem KeepsClock.ite {α : Type} {c : Prop} [Decidable c] {m n : SolanaM α} (hm : KeepsClock m)
    (hn : KeepsClock n) : KeepsClock (if c then m else n) := by
  split <;> assumption

theorem kc_pure {α : Type} (a : α) : KeepsClock (pure a : SolanaM α) := by
  intro s b s' h; obtain ⟨-, rfl⟩ := pure_ok h; exact ⟨rfl, rfl⟩

theorem kc_require (c : Bool) (e : UInt64) : KeepsClock (SolanaM.require c e) := by
  intro s b s' h; obtain ⟨-, rfl⟩ := require_ok h; exact ⟨rfl, rfl⟩

theorem kc_store8 (p : UInt64) (v : UInt8) : KeepsClock (rawStoreU8 p v) := by
  intro s b s' h; simp only [rawStoreU8, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem kc_store32 (p : UInt64) (v : UInt32) : KeepsClock (rawStoreU32 p v) := by
  intro s b s' h; simp only [rawStoreU32, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem kc_store64 (p : UInt64) (v : UInt64) : KeepsClock (rawStoreU64 p v) := by
  intro s b s' h; simp only [rawStoreU64, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem kc_fail {α : Type} (e : UInt64) : KeepsClock (SolanaM.fail e : SolanaM α) := by
  intro s b s' h; simp [SolanaM.fail] at h

theorem kc_load8 (p : UInt64) : KeepsClock (rawLoadU8 p) := by
  intro s b s' h; cases h; exact ⟨rfl, rfl⟩

theorem kc_load64 (p : UInt64) : KeepsClock (rawLoadU64 p) := by
  intro s b s' h; cases h; exact ⟨rfl, rfl⟩

theorem kc_alloc (n : UInt64) : KeepsClock (rawStackAlloc n) := by
  intro s b s' h; simp only [rawStackAlloc, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem kc_invoke (a b c d e : UInt64) : KeepsClock (sysInvokeSignedC a b c d e) := by
  intro s r s' h
  unfold sysInvokeSignedC at h
  split at h
  · simp only [SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · dsimp only at h
    split at h
    · simp only [SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩
    · simp only [SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩

/-- Splits a computation into its steps and shows each keeps the clock. -/
macro "keeps_clock" : tactic => `(tactic| repeat (first
  | refine KeepsClock.bind ?_ (fun _ => ?_)
  | refine KeepsClock.ite ?_ ?_
  | exact kc_pure _ | exact kc_require _ _ | exact kc_store8 _ _ | exact kc_store32 _ _
  | exact kc_store64 _ _ | exact kc_load8 _ | exact kc_load64 _ | exact kc_alloc _
  | exact kc_invoke _ _ _ _ _ | exact kc_fail _
  | (dsimp only; done) | (dsimp only)))

theorem kc_writeAccountInfo (p : UInt64) (a : AccountView) : KeepsClock (writeAccountInfo p a) := by
  unfold writeAccountInfo AccountView.dataLen storeU64 storeU8; keeps_clock

theorem kc_cpiExec (prog accs n data dataLen signers : UInt64) :
    KeepsClock (cpiExec prog accs n data dataLen signers) := by
  unfold cpiExec cpiEntry writeMeta writeInstruction stackAlloc storeU64 storeU8 loadU64 loadU8
  keeps_clock
  all_goals first | exact kc_writeAccountInfo _ _ | skip

theorem kc_burnSigned (tp acct mint auth : UInt64) (amt : UInt64) (dec : UInt8) (ks : UInt64) (bump : UInt8) :
    KeepsClock (burnSigned tp acct mint auth amt dec ks bump) := by
  unfold burnSigned setAcc authSigner stackAlloc storeU64 storeU8 storeU32
  keeps_clock
  all_goals first | exact kc_cpiExec _ _ _ _ _ _ | skip

theorem kc_cpiExecTC (tp accs amt : UInt64) (dec : UInt8) (sg : UInt64) : KeepsClock (cpiExecTC tp accs amt dec sg) := by
  unfold cpiExecTC writeMeta writeInstruction stackAlloc storeU64 storeU8 loadU64
  keeps_clock
  all_goals first | exact kc_writeAccountInfo _ _ | skip

theorem kc_transferSigned (tp src mint dst pda amt : UInt64) (dec : UInt8) (tag : UInt32) (ks : UInt64) (bump : UInt8) :
    KeepsClock (tokenTransferCheckedSigned tp src mint dst pda amt dec tag ks bump) := by
  rw [tokenTransferCheckedSigned_eq]
  unfold stackAlloc storeU64 storeU8 storeU32
  keeps_clock
  all_goals first | exact kc_cpiExecTC _ _ _ _ _ | skip

/-! ## The record updates at the end -/

theorem clock_writeU64 (s : SvmState) (a v : UInt64) : (s.writeU64 a v).unixTimestamp = s.unixTimestamp := rfl

set_option maxHeartbeats 8000000 in
/-- The tail of a buyback: the pool's two reserves and volume, Config's three running totals (statistics, each
stopping at `2^64 - 1`) and the time of the last buyback (the clock's), which was none or at least Config's
interval ago; the event; nothing else above the stack. Config's data at `c`, the pool's at `d`. -/
theorem buybackTail_ok {c d nA nB v l : UInt64} {t s' : SvmState} {u : Unit}
    (hsp : 48 ≤ t.stackSp.toNat) (hc : t.stackSp.toNat ≤ c.toNat) (hcd : c.toNat + 400 ≤ d.toNat)
    (hd : d.toNat + 400 < 2 ^ 64)
    (h : (do
      storeU64 d Launchpad.offResA nA
      storeU64 d Launchpad.offResB nB
      addStat d offVolume v
      addStat c cSolSpent v
      addStat c cLeanBurnt l
      addStat c cBuybacks 1
      let now ← currentTime
      let last ← rawLoadU64 (c + cLastBuyback)
      let iv ← rawLoadU64 (c + cBuybackInterval)
      SolanaM.require (last == 0 || (now >= last && now - last >= iv)) (Err.custom 17)
      storeU64 c cLastBuyback now
      log64 6 v l now 0 : SolanaM Unit) t = .ok u s') :
    s'.readU64 (d + 208) = nA ∧ s'.readU64 (d + 216) = nB ∧
    s'.readU64 (d + 360) = satAdd (t.readU64 (d + 360)) v ∧
    s'.readU64 (c + 312) = satAdd (t.readU64 (c + 312)) v ∧
    s'.readU64 (c + 320) = satAdd (t.readU64 (c + 320)) l ∧
    s'.readU64 (c + 328) = satAdd (t.readU64 (c + 328)) 1 ∧
    s'.readU64 (c + 304) = t.unixTimestamp ∧
    (t.readU64 (c + 304) = 0 ∨ (t.readU64 (c + 304) ≤ t.unixTimestamp ∧
      t.readU64 (c + 376) ≤ t.unixTimestamp - t.readU64 (c + 304))) ∧ s'.cpiHandler = t.cpiHandler ∧
    (∃ L, s'.logs = L ++ event 6 v l t.unixTimestamp 0) ∧ s'.stackSp.toNat + 40 = t.stackSp.toNat ∧
    ∀ x : UInt64, t.stackSp.toNat ≤ x.toNat → Outside x (d + 208) → Outside x (d + 216) → Outside x (d + 360) →
      Outside x (c + 312) → Outside x (c + 320) → Outside x (c + 328) → Outside x (c + 304) →
      s'.mem x = t.mem x := by
  unfold storeU64 log64 at h
  obtain ⟨_, t1, h1, h⟩ := bind_ok h; simp only [store64_run, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  obtain ⟨_, t2, h2, h⟩ := bind_ok h; simp only [store64_run, SvmStep.ok.injEq] at h2; obtain ⟨-, rfl⟩ := h2
  obtain ⟨_, t3, h3, h⟩ := bind_ok h; obtain ⟨w3, hw3, o3, rfl⟩ := addStat_ok' h3
  obtain ⟨_, t4, h4, h⟩ := bind_ok h; obtain ⟨w4, hw4, o4, rfl⟩ := addStat_ok' h4
  obtain ⟨_, t5, h5, h⟩ := bind_ok h; obtain ⟨w5, hw5, o5, rfl⟩ := addStat_ok' h5
  obtain ⟨_, t6, h6, h⟩ := bind_ok h; obtain ⟨w6, hw6, o6, rfl⟩ := addStat_ok' h6
  obtain ⟨now, t7, h7, h⟩ := bind_ok h
  obtain ⟨hnow, O7, sp7⟩ := currentTime_ok (by simpa only [stackSp_writeU64] using hsp) h7
  obtain ⟨lst, t7a, h7a, h⟩ := bind_ok h
  simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h7a; obtain ⟨rfl, rfl⟩ := h7a
  obtain ⟨iv, t7b, h7b, h⟩ := bind_ok h
  simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h7b; obtain ⟨rfl, rfl⟩ := h7b
  obtain ⟨_, t7c, h7c, h⟩ := bind_ok h
  obtain ⟨hreq, ht7⟩ := require_ok h7c; rw [ht7] at h
  obtain ⟨_, t8, h8, h⟩ := bind_ok h; simp only [store64_run, SvmStep.ok.injEq] at h8; obtain ⟨-, rfl⟩ := h8
  simp only [log64_run, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h
  simp only [logs_readU64, logs_mem, logs_cpiHandler]
  simp only [Launchpad.offResA, Launchpad.offResB, offVolume, cSolSpent, cLeanBurnt, cBuybacks, cLastBuyback,
    cBuybackInterval, clock_writeU64, stackSp_writeU64] at *
  have a0 : (d + 208).toNat = d.toNat + 208 := by addr_lin
  have a1 : (d + 216).toNat = d.toNat + 216 := by addr_lin
  have a2 : (d + 360).toNat = d.toNat + 360 := by addr_lin
  have b0 : (c + 312).toNat = c.toNat + 312 := by addr_lin
  have b1 : (c + 320).toNat = c.toNat + 320 := by addr_lin
  have b2 : (c + 328).toNat = c.toNat + 328 := by addr_lin
  have b3 : (c + 304).toNat = c.toNat + 304 := by addr_lin
  have b4 : (c + 376).toNat = c.toNat + 376 := by addr_lin
  generalize d + 208 = q0 at *
  generalize d + 216 = q1 at *
  generalize d + 360 = q2 at *
  generalize c + 312 = q3 at *
  generalize c + 320 = q4 at *
  generalize c + 328 = q5 at *
  generalize c + 304 = q6 at *
  generalize c + 376 = q7 at *
  simp (disch := omega) only [rd_same, rd_apart] at hw3 hw4 hw5 hw6
  subst hw3 hw4 hw5 hw6 hnow
  have R7 : ∀ a : UInt64, t.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → t7.readU64 a = _ :=
    fun a h1 h2 => O7.rd (by simpa only [stackSp_writeU64] using h1) h2
  try simp only [logs_readU64, logs_mem, logs_cpiHandler]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨_, rfl⟩, ?_, ?_⟩
  · rw [rd_apart (by omega) (by omega) (by omega), R7 _ (by omega) (by omega)]
    simp (disch := omega) only [rd_same, rd_apart]
  · rw [rd_apart (by omega) (by omega) (by omega), R7 _ (by omega) (by omega)]
    simp (disch := omega) only [rd_same, rd_apart]
  · rw [rd_apart (by omega) (by omega) (by omega), R7 _ (by omega) (by omega)]
    simp (disch := omega) only [rd_same, rd_apart]
  · rw [rd_apart (by omega) (by omega) (by omega), R7 _ (by omega) (by omega)]
    simp (disch := omega) only [rd_same, rd_apart]
  · rw [rd_apart (by omega) (by omega) (by omega), R7 _ (by omega) (by omega)]
    simp (disch := omega) only [rd_same, rd_apart]
  · rw [rd_apart (by omega) (by omega) (by omega), R7 _ (by omega) (by omega)]
    simp (disch := omega) only [rd_same, rd_apart]
  · exact rd_same _ _ _
  · rw [R7 _ (by omega) (by omega), R7 _ (by omega) (by omega)] at hreq
    simp (disch := omega) only [rd_same, rd_apart] at hreq
    simpa only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] using hreq
  · simp only [cpiHandler_writeU64]; rw [O7.1.handler]; simp only [cpiHandler_writeU64]
  · omega
  · intro x hx o0 o1 o2 o3 o4 o5 o6
    rw [mem_apart o6 (by omega), O7.2.2 x (by simpa only [stackSp_writeU64] using hx)]
    simp (disch := first | assumption | omega) only [mem_apart]

/-! ## The token program's `BurnChecked` -/

/-- A `BurnChecked` that succeeds through `sysInvokeSignedC`, under `TokenBurnCheckedSpec P` for a mint whose
bytes have `P`: the decimals given are the mint's, and what `sysInvoke_burnX` gives. -/
theorem sysInvoke_burnCheckedX {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s s' : SvmState}
    {K : UInt64 × UInt64 × UInt64 × UInt64} {P : ByteArray → Prop} {inv : CpiInvocation}
    {acct mint auth : CpiAccountInfo} {rest : List CpiAccountInfo}
    (hT : TokenBurnCheckedSpec P s.cpiHandler K)
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s')
    (hinv : inv = decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen)
    (hprog : key s inv.progKeyPtr = K) (hlen : 10 ≤ inv.dataLen) (hop : s.mem inv.dataPtr = 15)
    (hinfos : inv.infos = acct :: mint :: auth :: rest) (hP : P (bytesAt s.mem mint.dataPtr mint.dataLen.toNat))
    (hmax : acct.dataLen ≤ 10485760 ∧ mint.dataLen ≤ 10485760) :
    s.mem (mint.dataPtr + 44) = s.mem (inv.dataPtr + 9) ∧
    bytesAt s.mem acct.dataPtr 32 = bytesAt s.mem mint.keyPtr 32 ∧
    82 ≤ mint.dataLen ∧ s.mem (mint.dataPtr + 45) = 1 ∧
    (Unowned s.mem acct.dataPtr ∨ AuthOk s.mem acct.dataPtr auth.keyPtr (s.readU64 (inv.dataPtr + 1))) ∧
    (s.readU64 (inv.dataPtr + 1)).toNat ≤ (s.readU64 (acct.dataPtr + tokBalance)).toNat ∧
    (s.readU64 (inv.dataPtr + 1)).toNat ≤ (s.readU64 (mint.dataPtr + 36)).toNat ∧
    (s'.readU64 (acct.dataPtr + tokBalance)).toNat =
      (s.readU64 (acct.dataPtr + tokBalance)).toNat - (s.readU64 (inv.dataPtr + 1)).toNat ∧
    (s'.readU64 (mint.dataPtr + 36)).toNat =
      (s.readU64 (mint.dataPtr + 36)).toNat - (s.readU64 (inv.dataPtr + 1)).toNat ∧
    (¬ Unowned s.mem acct.dataPtr → DelegatePath s.mem acct.dataPtr auth.keyPtr →
      (s'.readU64 (acct.dataPtr + tokAllowance)).toNat =
        (s.readU64 (acct.dataPtr + tokAllowance)).toNat - (s.readU64 (inv.dataPtr + 1)).toNat) ∧
    (∀ x, ¬ BurnMay acct mint x → s'.mem x = s.mem x) := by
  obtain ⟨h0, -⟩ := sysInvoke_ran h
  have h0' : (s.cpiHandler s.mem inv).1 = 0 := by rw [hinv]; exact h0
  obtain ⟨hD, dec⟩ := hT s.mem inv acct mint auth rest hprog hlen hop hinfos hP h0'
  exact ⟨dec, sysInvoke_burnX h hinv hinfos hD hmax⟩

set_option maxHeartbeats 16000000 in
/-- `burnSigned`: `BurnChecked` of `amt` from `acct`, signed for `auth` (`["auth", ks, bump]`), through a token
program behaving as `TokenBurnCheckedSpec P` says, on a mint whose bytes have `P`: the decimals given are the
mint's, and the burn is `Burnt` above the stack (on whichever of the three paths the token program took). -/
theorem burnSigned_ok {tp acct mint auth ks : Ptr} {amt : UInt64} {dec bump : UInt8} {s s' : SvmState} {u : Unit}
    {K : UInt64 × UInt64 × UInt64 × UInt64} {P : ByteArray → Prop}
    (hsp : 1000 ≤ s.stackSp.toNat) (htp : AboveStack s.stackSp tp) (hacct : AboveStack s.stackSp acct)
    (hmint : AboveStack s.stackSp mint) (hauth : AboveStack s.stackSp auth)
    (hT : TokenBurnCheckedSpec P s.cpiHandler K) (hprog : key s (tp + 8) = K)
    (hmax : s.readU64 (acct + 80) ≤ 10485760 ∧ s.readU64 (mint + 80) ≤ 10485760)
    (hP : MintLocal P s mint)
    (h : burnSigned tp acct mint auth amt dec ks bump s = .ok u s') :
    s'.stackSp = s.stackSp - 464 ∧ s'.cpiHandler = s.cpiHandler ∧ s.mem (mint + 132) = dec ∧
    Burnt s s' 0 s.stackSp acct mint auth amt := by
  unfold burnSigned setAcc authSigner storeU64 storeU8 storeU32 stackAlloc at h
  simp only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceMul, bind_assoc', UInt64.mul_zero] at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  simp only [rawStackAlloc, UInt64.reduceAdd, UInt64.reduceAnd, SvmStep.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  have hbN : (s.stackSp - 136).toNat + 136 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have hbR : (s.stackSp - 136).toNat + 4096 < 2 ^ 64 := by obtain ⟨h1, h2⟩ := htp; omega
  generalize hb : s.stackSp - 136 = b at *
  repeat
    first
    | (obtain ⟨_, _, h1, h⟩ := bind_ok h
       first
       | (simp only [rawStoreU64, rawStoreU8, rawStoreU32, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1)
       | (simp only [pure_apply, SvmStep.ok.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1))
  obtain ⟨t0, ht0, h⟩ : ∃ t0, t0 = _ ∧ cpiExec tp b 3 (b + 120) 10 (b + 104) t0 = .ok u s' := ⟨_, rfl, h⟩
  have T0sp : t0.stackSp = b := by subst ht0; rfl
  have T0h : t0.cpiHandler = s.cpiHandler := by subst ht0; rfl
  have T0m : ∀ x : UInt64, x.toNat < b.toNat ∨ b.toNat + 136 ≤ x.toNat → t0.mem x = s.mem x := by
    intro x hx; subst ht0
    simp (disch := frame_disch) only [m_w64_out, m_w8_out, m_w32_out]
    try rfl
  have T0a0 : t0.readU64 (b + 0) = acct := by
    subst ht0; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have T0a1 : t0.readU64 (b + 16) = mint := by
    subst ht0; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have T0a2 : t0.readU64 (b + 32) = auth := by
    subst ht0; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w64_off, rd_w8_off, rd_w32_off]
  have T0op : t0.mem (b + 120) = 15 := by
    subst ht0; simp (disch := frame_disch) only [m_w8_off, m_w64_off, mem_writeU8_self]
  have T0amt : t0.readU64 (b + 121) = amt := by
    subst ht0; simp (disch := frame_disch) only [readU64_writeU64_same, rd_w8_off]
  have T0dec : t0.mem (b + 129) = dec := by
    subst ht0; simp (disch := frame_disch) only [mem_writeU8_self]
  clear ht0
  simp only [UInt64.add_zero] at T0a0
  obtain ⟨p1, p2⟩ := htp; obtain ⟨c1, c2⟩ := hacct; obtain ⟨m1, m2⟩ := hmint; obtain ⟨a1, a2⟩ := hauth
  obtain ⟨t1, H1, Sp1, F1, D1, M1, I1⟩ := cpiExec_ok (Or.inr (Or.inr (Or.inl rfl))) (by rw [T0sp]; omega)
    (by rw [T0sp]; exact ⟨by omega, p2⟩) (by rw [T0sp]; omega)
    (by
      simp only [accsFrom, UInt64.reduceToNat, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
        forall_eq, UInt64.add_assoc, UInt64.reduceAdd, T0a0, T0a1, T0a2, T0sp]
      exact ⟨⟨by omega, c2⟩, ⟨by omega, m2⟩, ⟨by omega, a2⟩⟩) h
  rw [T0sp] at Sp1 F1 D1 M1 I1
  simp only [infosFrom, accsFrom, UInt64.reduceToNat, UInt64.add_assoc, UInt64.reduceAdd, T0a0, T0a1, T0a2] at D1
  have TS : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → t1.mem x = s.mem x := fun x hx =>
    (F1 x (Or.inr (by omega))).trans (T0m x (Or.inr (by omega)))
  have R0 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → t0.readU64 a = s.readU64 a :=
    fun a h1 h2 => rd_of h2 fun x _ _ => T0m x (Or.inr (by omega))
  have e80a : (acct + 80).toNat = acct.toNat + 80 := by lin
  have e80m : (mint + 80).toNat = mint.toNat + 80 := by lin
  have e8 : (tp + 8).toNat = tp.toNat + 8 := by lin
  have r80a := R0 (acct + 80) (by omega) (by omega)
  have r80m := R0 (mint + 80) (by omega) (by omega)
  have RS : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → t1.readU64 a = s.readU64 a :=
    fun a h1 h2 => rd_of h2 fun x _ _ => TS x (by omega)
  have em88 : (mint + 88).toNat = mint.toNat + 88 := by lin
  have hml : (s.readU64 (mint + 80)).toNat ≤ 10485760 := by
    have := UInt64.le_iff_toNat_le.mp hmax.2; simpa using this
  have hP1 : P (bytesAt t1.mem (mint + 88) (s.readU64 (mint + 80)).toNat) := by
    have := hP.move (t := t1) (RS (mint + 80) (by omega) (by omega)) (by omega) (fun x h1 h2 => TS x (by omega))
    unfold MintLocal at this; rwa [RS (mint + 80) (by omega) (by omega)] at this
  obtain ⟨dd, q1, ql, qi, qa, l1, l2, b1, b2, qw, fr⟩ := sysInvoke_burnCheckedX (s := t1)
    (by rw [H1, T0h]; exact hT) I1 D1.symm
    (by rw [← hprog]; exact key_of (p := tp + 8) (by omega) fun x a _ => TS x (by omega))
    (UInt64.le_refl _) (by rw [F1 _ (Or.inr (by lin)), T0op]) rfl
    (by simp only [infoAt]; rw [r80m]; exact hP1)
    (by simp only [infoAt]; rw [r80a, r80m]; exact hmax)
  simp only [infoAt, UInt64.add_assoc, UInt64.reduceAdd, tokBalance, tokAllowance] at dd q1 ql qi qa l1 l2 b1 b2 qw
  have e121 : (b + 121).toNat = b.toNat + 121 := by lin
  have e129 : (b + 129).toNat = b.toNat + 129 := by lin
  have T1amt : t1.readU64 (b + 121) = amt := by
    rw [← T0amt]; exact rd_of (by omega) fun x a _ => F1 x (Or.inr (by omega))
  have T1dec : t1.mem (b + 129) = dec := by rw [F1 _ (Or.inr (by omega)), T0dec]
  have BS : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 32 < 2 ^ 64 →
      bytesAt t1.mem a 32 = bytesAt s.mem a 32 := fun a h1 h2 => bytes_of h2 fun x _ _ => TS x (by omega)
  have e152 : (acct + 152).toNat = acct.toNat + 152 := by lin
  have e209 : (acct + 209).toNat = acct.toNat + 209 := by lin
  have e124 : (mint + 124).toNat = mint.toNat + 124 := by lin
  have e88 : (acct + 88).toNat = acct.toNat + 88 := by lin
  have em8 : (mint + 8).toNat = mint.toNat + 8 := by lin
  have em132 : (mint + 132).toNat = mint.toNat + 132 := by lin
  have em133 : (mint + 133).toNat = mint.toNat + 133 := by lin
  rw [T1amt] at qa l1 l2 b1 b2 qw
  rw [RS (acct + 152) (by omega) (by omega)] at l1 b1
  rw [RS (mint + 124) (by omega) (by omega)] at l2 b2
  rw [BS (acct + 88) (by omega) (by omega), BS (mint + 8) (by omega) (by omega)] at q1
  rw [r80m] at ql
  rw [TS (mint + 133) (by omega)] at qi
  rw [T1dec, TS (mint + 132) (by omega)] at dd
  obtain ⟨pU, pA, pD⟩ := burnPaths_congr TS ⟨c1, c2⟩ ⟨a1, a2⟩ amt
  obtain ⟨Q, -, hs'⟩ := invoke_ok I1
  refine ⟨?_, ?_, dd, q1, ql, qi, ?_, l1, l2, b1, b2, fun hu hdp => ?_, fun x hx hm => ?_⟩
  · rw [hs']; show t1.stackSp = _; rw [Sp1, ← hb]; apply UInt64.eq_of_toBitVec_eq; simp; bv_omega
  · rw [hs']; show t1.cpiHandler = _; rw [H1, T0h]
  · rcases qa with q | q
    · exact Or.inl (pU.mp q)
    · exact Or.inr (pA.mp q)
  · have := qw (fun q => hu (pU.mp q)) (pD.mpr hdp)
    rw [RS (acct + 209) (by omega) (by omega)] at this
    exact this
  · have hx' : s.stackSp.toNat ≤ x.toNat := hx.resolve_left (by simp)
    rw [fr x ?_]
    · exact TS x hx'
    · intro hb'
      apply hm
      simp only [BurnMay, infoAt, UInt64.add_assoc, UInt64.reduceAdd, tokBalance, tokDelegate,
        tokAllowance] at hb'
      exact hb'

/-! ## A buyback's accounts and what it does -/

/-- BuybackAndBurn's thirteen accounts, in order. -/
structure Buyback where
  keeper : Ptr
  cfg : Ptr
  gauth : Ptr
  bvault : Ptr
  pool : Ptr
  pauth : Ptr
  leanVault : Ptr
  solVault : Ptr
  leanMint : Ptr
  wsolMint : Ptr
  burn : Ptr
  tokenProg : Ptr
  tok22 : Ptr

/-- The buyback accounts the walk gives, from the first (the keeper). -/
def walkBuyback (s : SvmState) (keeper : Ptr) : Buyback :=
  let w := Spec.skipV s keeper
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, w 12⟩

/-- Where the thirteen accounts lie: above the stack, in order, each at least 10,336 bytes after the one before
(the LEAN mint, plus its data), below the end of memory; and the token accounts and the two mints at most 10 MiB
long.
What the loader's serialization gives for distinct accounts (`buybackLayout_of`). -/
structure BuybackLayout (s : SvmState) (b : Buyback) : Prop where
  above : s.stackSp.toNat ≤ b.keeper.toNat
  s1 : b.keeper.toNat + 10336 ≤ b.cfg.toNat
  s2 : b.cfg.toNat + 10336 ≤ b.gauth.toNat
  s3 : b.gauth.toNat + 10336 ≤ b.bvault.toNat
  s4 : b.bvault.toNat + 10336 ≤ b.pool.toNat
  s5 : b.pool.toNat + 10336 ≤ b.pauth.toNat
  s6 : b.pauth.toNat + 10336 ≤ b.leanVault.toNat
  s7 : b.leanVault.toNat + 10336 ≤ b.solVault.toNat
  s8 : b.solVault.toNat + 10336 ≤ b.leanMint.toNat
  s9 : b.leanMint.toNat + (s.readU64 (b.leanMint + 80)).toNat + 10336 ≤ b.wsolMint.toNat
  s10 : b.wsolMint.toNat + 10336 ≤ b.burn.toNat
  s11 : b.burn.toNat + 10336 ≤ b.tokenProg.toNat
  s12 : b.tokenProg.toNat + 10336 ≤ b.tok22.toNat
  top : b.tok22.toNat + 2 ^ 24 < 2 ^ 64
  lenBV : s.readU64 (b.bvault + 80) ≤ 10485760
  lenLV : s.readU64 (b.leanVault + 80) ≤ 10485760
  lenSV : s.readU64 (b.solVault + 80) ≤ 10485760
  lenBU : s.readU64 (b.burn + 80) ≤ 10485760
  lenLM : s.readU64 (b.leanMint + 80) ≤ 10485760
  lenW : (s.readU64 (b.wsolMint + 80)).toNat ≤ 10485760

/-- A buyback, seen from `s` (before), `mid` (after the two transfers, before the burn) and `s'` (after): the swap
of `solIn` wSOL for `out` LEAN on the pool's reserves (`B` wSOL, `A` LEAN, fee `lp`) is lean-amm's, at least
`minLean`; the buyback vault paid `solIn` to the pool's SOL vault (signed for Config's authority) and the pool's
LEAN vault paid `out` to the burn account (signed for the pool's authority), with what the token programs checked
of those two calls; if a paying account is native, lamports moved with the balance; in `mid` the burn account held
`out` more than it began with, and the burn took `out` from it there, the account being `Unowned` or Config's
authority being allowed to move `out` from it (`AuthOk`: its delegate with the allowance, or else its owner); so
the burn account ends as it began and the LEAN supply fell by `out`; the pool's reserves are the swap's and its
volume rose by `solIn`; Config's running totals rose by `solIn`, `out` and 1 and the time of the last buyback is
the clock's; nothing else above the stack changed but what the transfers and the burn may change. -/
structure BuybackDone (s s' : SvmState) (b : Buyback) (A B solIn minLean : UInt64) (lp : UInt16)
    (out nB nA : UInt64) (mid : SvmState) : Prop where
  step : SwapMath B A solIn minLean lp out nB nA
  solPaid : (s'.readU64 (b.bvault + 152)).toNat + solIn.toNat = (s.readU64 (b.bvault + 152)).toNat
  solGot : (s'.readU64 (b.solVault + 152)).toNat = (s.readU64 (b.solVault + 152)).toNat + solIn.toNat
  leanPaid : (s'.readU64 (b.leanVault + 152)).toNat + out.toNat = (s.readU64 (b.leanVault + 152)).toNat
  /-- What SPL Token checked of the SOL payment: both vaults are of the wSOL mint (9 decimals), and Config's
  authority may move `solIn` from the buyback vault. -/
  solChecked : XferChecked s b.bvault b.wsolMint b.solVault b.gauth solIn wsolDecimals
  /-- What Token-2022 checked of the LEAN payment: the LEAN vault and the burn account are of the LEAN mint, whose
  decimals are the pool's record of them. -/
  leanChecked : XferMint s b.leanVault b.leanMint b.burn (s.readU8 (b.pool + 88 + 9))
  lamportsSol : NativeAcct s.mem (b.bvault + 88) →
    (s'.readU64 (b.bvault + 72)).toNat + solIn.toNat = (s.readU64 (b.bvault + 72)).toNat ∧
    (s'.readU64 (b.solVault + 72)).toNat = (s.readU64 (b.solVault + 72)).toNat + solIn.toNat
  lamportsLean : NativeAcct s.mem (b.leanVault + 88) →
    (s'.readU64 (b.leanVault + 72)).toNat + out.toNat = (s.readU64 (b.leanVault + 72)).toNat ∧
    (s'.readU64 (b.burn + 72)).toNat = (s.readU64 (b.burn + 72)).toNat + out.toNat
  midHeld : (mid.readU64 (b.burn + 152)).toNat = (s.readU64 (b.burn + 152)).toNat + out.toNat
  burnAuth : Unowned mid.mem (b.burn + 88) ∨ AuthOk mid.mem (b.burn + 88) (b.gauth + 8) out
  burnNet : s'.readU64 (b.burn + 152) = s.readU64 (b.burn + 152)
  supply : (s'.readU64 (b.leanMint + 124)).toNat + out.toNat = (s.readU64 (b.leanMint + 124)).toNat
  resA : s'.readU64 (b.pool + 88 + 208) = nA
  resB : s'.readU64 (b.pool + 88 + 216) = nB
  /-- The statistics (each stopping at `2^64 - 1`). -/
  volume : s'.readU64 (b.pool + 88 + 360) = satAdd (s.readU64 (b.pool + 88 + 360)) solIn
  solSpent : s'.readU64 (b.cfg + 88 + 312) = satAdd (s.readU64 (b.cfg + 88 + 312)) solIn
  leanBurnt : s'.readU64 (b.cfg + 88 + 320) = satAdd (s.readU64 (b.cfg + 88 + 320)) out
  buybacks : s'.readU64 (b.cfg + 88 + 328) = satAdd (s.readU64 (b.cfg + 88 + 328)) 1
  last : s'.readU64 (b.cfg + 88 + 304) = s.unixTimestamp
  /-- There was no buyback before, or the last was at least Config's interval ago (by the clock). -/
  interval : s.readU64 (b.cfg + 88 + 304) = 0 ∨ (s.readU64 (b.cfg + 88 + 304) ≤ s.unixTimestamp ∧
    s.readU64 (b.cfg + 88 + 376) ≤ s.unixTimestamp - s.readU64 (b.cfg + 88 + 304))
  frame : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → ¬ MayAt s.mem b.bvault b.solVault x →
    ¬ MayAt s.mem b.leanVault b.burn x → ¬ BurnAt b.burn b.leanMint x →
    Outside x (b.pool + 88 + 208) → Outside x (b.pool + 88 + 216) → Outside x (b.pool + 88 + 360) →
    Outside x (b.cfg + 88 + 312) → Outside x (b.cfg + 88 + 320) → Outside x (b.cfg + 88 + 328) →
    Outside x (b.cfg + 88 + 304) → s'.mem x = s.mem x
  gauthSigner : ∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
    ¬ cs (bytesAt s.mem (b.gauth + 8) 32) →
    createProgramAddress [tagBytes tagAuth, bytesAt s.mem (b.cfg + 8) 32, ⟨#[s.readU8 (b.cfg + 88 + 10)]⟩] pid =
      some (bytesAt s.mem (b.gauth + 8) 32)
  pauthSigner : ∀ (cs : ByteArray → Prop) (pid : ByteArray), AgaveSigners s.cpiHandler cs pid →
    ¬ cs (bytesAt s.mem (b.pauth + 8) 32) →
    createProgramAddress [tagBytes tagAuth, bytesAt s.mem (b.pool + 8) 32, ⟨#[s.readU8 (b.pool + 88 + 8)]⟩] pid =
      some (bytesAt s.mem (b.pauth + 8) 32)
  /-- Only memory and the stack pointer changed, and one line was logged: the event `6 solIn out now 0`, with
  the clock's time. -/
  ends : Ends s s' (event 6 solIn out s.unixTimestamp 0)
  /-- The stack pointer went down, by at most 1416 bytes. -/
  stack : s.stackSp.toNat ≤ s'.stackSp.toNat + 1416 ∧ s'.stackSp.toNat ≤ s.stackSp.toNat

theorem Only.clock {s t : SvmState} (h : Only s t) : t.unixTimestamp = s.unixTimestamp := by
  obtain ⟨m, sp, rfl⟩ := h; rfl

set_option maxHeartbeats 80000000 in
theorem buybackFx_ok {b : Buyback} {A B solIn minLean : UInt64} {lp : UInt16} {s s' : SvmState} {u : Unit}
    {P : ByteArray → Prop}
    (hsp : 2048 ≤ s.stackSp.toNat) (hL : BuybackLayout s b)
    (hkT : key s (b.tokenProg + 8) = tokenProgramKey) (hk22 : key s (b.tok22 + 8) = token2022Key)
    (hT : TransferSpecAll s.cpiHandler tokenProgramKey)
    (hT22 : TransferSpec P s.cpiHandler token2022Key)
    (hB22 : TokenBurnCheckedSpec P s.cpiHandler token2022Key) (hP : MintLocal P s b.leanMint)
    (h : (swapStep B A solIn minLean lp >>= fun x => do
      let leanDec ← rawLoadU8 (b.pool + 88 + Launchpad.offDecA)
      let authBump ← rawLoadU8 (b.cfg + 88 + cAuthBump)
      tokenTransferCheckedSigned b.tokenProg b.bvault b.wsolMint b.solVault b.gauth solIn wsolDecimals tagAuth
        (b.cfg + 8) authBump
      let bump ← rawLoadU8 (b.pool + 88 + Launchpad.offBump)
      tokenTransferCheckedSigned b.tok22 b.leanVault b.leanMint b.burn b.pauth x.fst leanDec tagAuth (b.pool + 8) bump
      burnSigned b.tok22 b.burn b.leanMint b.gauth x.fst leanDec (b.cfg + 8) authBump
      storeU64 (b.pool + 88) Launchpad.offResA x.2.snd
      storeU64 (b.pool + 88) Launchpad.offResB x.2.fst
      addStat (b.pool + 88) offVolume solIn
      addStat (b.cfg + 88) cSolSpent solIn
      addStat (b.cfg + 88) cLeanBurnt x.fst
      addStat (b.cfg + 88) cBuybacks 1
      let now ← currentTime
      let last ← rawLoadU64 (b.cfg + 88 + cLastBuyback)
      let iv ← rawLoadU64 (b.cfg + 88 + cBuybackInterval)
      SolanaM.require (last == 0 || (now >= last && now - last >= iv)) (Err.custom 17)
      storeU64 (b.cfg + 88) cLastBuyback now
      log64 6 solIn x.fst now 0 : SolanaM Unit) s = .ok u s') :
    ∃ out nB nA mid, BuybackDone s s' b A B solIn minLean lp out nB nA mid := by
  have h0 := h
  obtain ⟨hab, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, htop, lbv, llv, lsv, lbu, llm, lW⟩ := hL
  have P88 : (b.pool + 88).toNat = b.pool.toNat + 88 := by lin
  have C88 : (b.cfg + 88).toNat = b.cfg.toNat + 88 := by lin
  have Pw : ∀ c : UInt64, c.toNat ≤ 400 → (b.pool + 88 + c).toNat = b.pool.toNat + 88 + c.toNat :=
    fun c hc => by rw [UInt64.toNat_add, P88]; omega
  have Cw : ∀ c : UInt64, c.toNat ≤ 400 → (b.cfg + 88 + c).toNat = b.cfg.toNat + 88 + c.toNat :=
    fun c hc => by rw [UInt64.toNat_add, C88]; omega
  have W8 := Pw 8 (by decide)
  have W9 := Pw 9 (by decide)
  have W208 := Pw 208 (by decide)
  have W216 := Pw 216 (by decide)
  have W360 := Pw 360 (by decide)
  have V10 := Cw 10 (by decide)
  have V304 := Cw 304 (by decide)
  have V312 := Cw 312 (by decide)
  have V320 := Cw 320 (by decide)
  have V328 := Cw 328 (by decide)
  simp only [UInt64.reduceToNat] at W8 W9 W208 W216 W360 V10 V304 V312 V320 V328
  have V10' : (b.cfg + 88 + cAuthBump).toNat = b.cfg.toNat + 88 + 10 := V10
  have W8' : (b.pool + 88 + Launchpad.offBump).toNat = b.pool.toNat + 88 + 8 := W8
  have W9' : (b.pool + 88 + Launchpad.offDecA).toNat = b.pool.toNat + 88 + 9 := W9
  have LM80 : (b.leanMint + 80).toNat = b.leanMint.toNat + 80 := by lin
  have LM88 : (b.leanMint + 88).toNat = b.leanMint.toNat + 88 := by lin
  have G8 : (b.gauth + 8).toNat = b.gauth.toNat + 8 := by lin
  have PA8 : (b.pauth + 8).toNat = b.pauth.toNat + 8 := by lin
  have P8 : (b.pool + 8).toNat = b.pool.toNat + 8 := by lin
  have C8 : (b.cfg + 8).toNat = b.cfg.toNat + 8 := by lin
  have TP8 : (b.tokenProg + 8).toNat = b.tokenProg.toNat + 8 := by lin
  have T228 : (b.tok22 + 8).toNat = b.tok22.toNat + 8 := by lin
  have lmlen := (s.readU64 (b.leanMint + 80)).toNat_lt
  have llmN : (s.readU64 (b.leanMint + 80)).toNat ≤ 10485760 := by
    have := UInt64.le_iff_toNat_le.mp llm; simpa using this
  have hs1 : b.bvault.toNat + 217 < 2 ^ 64 := by omega
  have hd1 : b.solVault.toNat + 160 < 2 ^ 64 := by omega
  have hs2 : b.leanVault.toNat + 217 < 2 ^ 64 := by omega
  have hd2 : b.burn.toNat + 160 < 2 ^ 64 := by omega
  -- the swap
  obtain ⟨⟨out, nB, nA⟩, s4, h4, k4⟩ := bind_ok h
  have W1 : Hold _ := LaunchpadProofs.swapStep_ok _ _ _ _ _ _ _ _ _ _ (by omega) h4
  obtain ⟨O4, l4'⟩ := swapStep_stack (by omega) h4
  have q4 := O4.2.1
  have hh4 : s4.cpiHandler = s.cpiHandler := O4.1.handler
  have ck4 : s4.unixTimestamp = s.unixTimestamp := O4.1.clock
  have fr4 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s4.mem x = s.mem x := O4.2.2
  have abs0 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ b.tok22.toNat → AboveStack s.stackSp a :=
    fun a h1 h2 => ⟨by omega, by omega⟩
  dsimp only at k4
  obtain ⟨_, _, h5, k5⟩ := bind_ok k4
  simp only [rawLoadU8_apply, SvmStep.ok.injEq] at h5; obtain ⟨rfl, rfl⟩ := h5
  obtain ⟨_, _, h6, k6⟩ := bind_ok k5
  simp only [rawLoadU8_apply, SvmStep.ok.injEq] at h6; obtain ⟨rfl, rfl⟩ := h6
  obtain ⟨_, t1, h7, k7⟩ := bind_ok k6
  have ab4 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ b.tok22.toNat →
      AboveStack s4.stackSp a := fun a h1 h2 => ⟨by omega, by omega⟩
  -- the buyback vault's wSOL to the SOL vault, signed for Config's authority
  obtain ⟨X1, C1, D1⟩ := xfer_signed (P := fun _ => True) (by omega) (ab4 _ (by omega) (by omega))
    (ab4 _ (by omega) (by omega)) (ab4 _ (by omega) (by omega)) (ab4 _ (by omega) (by omega))
    (ab4 _ (by omega) (by omega)) (ab4 _ (by omega) (by omega)) (hh4 ▸ hT)
    (by rw [key_of (by omega) (fun x h1 h2 => O4.2.2 x (by omega))]; exact hkT)
    (fun e => by have := congrArg UInt64.toNat e; omega)
    ⟨by have := (show (b.bvault + 80).toNat = b.bvault.toNat + 80 by lin); rw [O4.rd (by omega) (by omega)]; exact lbv, by have := (show (b.solVault + 80).toNat = b.solVault.toNat + 80 by lin); rw [O4.rd (by omega) (by omega)]; exact lsv⟩
    (by have := (show (b.wsolMint + 80).toNat = b.wsolMint.toNat + 80 by lin); rw [O4.rd (by omega) (by omega)]; exact lW) trivial h7
  have q5 := X1.1
  have q6 := X1.2.1
  have hh1 : t1.cpiHandler = s.cpiHandler := X1.2.2.1.trans hh4
  have ck1 : t1.unixTimestamp = s.unixTimestamp := (kc_transferSigned _ _ _ _ _ _ _ _ _ _ _ _ _ h7).1.trans ck4
  have m1 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → Clear x 1 b.bvault b.solVault → t1.mem x = s.mem x :=
    fun x h0 hc => (X1.mem1 (by omega) hc hs1 hd1).trans (fr4 x h0)
  have lenM1 : t1.readU64 (b.leanMint + 80) = s.readU64 (b.leanMint + 80) :=
    rd_of (by omega) (fun x h1 h2 => m1 x (by omega) (by clr))
  have hP1 : MintLocal P t1 b.leanMint := hP.move lenM1 (by omega) (fun x h1 h2 => m1 x (by omega) (by clr))
  obtain ⟨_, _, h8, k8⟩ := bind_ok k7
  simp only [rawLoadU8_apply, SvmStep.ok.injEq] at h8; obtain ⟨rfl, rfl⟩ := h8
  obtain ⟨_, t2, h9, k9⟩ := bind_ok k8
  have ab1 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ b.tok22.toNat →
      AboveStack t1.stackSp a := fun a h1 h2 => ⟨by omega, by omega⟩
  -- the pool's LEAN vault to the burn account, signed for the pool's authority
  obtain ⟨X2, C2, D2⟩ := xfer_signed (P := P) (K := token2022Key) (by omega) (ab1 _ (by omega) (by omega))
    (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega))
    (ab1 _ (by omega) (by omega)) (ab1 _ (by omega) (by omega)) (hh1 ▸ hT22)
    (by rw [key_of (by omega) (fun x h1 h2 => m1 x (by omega) (by clr))]; exact hk22)
    (fun e => by have := congrArg UInt64.toNat e; omega)
    ⟨by have := (show (b.leanVault + 80).toNat = b.leanVault.toNat + 80 by lin); rw [rd_of (by omega) (fun x h1 h2 => m1 x (by omega) (by clr))]; exact llv,
     by have := (show (b.burn + 80).toNat = b.burn.toNat + 80 by lin); rw [rd_of (by omega) (fun x h1 h2 => m1 x (by omega) (by clr))]; exact lbu⟩
    (by rw [lenM1]; exact llmN) hP1 h9
  have q7 := X2.1
  have q8 := X2.2.1
  have hh2 : t2.cpiHandler = s.cpiHandler := X2.2.2.1.trans hh1
  have ck2 : t2.unixTimestamp = s.unixTimestamp := (kc_transferSigned _ _ _ _ _ _ _ _ _ _ _ _ _ h9).1.trans ck1
  have m2 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → Clear x 1 b.bvault b.solVault →
      Clear x 1 b.leanVault b.burn → t2.mem x = s.mem x :=
    fun x h0 c1 c2 => (X2.mem1 (by omega) c2 hs2 hd2).trans (m1 x h0 c1)
  have lenM2 : t2.readU64 (b.leanMint + 80) = s.readU64 (b.leanMint + 80) :=
    rd_of (by omega) (fun x h1 h2 => m2 x (by omega) (by clr) (by clr))
  have hP2 : MintLocal P t2 b.leanMint :=
    hP.move lenM2 (by omega) (fun x h1 h2 => m2 x (by omega) (by clr) (by clr))
  obtain ⟨_, t3, h10, k10⟩ := bind_ok k9
  have ab2 : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → a.toNat ≤ b.tok22.toNat →
      AboveStack t2.stackSp a := fun a h1 h2 => ⟨by omega, by omega⟩
  -- the burn, signed for Config's authority
  obtain ⟨Sp3, H3, -, Bt⟩ := burnSigned_ok (P := P) (K := token2022Key) (by omega)
    (ab2 _ (by omega) (by omega)) (ab2 _ (by omega) (by omega)) (ab2 _ (by omega) (by omega))
    (ab2 _ (by omega) (by omega)) (hh2 ▸ hB22)
    (by rw [key_of (by omega) (fun x h1 h2 => m2 x (by omega) (by clr) (by clr))]; exact hk22)
    ⟨by have := (show (b.burn + 80).toNat = b.burn.toNat + 80 by lin); rw [rd_of (by omega) (fun x h1 h2 => m2 x (by omega) (by clr) (by clr))]; exact lbu,
     by rw [lenM2]; exact llm⟩ hP2 h10
  obtain ⟨-, -, -, bauth, -, ble2, bb1, bb2, -, bfr⟩ := Bt
  have ck3 : t3.unixTimestamp = s.unixTimestamp := (kc_burnSigned _ _ _ _ _ _ _ _ _ _ _ h10).1.trans ck2
  have hh3 : t3.cpiHandler = s.cpiHandler := H3.trans hh2
  have q3 : t3.stackSp.toNat + 464 = t2.stackSp.toNat := by
    rw [Sp3, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have m3 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → Clear x 1 b.bvault b.solVault →
      Clear x 1 b.leanVault b.burn → ¬ BurnAt b.burn b.leanMint x → t3.mem x = s.mem x :=
    fun x h0 c1 c2 n => (bfr x (Or.inr (by omega)) n).trans (m2 x h0 c1 c2)
  -- the record updates
  obtain ⟨T208, T216, T360, T312, T320, T328, T304, Tiv, Th, Tl, Tsp, Tf⟩ :=
    buybackTail_ok (c := b.cfg + 88) (d := b.pool + 88) (t := t3) (by omega) (by omega) (by omega) (by omega) k10
  have far : ∀ a : UInt64, b.cfg.toNat + 88 ≤ a.toNat → a.toNat + 8 ≤ b.cfg.toNat + 488 →
      t3.readU64 a = s.readU64 a := fun a h1 h2 => rd_of (by omega) (fun x h3 h4 =>
        m3 x (by omega) (by clr) (by clr) (by unfold BurnAt LaunchpadProofs.In; lin))
  have farP : ∀ a : UInt64, b.pool.toNat + 88 ≤ a.toNat → a.toNat + 8 ≤ b.pool.toNat + 488 →
      t3.readU64 a = s.readU64 a := fun a h1 h2 => rd_of (by omega) (fun x h3 h4 =>
        m3 x (by omega) (by clr) (by clr) (by unfold BurnAt LaunchpadProofs.In; lin))
  have tl : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 →
      (a.toNat + 8 ≤ b.pool.toNat + 88 ∨ b.pool.toNat + 488 ≤ a.toNat) →
      (a.toNat + 8 ≤ b.cfg.toNat + 88 ∨ b.cfg.toNat + 488 ≤ a.toNat) → s'.readU64 a = t3.readU64 a :=
    fun a h0 h1 h2 h3 => rd_of h1 (fun x hx1 hx2 => Tf x (by omega) (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega))
      (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega)) (outside_of (by omega) (by omega)))
  -- words through the burn, the second call, the first call, the swap
  have f3 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 →
      (a.toNat + 8 ≤ b.burn.toNat + 152 ∨ b.burn.toNat + 217 ≤ a.toNat) →
      (a.toNat + 8 ≤ b.leanMint.toNat + 124 ∨ b.leanMint.toNat + 132 ≤ a.toNat) → t3.readU64 a = t2.readU64 a :=
    fun a h0 h1 h2 h3 => rd_of h1 (fun x hx1 hx2 =>
      bfr x (Or.inr (by omega)) (by unfold BurnAt LaunchpadProofs.In; lin))
  have f2 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → Clear a 8 b.leanVault b.burn →
      t2.readU64 a = t1.readU64 a := fun a h0 ha hc => X2.rd (by omega) hc ha hs2 hd2
  have f1 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → Clear a 8 b.bvault b.solVault →
      t1.readU64 a = s4.readU64 a := fun a h0 ha hc => X1.rd (by omega) hc ha hs1 hd1
  have f0 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → s4.readU64 a = s.readU64 a :=
    fun a h0 h1 => O4.rd h0 h1
  have w2 : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → Clear a 8 b.bvault b.solVault →
      Clear a 8 b.leanVault b.burn → t2.readU64 a = s.readU64 a := fun a h0 ha c1 c2 => by
    rw [f2 a h0 ha c2, f1 a h0 ha c1, f0 a h0 ha]
  -- what the calls' paths read, in `s4` and in `s`
  obtain ⟨pAB, -, pNB⟩ := paths_congr fr4 (abs0 b.bvault (by omega) (by omega)) (abs0 b.gauth (by omega) (by omega))
    solIn
  obtain ⟨-, -, pNL⟩ := paths_congr fr4 (abs0 b.leanVault (by omega) (by omega))
    (abs0 b.leanVault (by omega) (by omega)) 0
  obtain ⟨N1, M1⟩ := X1.native (src' := b.leanVault) (by simp only [tokNative]; lin) (by simp only [tokNative]; clr)
    (by simp only [tokNative]; lin) hs1 hd1
  have dec4 : s4.readU8 (b.pool + 88 + Launchpad.offDecA) = s.readU8 (b.pool + 88 + 9) := O4.rd8 (by omega)
  obtain ⟨CM1, CA1⟩ := C1
  obtain ⟨CM2, -⟩ := C2
  obtain ⟨-, -, -, x1s, x1d, x1n, -, x1f⟩ := X1
  obtain ⟨-, -, -, x2s, x2d, x2n, -, x2f⟩ := X2
  refine ⟨out, nB, nA, t2, {
    step := W1, resA := T208, resB := T216, burnAuth := bauth,
    solPaid := ?_, solGot := ?_, leanPaid := ?_, solChecked := ?_, leanChecked := ?_, lamportsSol := ?_,
    lamportsLean := ?_, midHeld := ?_, burnNet := ?_, supply := ?_,
    volume := ?_, solSpent := ?_, leanBurnt := ?_, buybacks := ?_, last := ?_, interval := ?_, frame := ?_,
    gauthSigner := ?_, pauthSigner := ?_,
    ends := Logs.ends' (by logs_one) h0 (ck3 ▸ Tl), stack := ⟨by omega, by omega⟩ }⟩
  · have := (show (b.bvault + 152).toNat = b.bvault.toNat + 152 by lin)
    rw [tl (b.bvault + 152) (by omega) (by omega) (by omega) (by omega), f3 (b.bvault + 152) (by omega) (by omega) (by omega) (by omega),
      f2 (b.bvault + 152) (by omega) (by omega) (by clr), ← f0 (b.bvault + 152) (by omega) (by omega)]; exact x1s
  · have := (show (b.solVault + 152).toNat = b.solVault.toNat + 152 by lin)
    rw [tl (b.solVault + 152) (by omega) (by omega) (by omega) (by omega), f3 (b.solVault + 152) (by omega) (by omega) (by omega) (by omega),
      f2 (b.solVault + 152) (by omega) (by omega) (by clr), x1d, f0 (b.solVault + 152) (by omega) (by omega)]
  · have := (show (b.leanVault + 152).toNat = b.leanVault.toNat + 152 by lin)
    rw [tl (b.leanVault + 152) (by omega) (by omega) (by omega) (by omega), f3 (b.leanVault + 152) (by omega) (by omega) (by omega) (by omega),
      ← f0 (b.leanVault + 152) (by omega) (by omega), ← f1 (b.leanVault + 152) (by omega) (by omega) (by clr)]
    exact x2s
  · refine ⟨CM1.back (fun x hx => fr4 x ?_) (by omega) (by omega) (by omega), pAB.mp CA1⟩
    unfold LaunchpadProofs.In at hx; simp only [UInt64.toNat_add, UInt64.reduceToNat] at hx; omega
  · rw [← dec4]
    refine CM2.back (fun x hx => ?_) (by omega) (by omega) (by omega)
    unfold LaunchpadProofs.In at hx; simp only [UInt64.toNat_add, UInt64.reduceToNat] at hx
    exact m1 x (by omega) (by clr)
  · intro hn
    obtain ⟨a1, a2⟩ := x1n (pNB.mpr hn)
    refine ⟨?_, ?_⟩
    · have := (show (b.bvault + 72).toNat = b.bvault.toNat + 72 by lin)
      rw [tl (b.bvault + 72) (by omega) (by omega) (by omega) (by omega), f3 (b.bvault + 72) (by omega) (by omega) (by omega) (by omega),
        f2 (b.bvault + 72) (by omega) (by omega) (by clr), ← f0 (b.bvault + 72) (by omega) (by omega)]; exact a1
    · have := (show (b.solVault + 72).toNat = b.solVault.toNat + 72 by lin)
      rw [tl (b.solVault + 72) (by omega) (by omega) (by omega) (by omega), f3 (b.solVault + 72) (by omega) (by omega) (by omega) (by omega),
        f2 (b.solVault + 72) (by omega) (by omega) (by clr), a2, f0 (b.solVault + 72) (by omega) (by omega)]
  · intro hn
    obtain ⟨a1, a2⟩ := x2n (N1.mpr (pNL.mpr hn))
    refine ⟨?_, ?_⟩
    · have := (show (b.leanVault + 72).toNat = b.leanVault.toNat + 72 by lin)
      rw [tl (b.leanVault + 72) (by omega) (by omega) (by omega) (by omega), f3 (b.leanVault + 72) (by omega) (by omega) (by omega) (by omega),
        ← f0 (b.leanVault + 72) (by omega) (by omega), ← f1 (b.leanVault + 72) (by omega) (by omega) (by clr)]
      exact a1
    · have := (show (b.burn + 72).toNat = b.burn.toNat + 72 by lin)
      rw [tl (b.burn + 72) (by omega) (by omega) (by omega) (by omega), f3 (b.burn + 72) (by omega) (by omega) (by omega) (by omega), a2,
        f1 (b.burn + 72) (by omega) (by omega) (by clr), f0 (b.burn + 72) (by omega) (by omega)]
  · have := (show (b.burn + 152).toNat = b.burn.toNat + 152 by lin)
    rw [x2d, f1 (b.burn + 152) (by omega) (by omega) (by clr), f0 (b.burn + 152) (by omega) (by omega)]
  · have := (show (b.burn + 152).toNat = b.burn.toNat + 152 by lin)
    rw [tl (b.burn + 152) (by omega) (by omega) (by omega) (by omega)]
    apply UInt64.toNat_inj.mp
    rw [bb1, x2d, f1 (b.burn + 152) (by omega) (by omega) (by clr), f0 (b.burn + 152) (by omega) (by omega)]
    omega
  · have := (show (b.leanMint + 124).toNat = b.leanMint.toNat + 124 by lin)
    rw [tl (b.leanMint + 124) (by omega) (by omega) (by omega) (by omega)]
    rw [w2 (b.leanMint + 124) (by omega) (by omega) (by clr) (by clr)] at bb2 ble2
    omega
  · rw [T360, farP _ (by omega) (by omega)]
  · rw [T312, far _ (by omega) (by omega)]
  · rw [T320, far _ (by omega) (by omega)]
  · rw [T328, far _ (by omega) (by omega)]
  · rw [T304, ck3]
  · rw [far (b.cfg + 88 + 304) (by omega) (by omega), far (b.cfg + 88 + 376) (by have := Cw 376 (by decide); simp only [UInt64.reduceToNat] at this; omega) (by have := Cw 376 (by decide); simp only [UInt64.reduceToNat] at this; omega), ck3] at Tiv
    exact Tiv
  · intro x hx n1 n2 n3 o6 o7 o8 o9 o10 o11 o12
    rw [Tf x (by omega) o6 o7 o8 o9 o10 o11 o12, bfr x (Or.inr (by omega)) n3]
    have n1' : ¬ MayAt s4.mem b.bvault b.solVault x := by
      rwa [mayAt_congr fr4 (abs0 b.bvault (by omega) (by omega)) x]
    have n2' : ¬ MayAt t1.mem b.leanVault b.burn x := by
      rw [M1 b.burn, mayAt_congr fr4 (abs0 b.leanVault (by omega) (by omega)) x]; exact n2
    rw [x2f x (by omega) n2', x1f x (by omega) n1', fr4 x hx]
  · intro cs pid hA hn
    have bG : bytesAt s4.mem (b.gauth + 8) 32 = bytesAt s.mem (b.gauth + 8) 32 :=
      bytes_of (by omega) (fun x h1 h2 => O4.2.2 x (by omega))
    have bC : bytesAt s4.mem (b.cfg + 8) 32 = bytesAt s.mem (b.cfg + 8) 32 :=
      bytes_of (by omega) (fun x h1 h2 => O4.2.2 x (by omega))
    have := D1 cs pid (hh4 ▸ hA) (by rw [bG]; exact hn)
    rwa [bG, bC, O4.rd8 (by omega)] at this
  · intro cs pid hA hn
    have bA : bytesAt t1.mem (b.pauth + 8) 32 = bytesAt s.mem (b.pauth + 8) 32 :=
      bytes_of (by omega) (fun x h1 h2 => m1 x (by omega) (by clr))
    have bP : bytesAt t1.mem (b.pool + 8) 32 = bytesAt s.mem (b.pool + 8) 32 :=
      bytes_of (by omega) (fun x h1 h2 => m1 x (by omega) (by clr))
    have := D2 cs pid (hh1 ▸ hA) (by rw [bA]; exact hn)
    rwa [bA, bP, show t1.readU8 (b.pool + 88 + Launchpad.offBump) = s.readU8 (b.pool + 88 + 8) from
      m1 (b.pool + 88 + 8) (by omega) (by clr)] at this

/-- The SOL a buyback spends: the amount asked, at most what the buyback vault holds and at most Config's cap. -/
def buyIn (maxIn held cap : UInt64) : UInt64 :=
  let x := if maxIn ≤ held then maxIn else held
  if x ≤ cap then x else cap

/-- What BuybackAndBurn checks of its thirteen accounts: none a duplicate; the keeper signed and is Config's
keeper; Config is writable and this program's; SPL Token and Token-2022 are what they must be; Config's
authority, buyback vault, LEAN pool, LEAN mint and burn account are the ones Config records; the pool is this
program's and writable, and its authority, two vaults and two mints are the ones it records. -/
structure BuybackOk (s : SvmState) (progId : Ptr) (b : Buyback) : Prop where
  nonDup : ∀ a ∈ [b.keeper, b.cfg, b.gauth, b.bvault, b.pool, b.pauth, b.leanVault, b.solVault, b.leanMint,
    b.wsolMint, b.burn, b.tokenProg, b.tok22], s.readU8 a = 0xFF
  signed : s.readU8 (b.keeper + 1) ≠ 0
  cfgWritable : s.readU8 (b.cfg + 2) ≠ 0
  cfgOk : ConfigOk s b.cfg progId
  keeperRec : key s (b.cfg + 88 + 48) = key s (b.keeper + 8)
  tokenProg : key s (b.tokenProg + 8) = tokenProgramKey
  tok22 : key s (b.tok22 + 8) = token2022Key
  authRec : key s (b.cfg + 88 + 240) = key s (b.gauth + 8)
  vaultRec : key s (b.cfg + 88 + 176) = key s (b.bvault + 8)
  poolRec : key s (b.cfg + 88 + 144) = key s (b.pool + 8)
  mintRec : key s (b.cfg + 88 + 112) = key s (b.leanMint + 8)
  burnRec : key s (b.cfg + 88 + 208) = key s (b.burn + 8)
  poolOk : PoolOk s b.pool progId
  pauthRec : key s (b.pool + 88 + 176) = key s (b.pauth + 8)
  leanVaultRec : key s (b.pool + 88 + 80) = key s (b.leanVault + 8)
  solVaultRec : key s (b.pool + 88 + 112) = key s (b.solVault + 8)
  leanMintRec : key s (b.pool + 88 + 16) = key s (b.leanMint + 8)
  wsolMintRec : key s (b.pool + 88 + 48) = key s (b.wsolMint + 8)
  wsolMint : key s (b.wsolMint + 8) = wsolKey
  amm : s.readU8 (b.pool + 88 + 257) = phaseAmm

set_option maxHeartbeats 16000000 in
/-- BuybackAndBurn: the most SOL to spend at byte 1, the least LEAN to take at byte 9; the checks `BuybackOk`;
the SOL spent `buyIn` (the amount asked, at most the buyback vault's balance and Config's cap) is more than 0;
and the buyback is `BuybackDone`, on the pool's reserves and fee as they were. Token-2022 is assumed to behave
as specified for the LEAN mint, with `P`. -/
theorem buybackAndBurn_ok {a0 progId ixPtr ixLen : Ptr} {s s' : SvmState} {u : Unit}
    {P : ByteArray → Prop}
    (hsp : 2048 ≤ s.stackSp.toNat)
    (hL : (∀ a ∈ [(walkBuyback s a0).keeper, (walkBuyback s a0).cfg, (walkBuyback s a0).gauth, (walkBuyback s a0).bvault, (walkBuyback s a0).pool, (walkBuyback s a0).pauth, (walkBuyback s a0).leanVault, (walkBuyback s a0).solVault, (walkBuyback s a0).leanMint, (walkBuyback s a0).wsolMint, (walkBuyback s a0).burn, (walkBuyback s a0).tokenProg, (walkBuyback s a0).tok22], s.readU8 a = 0xFF) → BuybackLayout s (walkBuyback s a0))
    (hT : TransferSpecAll s.cpiHandler tokenProgramKey)
    (hT22 : TransferSpec P s.cpiHandler token2022Key)
    (hB22 : TokenBurnCheckedSpec P s.cpiHandler token2022Key) (hP : MintLocal P s (walkBuyback s a0).leanMint)
    (h : Launchpad.buybackAndBurn a0 progId ixPtr ixLen s = .ok u s') :
    17 ≤ ixLen ∧ BuybackOk s progId (walkBuyback s a0) ∧
    0 < buyIn (s.readU64 (ixPtr + 1)) (s.readU64 ((walkBuyback s a0).bvault + 88 + 64))
      (s.readU64 ((walkBuyback s a0).cfg + 88 + 296)) ∧
    ∃ out nB nA mid, BuybackDone s s' (walkBuyback s a0)
      (s.readU64 ((walkBuyback s a0).pool + 88 + 208)) (s.readU64 ((walkBuyback s a0).pool + 88 + 216))
      (buyIn (s.readU64 (ixPtr + 1)) (s.readU64 ((walkBuyback s a0).bvault + 88 + 64))
        (s.readU64 ((walkBuyback s a0).cfg + 88 + 296)))
      (s.readU64 (ixPtr + 9)) (s.readU16 ((walkBuyback s a0).pool + 88 + 12)) out nB nA mid := by
  unfold Launchpad.buybackAndBurn tokenAmount nextDistinct AccountView.requireNonDup Launchpad.checkPool checkConfig
    checkTokenProg checkToken2022 requireInConfig requireRecorded checkWsolMint isWsol keyIs AccountView.isWritable
    AccountView.isSigner AccountView.ownerPtr AccountView.dataLen AccountView.dataPtr AccountView.keyPtr loadU64
    loadU8 loadU16 at h
  run_simp at h
  simp only [ite_err_ok, SvmStep.ok.injEq, ABI.nonDupMarker, UInt64.add_zero, Bool.and_eq_true, beq_iff_eq] at h
  have ew : walkBuyback s a0 = ⟨a0, Spec.nextAcc s a0, Spec.nextAcc s (Spec.nextAcc s a0),
      Spec.skipV s a0 3, Spec.skipV s a0 4, Spec.skipV s a0 5, Spec.skipV s a0 6, Spec.skipV s a0 7,
      Spec.skipV s a0 8, Spec.skipV s a0 9, Spec.skipV s a0 10, Spec.skipV s a0 11, Spec.skipV s a0 12⟩ := rfl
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
  have ew' : walkBuyback s a0 = ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := by
    rw [ew]; subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12; rfl
  clear ew
  rw [ew'] at hL hP ⊢
  rw [show (if (if s.readU64 (ixPtr + 1) ≤ s.readU64 (a3 + 88 + 64) then s.readU64 (ixPtr + 1)
        else s.readU64 (a3 + 88 + 64)) ≤ s.readU64 (a1 + 88 + cMaxBuyback) then
      (if s.readU64 (ixPtr + 1) ≤ s.readU64 (a3 + 88 + 64) then s.readU64 (ixPtr + 1)
        else s.readU64 (a3 + 88 + 64)) else s.readU64 (a1 + 88 + cMaxBuyback)) =
      buyIn (s.readU64 (ixPtr + 1)) (s.readU64 (a3 + 88 + 64)) (s.readU64 (a1 + 88 + cMaxBuyback)) from rfl] at h
  obtain ⟨hlen, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, sg, cw, co, cl, cm, ck, cT, c22, rA, rB, rP,
    rL, rU, pw, po, pl, pm, qA, qL, qS, qM, qW, wm, ph, hpos, h⟩ := h
  have hwm : key s (a9 + 8) = wsolKey := by
    obtain ⟨⟨⟨w0, w1⟩, w2⟩, w3⟩ := wm
    simp only [key, wsolKey, w0, w1, w2, w3]
  obtain ⟨⟨⟨k0, k1⟩, k2⟩, k3⟩ := cT
  obtain ⟨⟨⟨j0, j1⟩, j2⟩, j3⟩ := c22
  have hkT : key s (a11 + 8) = tokenProgramKey := by simp only [key, tokenProgramKey, k0, k1, k2, k3]
  have hk22 : key s (a12 + 8) = token2022Key := by simp only [key, token2022Key, j0, j1, j2, j3]
  have nd : ∀ a ∈ [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12], s.readU8 a = 0xFF := by
    intro a ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact n0 | exact n1 | exact n2 | exact n3 | exact n4 | exact n5 | exact n6 | exact n7 | exact n8 | exact n9 | exact n10 | exact n11 | exact n12
  refine ⟨hlen, ⟨nd, sg, cw, ⟨co, cl, cm⟩, ck, hkT, hk22, rA, rB, rP, rL, rU, ⟨⟨po, pl, pm⟩, pw⟩, qA, qL, qS, qM,
    qW, hwm, by show s.mem _ = _; simpa [offPhase] using ph⟩, hpos, ?_⟩
  exact buybackFx_ok (b := ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩) (by omega) (hL nd) hkT hk22 hT
    hT22 hB22 hP h

/-- `BuybackLayout` of the walk from the input's first account, from the thirteen being no duplicates alone. -/
theorem buybackLayout_nd {s : SvmState} (hP' : Spec.InputLaidOut s) (hsp : s.stackSp = 0x200001000)
    (hn' : (nAcc s).toNat = 13)
    (nd : ∀ a ∈ [(walkBuyback s 0x400000008).keeper, (walkBuyback s 0x400000008).cfg, (walkBuyback s 0x400000008).gauth, (walkBuyback s 0x400000008).bvault, (walkBuyback s 0x400000008).pool, (walkBuyback s 0x400000008).pauth, (walkBuyback s 0x400000008).leanVault, (walkBuyback s 0x400000008).solVault, (walkBuyback s 0x400000008).leanMint, (walkBuyback s 0x400000008).wsolMint, (walkBuyback s 0x400000008).burn, (walkBuyback s 0x400000008).tokenProg, (walkBuyback s 0x400000008).tok22], s.readU8 a = 0xFF) :
    BuybackLayout s (walkBuyback s 0x400000008) := by
  simp only [walkBuyback, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at nd
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ := nd
  have g := fun i (hi : i < 12) (hd : s.readU8 (acc s i) = 0xFF) =>
    acc_spaced hP' (i := i) (j := i + 1) (by omega) (by omega) hd
  have r0 := acc_inRegion hP' (k := 0) (by omega)
  have r12 := acc_inRegion hP' (k := 12) (by omega)
  have len := fun k (hk : k < 13) (hd : s.readU8 (acc s k) = 0xFF) =>
    (hP'.2 k (by unfold nAcc at hn'; omega)).2 (by unfold nAcc at hn'; omega) hd
  have gap := (acc_next hP' (k := 8) (by omega)).2 d8
  unfold Spec.InRegion at r0 r12
  exact ⟨by rw [hsp]; simp; exact Nat.le_trans (by decide) r0.1, g 0 (by omega) d0, g 1 (by omega) d1,
    g 2 (by omega) d2, g 3 (by omega) d3, g 4 (by omega) d4, g 5 (by omega) d5, g 6 (by omega) d6,
    g 7 (by omega) d7, gap, g 9 (by omega) d9, g 10 (by omega) d10, g 11 (by omega) d11, r12.2,
    UInt64.le_iff_toNat_le.mpr (by have := len 3 (by omega) d3; simp only [UInt64.reduceToNat]; exact this),
    UInt64.le_iff_toNat_le.mpr (by have := len 6 (by omega) d6; simp only [UInt64.reduceToNat]; exact this),
    UInt64.le_iff_toNat_le.mpr (by have := len 7 (by omega) d7; simp only [UInt64.reduceToNat]; exact this),
    UInt64.le_iff_toNat_le.mpr (by have := len 10 (by omega) d10; simp only [UInt64.reduceToNat]; exact this),
    UInt64.le_iff_toNat_le.mpr (by have := len 8 (by omega) d8; simp only [UInt64.reduceToNat]; exact this),
    len 9 (by omega) d9⟩

/-- The entrypoint: every successful run whose instruction is BuybackAndBurn (byte 14), on an input the runtime
laid out, from the loader's stack, with SPL Token behaving as specified and Token-2022 as specified for the LEAN
mint (account 8) with `P`. -/
theorem entrypoint_buybackAndBurn {s s' : SvmState} {u : Unit} {P : ByteArray → Prop}
    (h : Launchpad.entrypoint 0x400000000 s = .ok u s') (hop : opOf s = 14)
    (hP : Spec.InputLaidOut s) (hsp : s.stackSp = 0x200001000)
    (hT : TransferSpecAll s.cpiHandler tokenProgramKey)
    (hT22 : TransferSpec P s.cpiHandler token2022Key)
    (hB22 : TokenBurnCheckedSpec P s.cpiHandler token2022Key) (hPm : MintLocal P s (acc s 8)) :
    nAcc s = 13 ∧ 17 ≤ s.readU64 (ixAt s) ∧ BuybackOk s (progIdOf s) (walkBuyback s 0x400000008) ∧
    0 < buyIn (s.readU64 (ixAt s + 8 + 1)) (s.readU64 (acc s 3 + 88 + 64)) (s.readU64 (acc s 1 + 88 + 296)) ∧
    ∃ out nB nA mid, BuybackDone s s' (walkBuyback s 0x400000008)
      (s.readU64 (acc s 4 + 88 + 208)) (s.readU64 (acc s 4 + 88 + 216))
      (buyIn (s.readU64 (ixAt s + 8 + 1)) (s.readU64 (acc s 3 + 88 + 64)) (s.readU64 (acc s 1 + 88 + 296)))
      (s.readU64 (ixAt s + 8 + 9)) (s.readU16 (acc s 4 + 88 + 12)) out nB nA mid := by
  have hP' := hP
  entry_intro h hop s hlen hn
  have hn' : (nAcc s).toNat = 13 := by unfold nAcc; rw [hn]; rfl
  obtain ⟨g0, g1, g2, g3⟩ := buybackAndBurn_ok (by rw [hsp]; decide) (buybackLayout_nd hP' hsp hn') hT hT22 hB22
    hPm h
  exact ⟨hn, g0, g1, g2, g3⟩

end LaunchpadProofs
