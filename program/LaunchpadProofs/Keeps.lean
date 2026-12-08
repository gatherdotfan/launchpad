import LaunchpadProofs.Arith

/-!
# What a run keeps

`KeepsOnly m`: when `m` succeeds, only memory and the stack pointer changed (`Only`): the CPI handler, the
clock, the epoch fields and the logs are as they were. Every primitive the program uses but the log does
this: loads, stores, stack allocation, `sol_get_clock_sysvar` (it writes into memory) and
`sol_invoke_signed_c` (lean-svm's CPI changes only memory). `keeps_only` splits a computation into its steps
and shows each one does. `Ends s s' ev`: the end state of a handler is the start state with other memory, another
stack pointer, and the event `ev` appended to the logs; nothing else changed.

lean-svm renders the five words of `sol_log_64` as decimals separated by spaces (`logLine`); Agave prints them as
`Program log: ` and comma-separated hexadecimals, and may replace an over-long log with a truncation notice. The
events are stated with their five words (`event a b c d e`), so a reader can render them either way.
-/

namespace LaunchpadProofs

open LeanSVM LeanSVM.CPI Kit Launchpad

/-- The event line `sol_log_64 a b c d e` appends, as lean-svm renders it. -/
def event (a b c d e : UInt64) : List String := [s!"{a} {b} {c} {d} {e}"]

/-- The end of a handler: only memory and the stack pointer changed, and `ev` was appended to the logs. -/
def Ends (s s' : SvmState) (ev : List String) : Prop :=
  ∃ (m : UInt64 → UInt8) (sp : UInt64), s' = { s with mem := m, stackSp := sp, logs := s.logs ++ ev }

theorem Ends.handler {s s' : SvmState} {ev : List String} (h : Ends s s' ev) : s'.cpiHandler = s.cpiHandler := by
  obtain ⟨m, sp, rfl⟩ := h; rfl
theorem Ends.time {s s' : SvmState} {ev : List String} (h : Ends s s' ev) :
    s'.unixTimestamp = s.unixTimestamp := by obtain ⟨m, sp, rfl⟩ := h; rfl
theorem Ends.slot {s s' : SvmState} {ev : List String} (h : Ends s s' ev) : s'.slot = s.slot := by
  obtain ⟨m, sp, rfl⟩ := h; rfl
theorem Ends.logs {s s' : SvmState} {ev : List String} (h : Ends s s' ev) : s'.logs = s.logs ++ ev := by
  obtain ⟨m, sp, rfl⟩ := h; rfl

theorem Only.ends {s s' : SvmState} (h : Only s s') : Ends s s' [] := by
  obtain ⟨m, sp, rfl⟩ := h; exact ⟨m, sp, by simp⟩

theorem Ends.of_only {s t u : SvmState} {ev : List String} (h1 : Only s t) (h2 : Ends t u ev) : Ends s u ev := by
  obtain ⟨m, sp, rfl⟩ := h1; obtain ⟨m', sp', rfl⟩ := h2; exact ⟨m', sp', rfl⟩

theorem Ends.then_only {s t u : SvmState} {ev : List String} (h1 : Ends s t ev) (h2 : Only t u) : Ends s u ev := by
  obtain ⟨m, sp, rfl⟩ := h1; obtain ⟨m', sp', rfl⟩ := h2; exact ⟨m', sp', rfl⟩

/-- The log step: `sol_log_64` appends its line and changes nothing else. -/
theorem ends_log64 (s : SvmState) (a b c d e : UInt64) :
    Ends s { s with logs := s.logs ++ [s!"{a} {b} {c} {d} {e}"] } (event a b c d e) :=
  ⟨s.mem, s.stackSp, rfl⟩

/-- One more line logged after an end: the two events, in order. -/
theorem Ends.then_log {s t : SvmState} {ev : List String} (h : Ends s t ev) (a b c d e : UInt64) :
    Ends s { t with logs := t.logs ++ [s!"{a} {b} {c} {d} {e}"] } (ev ++ event a b c d e) := by
  obtain ⟨m, sp, rfl⟩ := h; exact ⟨m, sp, by simp only [event, List.append_assoc]⟩

/-! ## Computations that change only memory and the stack pointer -/

/-- When `m` succeeds, only memory and the stack pointer changed. -/
def KeepsOnly {α : Type} (m : SolanaM α) : Prop := ∀ s a s', m s = .ok a s' → Only s s'

theorem KeepsOnly.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : KeepsOnly m)
    (hf : ∀ a, KeepsOnly (f a)) : KeepsOnly (m >>= f) := by
  intro s b s' h
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  exact (hm s a s1 h1).trans (hf a s1 b s' h2)

theorem KeepsOnly.ite {α : Type} {c : Prop} [Decidable c] {m n : SolanaM α} (hm : KeepsOnly m)
    (hn : KeepsOnly n) : KeepsOnly (if c then m else n) := by
  split <;> assumption

theorem ko_pure {α : Type} (a : α) : KeepsOnly (pure a : SolanaM α) := by
  intro s b s' h; obtain ⟨-, rfl⟩ := pure_ok h; exact Only.refl _

theorem ko_require (c : Bool) (e : UInt64) : KeepsOnly (SolanaM.require c e) := by
  intro s b s' h; obtain ⟨-, rfl⟩ := require_ok h; exact Only.refl _

theorem ko_fail {α : Type} (e : UInt64) : KeepsOnly (SolanaM.fail e : SolanaM α) := by
  intro s b s' h; simp [SolanaM.fail] at h

theorem ko_store8 (p : UInt64) (v : UInt8) : KeepsOnly (rawStoreU8 p v) := by
  intro s b s' h; simp only [rawStoreU8, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨_, s.stackSp, rfl⟩

theorem ko_store16 (p : UInt64) (v : UInt16) : KeepsOnly (rawStoreU16 p v) := by
  intro s b s' h; simp only [rawStoreU16, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨_, s.stackSp, rfl⟩

theorem ko_store32 (p : UInt64) (v : UInt32) : KeepsOnly (rawStoreU32 p v) := by
  intro s b s' h; simp only [rawStoreU32, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨_, s.stackSp, rfl⟩

theorem ko_store64 (p : UInt64) (v : UInt64) : KeepsOnly (rawStoreU64 p v) := by
  intro s b s' h; simp only [rawStoreU64, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨_, s.stackSp, rfl⟩

theorem ko_load8 (p : UInt64) : KeepsOnly (rawLoadU8 p) := by
  intro s b s' h; cases h; exact Only.refl _

theorem ko_load16 (p : UInt64) : KeepsOnly (rawLoadU16 p) := by
  intro s b s' h; cases h; exact Only.refl _

theorem ko_load32 (p : UInt64) : KeepsOnly (rawLoadU32 p) := by
  intro s b s' h; cases h; exact Only.refl _

theorem ko_load64 (p : UInt64) : KeepsOnly (rawLoadU64 p) := by
  intro s b s' h; cases h; exact Only.refl _

theorem ko_alloc (n : UInt64) : KeepsOnly (rawStackAlloc n) := by
  intro s b s' h; simp only [rawStackAlloc, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨s.mem, _, rfl⟩

theorem ko_invoke (a b c d e : UInt64) : KeepsOnly (sysInvokeSignedC a b c d e) := by
  intro s r s' h
  unfold sysInvokeSignedC at h
  split at h
  · simp only [SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact Only.refl _
  · dsimp only at h
    split at h
    · simp only [SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact Only.refl _
    · simp only [SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨_, s.stackSp, rfl⟩

theorem ko_getClock (p : UInt64) : KeepsOnly (sysGetClock p) := by
  intro s r s' h
  unfold sysGetClock at h
  split at h
  · simp only [SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact Only.refl _
  · simp only [SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨_, s.stackSp, rfl⟩

/-- Splits a computation into its steps and shows each changes only memory and the stack pointer. -/
macro "keeps_only0" : tactic => `(tactic| repeat (first
  | refine KeepsOnly.bind ?_ (fun _ => ?_)
  | refine KeepsOnly.ite ?_ ?_
  | exact ko_pure _ | exact ko_require _ _ | exact ko_store8 _ _ | exact ko_store16 _ _
  | exact ko_store32 _ _ | exact ko_store64 _ _ | exact ko_load8 _ | exact ko_load16 _ | exact ko_load32 _
  | exact ko_load64 _ | exact ko_alloc _ | exact ko_invoke _ _ _ _ _ | exact ko_getClock _ | exact ko_fail _
  | (dsimp only; done) | (dsimp only)))

theorem ko_writeAccountInfo (p : UInt64) (a : AccountView) : KeepsOnly (writeAccountInfo p a) := by
  unfold writeAccountInfo AccountView.dataLen storeU64 storeU8; keeps_only0

theorem ko_cpiExec (prog accs n data dataLen signers : UInt64) :
    KeepsOnly (cpiExec prog accs n data dataLen signers) := by
  unfold cpiExec cpiEntry writeMeta writeInstruction stackAlloc storeU64 storeU8 loadU64 loadU8
  keeps_only0
  all_goals first | exact ko_writeAccountInfo _ _ | skip

theorem ko_cpiExecTC (tp accs amt : UInt64) (dec : UInt8) (sg : UInt64) : KeepsOnly (cpiExecTC tp accs amt dec sg) := by
  unfold cpiExecTC writeMeta writeInstruction stackAlloc storeU64 storeU8 loadU64
  keeps_only0
  all_goals first | exact ko_writeAccountInfo _ _ | skip

/-- A transfer signed by the caller's signer: only memory and the stack pointer change. -/
theorem ko_transfer (tp src mint dst auth amt : UInt64) (dec : UInt8) :
    KeepsOnly (tokenTransferChecked tp src mint dst auth amt dec) := by
  rw [tokenTransferChecked_eq]
  unfold stackAlloc storeU64
  keeps_only0
  all_goals first | exact ko_cpiExecTC _ _ _ _ _ | skip

/-- A transfer signed with seeds: only memory and the stack pointer change. -/
theorem ko_transferSigned (tp src mint dst pda amt : UInt64) (dec : UInt8) (tag : UInt32) (ks : UInt64)
    (bump : UInt8) : KeepsOnly (tokenTransferCheckedSigned tp src mint dst pda amt dec tag ks bump) := by
  rw [tokenTransferCheckedSigned_eq]
  unfold stackAlloc storeU64 storeU8 storeU32
  keeps_only0
  all_goals first | exact ko_cpiExecTC _ _ _ _ _ | skip

theorem ko_tokenBurn (tp acct mint auth amt : UInt64) : KeepsOnly (tokenBurn tp acct mint auth amt) := by
  unfold tokenBurn writeMeta writeInstruction stackAlloc storeU64 storeU8
  keeps_only0
  all_goals first | exact ko_writeAccountInfo _ _ | skip

theorem ko_burnSigned (tp acct mint auth : UInt64) (amt : UInt64) (dec : UInt8) (ks : UInt64) (bump : UInt8) :
    KeepsOnly (burnSigned tp acct mint auth amt dec ks bump) := by
  unfold burnSigned setAcc authSigner stackAlloc storeU64 storeU8 storeU32
  keeps_only0
  all_goals first | exact ko_cpiExec _ _ _ _ _ _ | skip

theorem ko_mulDiv64 (a b d : UInt64) : KeepsOnly (LeanSVM.Math.mulDiv64 a b d) :=
  fun _ _ _ h => mulDiv64_only h

theorem ko_mulDiv64Ceil (a b d : UInt64) : KeepsOnly (LeanSVM.Math.mulDiv64Ceil a b d) :=
  fun _ _ _ h => mulDiv64Ceil_only h

theorem KeepsOnly.dite {α : Type} {c : Prop} [Decidable c] {m : c → SolanaM α} {n : ¬ c → SolanaM α}
    (hm : ∀ h, KeepsOnly (m h)) (hn : ∀ h, KeepsOnly (n h)) : KeepsOnly (dite c m n) := by
  intro s a s' h
  by_cases hc : c
  · simp only [hc, ↓reduceDIte] at h; exact hm hc s a s' h
  · simp only [hc, ↓reduceDIte] at h; exact hn hc s a s' h

theorem memset_loop_only (dst val len : UInt64) : ∀ (i : Nat) (st : SvmState),
    Only st (sysMemset.loop dst val len i st)
  | 0, st => Only.refl st
  | j + 1, st => by
    show Only st (sysMemset.loop dst val len j (st.writeU8 _ _))
    exact Only.trans ⟨_, st.stackSp, rfl⟩ (memset_loop_only dst val len j _)

theorem memcpy_loop_only (dst src len : UInt64) : ∀ (i : Nat) (st : SvmState),
    Only st (sysMemcpy.loop dst src len i st)
  | 0, st => Only.refl st
  | j + 1, st => by
    show Only st (sysMemcpy.loop dst src len j (st.writeU8 _ _))
    exact Only.trans ⟨_, st.stackSp, rfl⟩ (memcpy_loop_only dst src len j _)

theorem ko_memset (dst val len : UInt64) : KeepsOnly (sysMemset dst val len) := by
  intro s a s' h; unfold sysMemset at h; simp only [SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h
  exact memset_loop_only _ _ _ _ _

theorem ko_memcpy (dst src len : UInt64) : KeepsOnly (sysMemcpy dst src len) := by
  intro s a s' h; unfold sysMemcpy at h; simp only [SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h
  exact memcpy_loop_only _ _ _ _ _

theorem ko_memcmp (a b len r : UInt64) : KeepsOnly (sysMemcmp a b len r) := by
  intro s x s' h; unfold sysMemcmp at h; simp only [SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h
  exact ⟨_, s.stackSp, rfl⟩

open Lean Elab Tactic Meta in
/-- Unfolds the function at the head of the computation in a `KeepsOnly m` or `Logs n m` goal. -/
elab "unfold_head" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let m := t.getAppArgs.back!
  match m.getAppFn with
  | .const nm _ =>
    if nm == ``Bind.bind || nm == ``Pure.pure || nm == ``ite || nm == ``dite then
      throwError "unfold_head: a combinator"
    evalTactic (← `(tactic| unfold $(mkIdent nm):ident))
  | _ => throwError "unfold_head: no constant at the head"

/-- Lemmas for the computations `keeps_only` must not unfold (recursive ones); added to by later files. -/
syntax "keeps_ext" : tactic
macro_rules | `(tactic| keeps_ext) => `(tactic| fail "keeps_ext")

/-- Splits a computation into its steps and shows each changes only memory and the stack pointer; the token
calls and the multiply-and-divides by their lemmas, any other helper by unfolding it. -/
macro "keeps_only" : tactic => `(tactic| repeat (first
  | with_reducible refine KeepsOnly.bind ?_ (fun _ => ?_)
  | with_reducible refine KeepsOnly.ite ?_ ?_
  | with_reducible exact ko_pure _ | with_reducible exact ko_require _ _ | with_reducible exact ko_store8 _ _ | with_reducible exact ko_store16 _ _
  | with_reducible exact ko_store32 _ _ | with_reducible exact ko_store64 _ _ | with_reducible exact ko_load8 _ | with_reducible exact ko_load16 _ | with_reducible exact ko_load32 _
  | with_reducible exact ko_load64 _ | with_reducible exact ko_alloc _ | with_reducible exact ko_invoke _ _ _ _ _ | with_reducible exact ko_getClock _ | with_reducible exact ko_fail _
  | with_reducible exact ko_transfer _ _ _ _ _ _ _ | with_reducible exact ko_transferSigned _ _ _ _ _ _ _ _ _ _
  | with_reducible exact ko_tokenBurn _ _ _ _ _ | with_reducible exact ko_burnSigned _ _ _ _ _ _ _ _ | with_reducible exact ko_cpiExec _ _ _ _ _ _
  | with_reducible exact ko_cpiExecTC _ _ _ _ _ | with_reducible exact ko_writeAccountInfo _ _
  | with_reducible exact ko_mulDiv64 _ _ _ | with_reducible exact ko_mulDiv64Ceil _ _ _ | keeps_ext
  | with_reducible exact ko_memset _ _ _ | with_reducible exact ko_memcpy _ _ _ | with_reducible exact ko_memcmp _ _ _ _
  | with_reducible refine KeepsOnly.dite (fun _ => ?_) (fun _ => ?_)
  | (dsimp only; done) | (dsimp only) | split | unfold_head))

/-! ## Computations that also log -/

/-- When `m` succeeds, only memory and the stack pointer changed, and `n` lines were appended to the logs. -/
def Logs {α : Type} (n : Nat) (m : SolanaM α) : Prop :=
  ∀ s a s', m s = .ok a s' → ∃ (mm : UInt64 → UInt8) (sp : UInt64) (L : List String), L.length = n ∧
    s' = { s with mem := mm, stackSp := sp, logs := s.logs ++ L }

theorem KeepsOnly.logs {α : Type} {m : SolanaM α} (h : KeepsOnly m) : Logs 0 m := by
  intro s a s' h1; obtain ⟨mm, sp, rfl⟩ := h s a s' h1; exact ⟨mm, sp, [], rfl, by simp⟩

/-- A step that logs nothing, then the rest. -/
theorem Logs.bindL {α β : Type} {n : Nat} {m : SolanaM α} {f : α → SolanaM β} (hm : KeepsOnly m)
    (hf : ∀ a, Logs n (f a)) : Logs n (m >>= f) := by
  intro s b s' h
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  obtain ⟨m1, sp1, rfl⟩ := hm s a s1 h1
  obtain ⟨m2, sp2, L, hL, rfl⟩ := hf a _ b s' h2
  exact ⟨m2, sp2, L, hL, rfl⟩

/-- A step that logs, then a rest that logs nothing. -/
theorem Logs.bindR {α β : Type} {n : Nat} {m : SolanaM α} {f : α → SolanaM β} (hm : Logs n m)
    (hf : ∀ a, KeepsOnly (f a)) : Logs n (m >>= f) := by
  intro s b s' h
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  obtain ⟨m1, sp1, L, hL, rfl⟩ := hm s a s1 h1
  obtain ⟨m2, sp2, rfl⟩ := hf a _ b s' h2
  exact ⟨m2, sp2, L, hL, rfl⟩

/-- Two steps that log. -/
theorem Logs.bind {α β : Type} {n k : Nat} {m : SolanaM α} {f : α → SolanaM β} (hm : Logs n m)
    (hf : ∀ a, Logs k (f a)) : Logs (n + k) (m >>= f) := by
  intro s b s' h
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  obtain ⟨m1, sp1, L, hL, rfl⟩ := hm s a s1 h1
  obtain ⟨m2, sp2, L', hL', rfl⟩ := hf a _ b s' h2
  exact ⟨m2, sp2, L ++ L', by simp [hL, hL'], by simp only [List.append_assoc]⟩

theorem Logs.ite {α : Type} {n : Nat} {c : Prop} [Decidable c] {m m' : SolanaM α} (hm : Logs n m)
    (hn : Logs n m') : Logs n (if c then m else m') := by
  split <;> assumption

theorem logs_fail {α : Type} (n : Nat) (e : UInt64) : Logs n (SolanaM.fail e : SolanaM α) := by
  intro s b s' h; simp [SolanaM.fail] at h

/-- The log line, then the rest. -/
theorem Logs.log_bind {β : Type} {n : Nat} (a b c d e : UInt64) {f : Unit → SolanaM β}
    (hf : ∀ u, Logs n (f u)) : Logs (n + 1) (sysLog64 a b c d e >>= f) := by
  intro s r s' h
  obtain ⟨u, s1, h1, h2⟩ := bind_ok h
  simp only [sysLog64, SvmStep.ok.injEq] at h1; obtain ⟨-, rfl⟩ := h1
  obtain ⟨m2, sp2, L, hL, rfl⟩ := hf u _ r s' h2
  exact ⟨m2, sp2, s!"{a} {b} {c} {d} {e}" :: L, by simp [hL], by simp only [List.append_assoc, List.singleton_append]⟩

theorem Logs.log (a b c d e : UInt64) : Logs 1 (sysLog64 a b c d e) := by
  intro s r s' h
  simp only [sysLog64, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h
  exact ⟨s.mem, s.stackSp, _, rfl, rfl⟩

/-- Splits a computation that logs `n ≥ 1` lines: each step logs nothing (`keeps_only`) or is the log line. -/
macro "logs_one" : tactic => `(tactic| repeat (first
  | with_reducible exact Logs.log _ _ _ _ _
  | (with_reducible refine Logs.log_bind _ _ _ _ _ (fun _ => ?_))
  | (with_reducible refine Logs.bindL ?_ (fun _ => ?_); · (keeps_only; done))
  | (with_reducible refine Logs.bindR ?_ (fun _ => ?_); rotate_left; · (keeps_only; done))
  | with_reducible refine Logs.ite ?_ ?_
  | with_reducible exact logs_fail _ _
  | exact KeepsOnly.logs (by keeps_only; done)
  | (dsimp only; done) | (dsimp only) | split | unfold_head))

/-- The handler's end, from its count of lines and the line its tail logged: exactly that line was appended. -/
theorem Logs.ends {α : Type} {m : SolanaM α} {s t s' : SvmState} {a : α} {ev : String} (hm : Logs 1 m)
    (h : m s = .ok a s') (ht : s'.logs = t.logs ++ [ev]) : Ends s s' [ev] := by
  obtain ⟨mm, sp, L, hL, rfl⟩ := hm s a s' h
  match L, hL with
  | [l], _ =>
    simp only at ht
    have := (List.append_inj' ht rfl).2
    simp only [List.cons.injEq, and_true] at this
    subst this
    exact ⟨mm, sp, rfl⟩

theorem Logs.ends0 {α : Type} {m : SolanaM α} {s s' : SvmState} {a : α} (hm : KeepsOnly m)
    (h : m s = .ok a s') : Ends s s' [] :=
  (hm s a s' h).ends

/-- Newton's loop for the first shares: only memory and the stack pointer change (by induction on its fuel). -/
theorem ko_sqrtLoop (a b : UInt64) : ∀ (n : Nat) (y fuel : UInt64), fuel.toNat ≤ n →
    KeepsOnly (sqrtLoop a b y fuel) := by
  intro n
  induction n with
  | zero =>
    intro y fuel hf
    have : fuel = 0 := UInt64.toNat_inj.mp (by simp; omega)
    subst this
    unfold sqrtLoop
    simp only [↓reduceDIte]
    exact ko_pure _
  | succ n ih =>
    intro y fuel hf
    unfold sqrtLoop
    split
    · exact ko_pure _
    · rename_i h0
      refine KeepsOnly.bind (ko_mulDiv64 _ _ _) (fun q => ?_)
      dsimp only
      split
      · exact ko_pure _
      · have h1 : (1 : UInt64).toNat = 1 := rfl
        have hpos : 0 < fuel.toNat := by
          have hne : fuel.toNat ≠ 0 := fun hz => h0 (UInt64.toNat_inj.mp (by rw [hz]; rfl))
          omega
        refine ih _ _ ?_
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]; omega

macro_rules | `(tactic| keeps_ext) => `(tactic| with_reducible exact ko_sqrtLoop _ _ _ _ _ (Nat.le_refl _))

/-- A Token-2022 mint's extension walk: only memory and the stack pointer change (by induction on its fuel). -/
theorem ko_extensionsHarmless (data stop : UInt64) : ∀ (n : Nat) (off fuel : UInt64), fuel.toNat ≤ n →
    KeepsOnly (LeanAmm.extensionsHarmless data off stop fuel) := by
  intro n
  induction n with
  | zero =>
    intro off fuel hf
    have : fuel = 0 := UInt64.toNat_inj.mp (by simp; omega)
    subst this
    unfold LeanAmm.extensionsHarmless
    simp only [↓reduceDIte]
    exact ko_pure _
  | succ n ih =>
    intro off fuel hf
    unfold LeanAmm.extensionsHarmless
    split
    · exact ko_pure _
    · rename_i h0
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hpos : 0 < fuel.toNat := by
        have hne : fuel.toNat ≠ 0 := fun hz => h0 (UInt64.toNat_inj.mp (by rw [hz]; rfl))
        omega
      have hlt : (fuel - 1).toNat ≤ n := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]; omega
      have IH := fun o => ih o (fuel - 1) hlt
      generalize LeanAmm.extensionsHarmless data = R at IH ⊢
      keeps_only
      all_goals exact IH _

macro_rules
  | `(tactic| keeps_ext) => `(tactic| with_reducible exact ko_extensionsHarmless _ _ _ _ _ (Nat.le_refl _))

/-- A run of a computation that logs nothing: only memory and the stack pointer changed. -/
theorem Only.of_run {α : Type} {m : SolanaM α} {s s' : SvmState} {a : α} (h : m s = .ok a s')
    (hk : KeepsOnly m := by keeps_only) : Only s s' :=
  hk s a s' h

/-- A run of a computation that logs one line, the one its tail logged. -/
theorem Ends.of_run {α : Type} {m : SolanaM α} {s t s' : SvmState} {a : α} {ev : String} (h : m s = .ok a s')
    (ht : s'.logs = t.logs ++ [ev]) (hk : Logs 1 m := by logs_one) : Ends s s' [ev] :=
  Logs.ends hk h ht

/-! ## The last line logged -/

/-- When `m` succeeds, the last line of the logs is `ev`. -/
def LastLog {α : Type} (ev : String) (m : SolanaM α) : Prop :=
  ∀ s a s', m s = .ok a s' → ∃ L, s'.logs = L ++ [ev]

theorem LastLog.log (a b c d e : UInt64) : LastLog s!"{a} {b} {c} {d} {e}" (sysLog64 a b c d e) := by
  intro s r s' h; simp only [sysLog64, SvmStep.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨_, rfl⟩

/-- Any step, then a rest whose last line is `ev`. -/
theorem LastLog.bind_rest {α β : Type} {ev : String} {m : SolanaM α} {f : α → SolanaM β}
    (hf : ∀ a, LastLog ev (f a)) : LastLog ev (m >>= f) := by
  intro s b s' h; obtain ⟨a, s1, -, h2⟩ := bind_ok h; exact hf a s1 b s' h2

/-- A step whose last line is `ev`, then a rest that logs nothing. -/
theorem LastLog.bind_last {α β : Type} {ev : String} {m : SolanaM α} {f : α → SolanaM β}
    (hm : LastLog ev m) (hf : ∀ a, KeepsOnly (f a)) : LastLog ev (m >>= f) := by
  intro s b s' h; obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  obtain ⟨L, hL⟩ := hm s a s1 h1; obtain ⟨mm, sp, rfl⟩ := hf a s1 b s' h2; exact ⟨L, hL⟩

theorem LastLog.ite {α : Type} {ev : String} {c : Prop} [Decidable c] {m m' : SolanaM α} (hm : LastLog ev m)
    (hn : LastLog ev m') : LastLog ev (if c then m else m') := by
  split <;> assumption

theorem lastLog_fail {α : Type} (ev : String) (e : UInt64) : LastLog ev (SolanaM.fail e : SolanaM α) := by
  intro s b s' h; simp [SolanaM.fail] at h

/-- Finds the last line a computation logs. -/
macro "last_log" : tactic => `(tactic| repeat (first
  | with_reducible exact LastLog.log _ _ _ _ _
  | (with_reducible refine LastLog.bind_last ?_ (fun _ => ?_); rotate_left; · (keeps_only; done))
  | with_reducible refine LastLog.bind_rest (fun _ => ?_)
  | with_reducible refine LastLog.ite ?_ ?_
  | with_reducible exact lastLog_fail _ _
  | (dsimp only; done) | (dsimp only) | split | unfold_head))

/-- The last line a run logged. -/
theorem LastLog.of_run {α : Type} {m : SolanaM α} {s s' : SvmState} {a : α} {ev : String}
    (h : m s = .ok a s') (hk : LastLog ev m := by last_log) : ∃ L, s'.logs = L ++ [ev] :=
  hk s a s' h

/-- The handler's end, from its count of lines and the last line logged. -/
theorem Logs.ends' {α : Type} {m : SolanaM α} {s s' : SvmState} {a : α} {ev : String} (hm : Logs 1 m)
    (h : m s = .ok a s') (ht : ∃ L, s'.logs = L ++ [ev]) : Ends s s' [ev] := by
  obtain ⟨L, hL⟩ := ht
  obtain ⟨mm, sp, L', hL', rfl⟩ := hm s a s' h
  match L', hL' with
  | [l], _ =>
    simp only at hL
    have := (List.append_inj' hL rfl).2
    simp only [List.cons.injEq, and_true] at this
    subst this
    exact ⟨mm, sp, rfl⟩

/-! ## Each handler: what it keeps, how many lines it logs -/

section handlers
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem logs_sweep (pool progId : Ptr) : Logs 1 (sweep pool progId) := by unfold sweep; logs_one
theorem logs_claim (a progId : Ptr) : Logs 1 (claim a progId) := by unfold claim; logs_one
theorem logs_buy (a p i n : Ptr) : Logs 1 (buy a p i n) := by unfold buy; logs_one
theorem logs_curveBuy (t : Trade) (g m e : UInt64) : Logs 1 (curveBuy t g m e) := by unfold curveBuy; logs_one
theorem logs_sell (a p i n : Ptr) : Logs 1 (sell a p i n) := by unfold sell; logs_one
theorem logs_swap (a p i n : Ptr) : Logs 1 (swap a p i n) := by unfold swap; logs_one
theorem logs_buyback (a p i n : Ptr) : Logs 1 (buybackAndBurn a p i n) := by unfold buybackAndBurn; logs_one
theorem ko_deposit (a p i n : Ptr) : KeepsOnly (deposit a p i n) := by unfold deposit; keeps_only
theorem ko_withdraw (a p i n : Ptr) : KeepsOnly (withdraw a p i n) := by unfold withdraw; keeps_only
theorem ko_openPool (a p i n : Ptr) : KeepsOnly (openPool a p i n) := by unfold openPool; keeps_only
theorem ko_initConfig (a p i n : Ptr) : KeepsOnly (initConfig a p i n) := by unfold initConfig; keeps_only

end handlers

end LaunchpadProofs
