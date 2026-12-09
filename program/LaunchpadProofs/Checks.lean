import Kit
import LaunchpadProofs.Omega
import Spec.Lemmas
import Launchpad.Program

set_option linter.unusedSimpArgs false

/-!
# The launchpad's account checks, at full strength (Layer 2)

What each of `Launchpad.Program`'s own checks establishes when it succeeds: every fact it tested, and that it
changed nothing. Stated in the words of the input's bytes (`SvmState.readU8`, `readU64`, `Kit.key`), so an
instruction's theorem can say exactly what was true of the accounts it was given.
-/

namespace LaunchpadProofs

open LeanSVM Kit Launchpad

/-- The line `log64 a b c d e` appends to the log. -/
def logLine (a b c d e : UInt64) : String := s!"{a} {b} {c} {d} {e}"

/-! ## Stepping: each primitive followed by the rest of the program is the rest run on its result -/

section Step
variable {β : Type} (s : SvmState)

@[simp] theorem require_bind (c : Bool) (e : UInt64) (f : Unit → SolanaM β) :
    (SolanaM.require c e >>= f) s = if c = true then f () s else .err e s := by
  unfold SolanaM.require; cases c <;> rfl
@[simp] theorem pubkeyEq_bind (p q : Ptr) (f : Bool → SolanaM β) :
    (pubkeyEq p q >>= f) s = f (decide (key s p = key s q)) s := by
  simp only [bind_apply, pubkeyEq_eq]
@[simp] theorem pubkeyEq_run (p q : Ptr) : pubkeyEq p q s = .ok (decide (key s p = key s q)) s := pubkeyEq_eq p q s
@[simp] theorem load8_bind (p : Ptr) (f : UInt8 → SolanaM β) : (rawLoadU8 p >>= f) s = f (s.readU8 p) s := rfl
@[simp] theorem load16_bind (p : Ptr) (f : UInt16 → SolanaM β) : (rawLoadU16 p >>= f) s = f (s.readU16 p) s := rfl
@[simp] theorem load64_bind (p : Ptr) (f : UInt64 → SolanaM β) : (rawLoadU64 p >>= f) s = f (s.readU64 p) s := rfl
@[simp] theorem load32_bind (p : Ptr) (f : UInt32 → SolanaM β) : (rawLoadU32 p >>= f) s = f (s.readU32 p) s := rfl
@[simp] theorem store8_bind (p : Ptr) (v : UInt8) (f : Unit → SolanaM β) :
    (rawStoreU8 p v >>= f) s = f () (s.writeU8 p v) := rfl
@[simp] theorem store16_bind (p : Ptr) (v : UInt16) (f : Unit → SolanaM β) :
    (rawStoreU16 p v >>= f) s = f () (s.writeU16 p v) := rfl
@[simp] theorem store64_bind (p : Ptr) (v : UInt64) (f : Unit → SolanaM β) :
    (rawStoreU64 p v >>= f) s = f () (s.writeU64 p v) := rfl
@[simp] theorem log64_bind (a b c d e : UInt64) (f : Unit → SolanaM β) :
    (sysLog64 a b c d e >>= f) s = f () { s with logs := s.logs ++ [s!"{a} {b} {c} {d} {e}"] } := rfl
@[simp] theorem pure_bind' {α : Type} (a : α) (f : α → SolanaM β) : ((pure a : SolanaM α) >>= f) s = f a s := rfl
@[simp] theorem bind_bind' {α γ : Type} (m : SolanaM α) (g : α → SolanaM γ) (f : γ → SolanaM β) :
    ((m >>= g) >>= f) s = (m >>= fun a => g a >>= f) s := by rw [bind_assoc']
@[simp] theorem require_run (c : Bool) (e : UInt64) :
    SolanaM.require c e s = if c = true then .ok () s else .err e s := by
  unfold SolanaM.require; cases c <;> rfl
@[simp] theorem store64_run (p : Ptr) (v : UInt64) : rawStoreU64 p v s = .ok () (s.writeU64 p v) := rfl
@[simp] theorem log64_run (a b c d e : UInt64) :
    sysLog64 a b c d e s = .ok () { s with logs := s.logs ++ [s!"{a} {b} {c} {d} {e}"] } := rfl

@[simp] theorem nextCursor_bind (c : Ptr) (f : Ptr → SolanaM β) :
    (AccountView.nextCursor c >>= f) s = f (Spec.nextAcc s c) s := by
  simp only [bind_apply, Spec.nextCursor_eq]
@[simp] theorem checkedAdd64_bind (a b : UInt64) (f : UInt64 → SolanaM β) :
    (checkedAdd64 a b >>= f) s =
      if a.toNat + b.toNat < 2 ^ 64 then f (a + b) s else .err Err.arithmeticOverflow s := by
  simp only [bind_apply, checkedAdd64_eq]; by_cases hc : a.toNat + b.toNat < 2 ^ 64 <;> simp [hc]

@[simp] theorem skipAccounts_bind (c r : UInt64) (f : Ptr → SolanaM β) :
    (Input.skipAccounts c r >>= f) s = f (Spec.skipV s c r.toNat) s := by
  simp only [bind_apply, Spec.skipAccounts_eq']

@[simp] theorem ite_run {α : Type} {c : Prop} [Decidable c] (m n : SolanaM α) :
    (if c then m else n) s = if c then m s else n s := by
  by_cases hc : c <;> simp [hc]

theorem ite_err_ok {α : Type} {c : Prop} [Decidable c] {a : SvmStep α} {e : UInt64} {t s' : SvmState} {b : α} :
    ((if c then a else .err e t) = .ok b s') ↔ c ∧ a = .ok b s' := by
  by_cases hc : c <;> simp [hc]

end Step

/-- `pubkeyCopy dst src`'s result: the 32 bytes at `src` written at `dst`, a word at a time, in its order. -/
def keyCopy (s : SvmState) (dst src : Ptr) : SvmState :=
  let s1 := s.writeU64 dst (s.readU64 src)
  let s2 := s1.writeU64 (dst + 8) (s1.readU64 (src + 8))
  let s3 := s2.writeU64 (dst + 16) (s2.readU64 (src + 16))
  s3.writeU64 (dst + 24) (s3.readU64 (src + 24))

@[simp] theorem pubkeyCopy_run (dst src : Ptr) (s : SvmState) : pubkeyCopy dst src s = .ok () (keyCopy s dst src) := rfl

/-- The stepping lemmas, the account layout's offsets, and the boolean tests as propositions: a chain of
loads, checks and stores becomes nested `if`s over the input's bytes. -/
macro "run_simp" " at " h:ident : tactic => `(tactic| simp only [require_bind, require_run, pubkeyEq_bind,
  pubkeyEq_run, pubkeyCopy_run, nextCursor_bind, skipAccounts_bind, checkedAdd64_bind, load8_bind, load16_bind, load64_bind, store8_bind, store16_bind, store64_bind, store64_run,
  log64_bind, log64_run, bind_bind', pure_bind', pure_apply, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq,
  ABI.accOwnerOffset, ABI.accDataLenOffset, ABI.accDataOffset, ABI.accIsWritableOffset, ABI.accKeyOffset,
  ABI.accIsSignerOffset, UInt64.add_zero, SvmState.readU8] at $h:ident)

/-- Closes the failing branches of a check chain simplified to nested `if`s. -/
macro "ok_split" h:ident : tactic => `(tactic| repeat (split at $h:ident <;> (try cases $h:ident)))

/-- Wrapped SOL's key, `So11111111111111111111111111111111111111112`, as four little-endian words. -/
abbrev wsolKey : UInt64 × UInt64 × UInt64 × UInt64 :=
  (0x8481abfe57889b06, 0x35c01846637f68fb, 0x553beb1adc39c4da, 0x0100000000f0a098)

/-- What `checkPoolRead` tests of a pool: the program owns it, it is a pool's size and has a pool's magic. -/
structure PoolRead (s : SvmState) (pool progId : Ptr) : Prop where
  owner : key s (pool + 40) = key s progId
  len : s.readU64 (pool + 80) = poolSize
  magic : s.readU64 (pool + 88) = poolMagic

/-- What `checkPool` tests: `PoolRead`, and that the pool was passed writable. -/
structure PoolOk (s : SvmState) (pool progId : Ptr) : Prop extends PoolRead s pool progId where
  writable : s.readU8 (pool + 2) ≠ 0

/-- What `checkConfig` tests: the program owns it, it is Config's size and has Config's magic. -/
structure ConfigOk (s : SvmState) (cfg progId : Ptr) : Prop where
  owner : key s (cfg + 40) = key s progId
  len : s.readU64 (cfg + 80) = configSize
  magic : s.readU64 (cfg + 88) = configMagic

attribute [local simp] ABI.accOwnerOffset ABI.accDataLenOffset ABI.accDataOffset ABI.accIsWritableOffset
  ABI.accKeyOffset

theorem checkPoolRead_ok {pool progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : checkPoolRead pool progId s = .ok u s') : s' = s ∧ PoolRead s pool progId := by
  unfold checkPoolRead offMagic AccountView.ownerPtr AccountView.dataLen AccountView.dataPtr loadU64 at h
  run_simp at h
  ok_split h
  rename_i h0 h1 h2
  exact ⟨rfl, h0, h1, h2⟩

theorem checkPool_ok {pool progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : checkPool pool progId s = .ok u s') : s' = s ∧ PoolOk s pool progId := by
  unfold checkPool offMagic AccountView.isWritable AccountView.ownerPtr AccountView.dataLen AccountView.dataPtr loadU64 at h
  run_simp at h
  ok_split h
  rename_i h0 h1 h2 h3
  exact ⟨rfl, ⟨h1, h2, h3⟩, h0⟩

theorem checkConfig_ok {cfg progId : Ptr} {s s' : SvmState} {u : Unit}
    (h : checkConfig cfg progId s = .ok u s') : s' = s ∧ ConfigOk s cfg progId := by
  unfold checkConfig cMagic AccountView.ownerPtr AccountView.dataLen AccountView.dataPtr loadU64 at h
  run_simp at h
  ok_split h
  rename_i h0 h1 h2
  exact ⟨rfl, h0, h1, h2⟩

/-- `isWritable`, read. -/
theorem isWritable_apply (acc : AccountView) (s : SvmState) :
    AccountView.isWritable acc s = .ok (s.readU8 (acc + 2) != 0) s := rfl

/-- `addAt d off v` adds `v` to the word at `d + off`, failing (and so changing nothing) on overflow. -/
theorem addAt_ok {d off v : UInt64} {s s' : SvmState} {u : Unit} (h : addAt d off v s = .ok u s') :
    (s.readU64 (d + off)).toNat + v.toNat < 2 ^ 64 ∧
    s' = s.writeU64 (d + off) (s.readU64 (d + off) + v) := by
  unfold addAt loadU64 storeU64 at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  simp only [rawLoadU64_apply, SvmStep.ok.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨r, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨hr, hlt, rfl⟩ := Kit.checkedAdd64_ok h3
  have : r = s2.readU64 (d + off) + v := UInt64.toNat_inj.mp (by rw [hr, UInt64.toNat_add]; omega)
  subst this
  simp only [rawStoreU64, SvmStep.ok.injEq] at h4
  exact ⟨hlt, h4.2.symm⟩

/-- A statistic's update: `w + v`, or `2^64 - 1` where that would wrap. -/
def satAdd (w v : UInt64) : UInt64 := if w + v < w then 0xFFFFFFFFFFFFFFFF else w + v

/-- `satAdd` is the sum, capped at `2^64 - 1`. -/
theorem satAdd_toNat (w v : UInt64) : (satAdd w v).toNat = min (w.toNat + v.toNat) (2 ^ 64 - 1) := by
  have hw := w.toNat_lt_size; have hv := v.toNat_lt_size
  simp only [UInt64.size] at hw hv
  unfold satAdd
  split <;> rename_i hlt
  · rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at hlt
    simp only [UInt64.toNat_ofNat]
    omega
  · rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at hlt
    rw [UInt64.toNat_add]
    omega

/-- `addStat d off v` never fails: the word at `d + off` becomes `satAdd` of it and `v`. -/
theorem addStat_run (d off v : UInt64) (s : SvmState) :
    addStat d off v s = .ok () (s.writeU64 (d + off) (satAdd (s.readU64 (d + off)) v)) := by
  unfold addStat loadU64 storeU64 satAdd
  simp only [bind_apply, rawLoadU64_apply]
  rfl

@[simp] theorem addStat_bind {β : Type} (d off v : UInt64) (f : Unit → SolanaM β) (s : SvmState) :
    (addStat d off v >>= f) s = f () (s.writeU64 (d + off) (satAdd (s.readU64 (d + off)) v)) := by
  rw [bind_apply, addStat_run]

/-- `addStat_run`, as `addAt_ok'` is stated: the word read, named. -/
theorem addStat_ok' {d off v : UInt64} {s s' : SvmState} {u : Unit} (h : addStat d off v s = .ok u s') :
    ∃ w, s.readU64 (d + off) = w ∧ True ∧ s' = s.writeU64 (d + off) (satAdd w v) := by
  rw [addStat_run] at h; simp only [SvmStep.ok.injEq] at h; exact ⟨_, rfl, trivial, h.2.symm⟩

end LaunchpadProofs

namespace LaunchpadProofs

open LeanSVM Kit Launchpad

/-! ## The input, as the runtime lays it out at `0x400000000` -/

/-- The number of accounts. -/
def nAcc (s : SvmState) : UInt64 := s.readU64 0x400000000
/-- Account `k` of the input walk (the first at `0x400000008`). -/
def acc (s : SvmState) (k : Nat) : Ptr := Spec.skipV s 0x400000008 k
/-- Where the walk ends: the instruction data's length, followed by the data. -/
def ixAt (s : SvmState) : Ptr := acc s (nAcc s).toNat
/-- The instruction's first byte: which instruction it is. -/
def opOf (s : SvmState) : UInt8 := s.readU8 (ixAt s + 8)
/-- The program's own id, after the instruction data. -/
def progIdOf (s : SvmState) : Ptr := ixAt s + 8 + s.readU64 (ixAt s)

/-- From a successful run of the entrypoint (`h`) whose instruction byte is known (`hop : opOf s = k`): the
instruction data is not empty (`hlen`), the number of accounts is the one instruction `k` takes (`hn`), and
`h` becomes the successful run of instruction `k`'s function, on the input walk's first account, the
program id, and the instruction data. -/
macro "entry_intro " h:ident hop:ident st:ident hlen:ident hn:ident : tactic => `(tactic| (
  unfold Launchpad.entrypoint Input.parseIxOnly Input.numAccounts Input.firstAccount loadU8 at $h:ident
  have hop' : SvmState.readU8 $st:ident (Spec.skipV $st:ident (17179869184 + 8) (SvmState.readU64 $st:ident 17179869184).toNat + 8) =
    _ := $hop:ident
  set_option simprocs false in simp only [bind_bind', load64_bind, load8_bind, skipAccounts_bind, pure_bind',
    require_bind, UInt64.add_zero] at $h:ident
  generalize SvmState.readU8 $st:ident (Spec.skipV $st:ident (17179869184 + 8) (SvmState.readU64 $st:ident 17179869184).toNat + 8) = b
    at $h:ident hop'
  subst hop'
  simp (config := { decide := true }) only [ite_false, ite_true, require_bind, ite_err_ok, beq_iff_eq,
    decide_eq_true_eq] at $h:ident
  obtain ⟨$hlen:ident, $hn:ident, $h:ident⟩ := $h:ident))

/-! ## wSOL token accounts -/

/-- What `checkWsolAccount` tests: an initialized SPL Token account (owned by the token program, at least 165
bytes, account state 1) of wrapped SOL. -/
structure WsolAccount (s : SvmState) (a : Ptr) : Prop where
  owner : key s (a + 40) = tokenProgramKey
  len : 165 ≤ s.readU64 (a + 80)
  mint : key s (a + 88) = wsolKey
  init : s.readU8 (a + 88 + 108) = 1

theorem checkWsolAccount_ok {a : Ptr} {s s' : SvmState} {u : Unit} (h : checkWsolAccount a s = .ok u s') :
    s' = s ∧ WsolAccount s a := by
  unfold checkWsolAccount isWsol keyIs AccountView.ownerPtr AccountView.dataLen AccountView.dataPtr loadU64
    loadU8 at h
  run_simp at h
  simp only [ite_err_ok, SvmStep.ok.injEq, Bool.and_eq_true, beq_iff_eq, UInt64.add_zero] at h
  obtain ⟨⟨⟨⟨o0, o1⟩, o2⟩, o3⟩, hl, ⟨⟨⟨m0, m1⟩, m2⟩, m3⟩, hi, -, rfl⟩ := h
  exact ⟨rfl, by simp only [key, tokenProgramKey, o0, o1, o2, o3], hl, by simp only [key, wsolKey, m0, m1, m2, m3],
    hi⟩

/-! ## `memset` to zero -/

/-- What `memset d 0 n` leaves of `t`: the `n` bytes from `d` zero (`zeroFill_mem`), nothing else changed. -/
def zeroFill (t : SvmState) (d n : UInt64) : SvmState := sysMemset.loop d 0 n n.toNat t

@[simp] theorem memset_bind {β : Type} (s : SvmState) (d n : UInt64) (f : Unit → SolanaM β) :
    (memset d 0 n >>= f) s = f () (zeroFill s d n) := rfl

theorem zeroFill_loop (d n : UInt64) : ∀ (i : Nat) (st : SvmState), i ≤ n.toNat →
    sysMemset.loop d 0 n i st = { st with mem := fun x =>
      if n.toNat - i ≤ (x - d).toNat ∧ (x - d).toNat < n.toNat then 0 else st.mem x }
  | 0, st, _ => by
    show st = _
    cases st; simp only [SvmState.mk.injEq, and_true]; funext x; rw [if_neg (by omega)]
  | j + 1, st, hj => by
    show sysMemset.loop d 0 n j _ = _
    rw [zeroFill_loop d n j _ (by omega)]
    simp only [SvmState.writeU8]
    congr 1; funext x
    have ho : ((n.toNat - (j + 1)).toUInt64).toNat = n.toNat - (j + 1) := by
      have := n.toNat_lt; simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    have hx : (x == d + (n.toNat - (j + 1)).toUInt64) = true ↔ (x - d).toNat = n.toNat - (j + 1) := by
      have key : ∀ o : UInt64, (x = d + o ↔ (x - d).toNat = o.toNat) := by
        intro o
        have c1 : d + o - d = o := by apply UInt64.toBitVec_inj.mp; simp; bv_omega
        have c2 : d + (x - d) = x := by apply UInt64.toBitVec_inj.mp; simp; bv_omega
        constructor
        · intro h; subst h; rw [c1]
        · intro h; rw [← UInt64.toNat_inj.mp h, c2]
      rw [beq_iff_eq, key, ho]
    by_cases e : (x - d).toNat = n.toNat - (j + 1)
    · have hb := hx.mpr e
      simp only [hb, ite_true]
      rw [if_neg (by omega), if_pos (by omega)]; rfl
    · have hf : (x == d + (n.toNat - (j + 1)).toUInt64) = false := by
        rw [Bool.eq_false_iff]; exact fun h => e (hx.mp h)
      simp only [hf]
      by_cases c : n.toNat - j ≤ (x - d).toNat ∧ (x - d).toNat < n.toNat
      · have c' : n.toNat - (j + 1) ≤ (x - d).toNat ∧ (x - d).toNat < n.toNat := by omega
        simp only [c, c', and_self, ite_true]
      · have c' : ¬(n.toNat - (j + 1) ≤ (x - d).toNat ∧ (x - d).toNat < n.toNat) := by
          intro ⟨a, b⟩; exact c ⟨by omega, b⟩
        simp only [c, c', ite_false, Bool.false_eq_true]
      
theorem zeroFill_eq (t : SvmState) (d n : UInt64) :
    zeroFill t d n = { t with mem := fun x => if (x - d).toNat < n.toNat then 0 else t.mem x } := by
  unfold zeroFill
  rw [zeroFill_loop d n n.toNat t (Nat.le_refl _)]
  congr 1; funext x; simp

/-- The `n` bytes from `d` (wrapping) are zero; every other byte is as it was. -/
theorem zeroFill_mem (t : SvmState) (d n x : UInt64) :
    (zeroFill t d n).mem x = if (x - d).toNat < n.toNat then 0 else t.mem x := by
  rw [zeroFill_eq]

@[simp] theorem zeroFill_stackSp (t : SvmState) (d n : UInt64) : (zeroFill t d n).stackSp = t.stackSp := by
  rw [zeroFill_eq]
@[simp] theorem zeroFill_cpiHandler (t : SvmState) (d n : UInt64) : (zeroFill t d n).cpiHandler = t.cpiHandler := by
  rw [zeroFill_eq]
@[simp] theorem zeroFill_logs (t : SvmState) (d n : UInt64) : (zeroFill t d n).logs = t.logs := by
  rw [zeroFill_eq]

end LaunchpadProofs
