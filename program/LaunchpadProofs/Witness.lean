import LaunchpadProofs.Launch

/-!
# One call handler that meets every contract the launchpad's theorems assume

Every `entrypoint_…` theorem has the form "the run succeeds → the handler meets these contracts → conclusion". The
contracts are implications about successful calls, so a handler that refuses every call meets them all; that alone
says nothing. Were the contracts contradictory, or at odds with what the program's own calls need, no handler could
let a run succeed while meeting them, and every theorem would be true of no run.

This file rules that out in two parts:

* `witH`: one handler, and `witH_all`: it meets every contract the theorems take, at once (checked by the kernel).
  It answers the calls the launchpad makes as the token programs do when they succeed: SPL Token and Token-2022's
  `TransferChecked`, `Burn`, `BurnChecked`, `MintTo`, `SetAuthority` (revoking the minting authority), Token-2022's
  token-metadata `Initialize` and `UpdateAuthority`, and the System program's `Allocate` and `Assign` (lean-svm's
  model). It checks what the contracts say the programs check, refuses anything else, and on success writes exactly
  what the contracts say. It does not check signatures, PDA seeds or extensions: it shows the contracts are
  consistent and admit the program's calls, not that Agave meets them.
* `WitnessRuns.lean`: a successful run of the source entrypoint for every instruction under `witH`, on inputs
  the Rust tests recorded from LiteSVM; each run leaves the program's own accounts as the compiled program left
  them there. These runs are evaluated by Lean when the file is checked, not by the kernel.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LaunchpadProofs.Witness

open LeanSVM Kit LaunchpadProofs

/-! ## Words in memory -/

/-- `m` with the 8-byte word `v` written at `a`. -/
def w64 (m : Mem) (a v : UInt64) : Mem := (({ mem := m } : SvmState).writeU64 a v).mem

/-- An 8-byte word at `a` does not wrap. -/
abbrev Low (a : UInt64) : Prop := a ≤ 0xFFFFFFFFFFFFFFF7

/-- Two 8-byte words that do not overlap. -/
abbrev Sep (a b : UInt64) : Prop := a + 8 ≤ b ∨ b + 8 ≤ a

theorem rd_w64_same (m : Mem) (a v : UInt64) : rd (w64 m a v) a = v :=
  Kit.readU64_writeU64_same _ a v

theorem rd_w64_ne {m : Mem} {a b v : UInt64} (h : Sep a b) (ha : Low a) (hb : Low b) : rd (w64 m a v) b = rd m b :=
  Kit.readU64_writeU64_disjoint _ a b v h ha hb

theorem rd_w64_ne' {m : Mem} {a b v : UInt64} (h : Sep b a) (ha : Low a) (hb : Low b) :
    rd (w64 m a v) b = rd m b :=
  rd_w64_ne h.symm ha hb

theorem w64_out {m : Mem} {a x v : UInt64} (ha : Low a) (h : x < a ∨ a + 8 ≤ x) : w64 m a v x = m x :=
  Kit.mem_writeU64_outside _ a x v ha h

theorem out_of {x a : UInt64} (ha : Low a) (h : ¬ In x a 8) : x < a ∨ a + 8 ≤ x := by
  unfold In at h; addr_omega

/-! ## Deciding the token programs' checks -/

instance (m : Mem) (a b : UInt64) : Decidable (DelegatePath m a b) := by unfold DelegatePath; infer_instance
instance (m : Mem) (a b : UInt64) : Decidable (OwnerPath m a b) := by unfold OwnerPath; infer_instance
instance (m : Mem) (a b c : UInt64) : Decidable (AuthOk m a b c) := by unfold AuthOk; infer_instance
instance (m : Mem) (a : UInt64) : Decidable (NativeAcct m a) := by unfold NativeAcct; infer_instance
instance (m : Mem) (a : UInt64) : Decidable (Unowned m a) := by unfold Unowned; infer_instance

/-! ## `TransferChecked` -/

/-- The words a transfer writes lie apart: the two balances, the source's allowance, the two lamport words. -/
def XferApart (src dst : CpiAccountInfo) : Prop :=
  Low (src.dataPtr + tokBalance) ∧ Low (dst.dataPtr + tokBalance) ∧ Low (src.dataPtr + tokAllowance) ∧
  Low src.lamportsPtr ∧ Low dst.lamportsPtr ∧
  Sep (src.dataPtr + tokBalance) (dst.dataPtr + tokBalance) ∧ Sep (src.dataPtr + tokBalance) (src.dataPtr + tokAllowance) ∧
  Sep (dst.dataPtr + tokBalance) (src.dataPtr + tokAllowance) ∧ Sep (src.dataPtr + tokBalance) src.lamportsPtr ∧
  Sep (src.dataPtr + tokBalance) dst.lamportsPtr ∧ Sep (dst.dataPtr + tokBalance) src.lamportsPtr ∧
  Sep (dst.dataPtr + tokBalance) dst.lamportsPtr ∧ Sep (src.dataPtr + tokAllowance) src.lamportsPtr ∧
  Sep (src.dataPtr + tokAllowance) dst.lamportsPtr ∧ Sep src.lamportsPtr dst.lamportsPtr

instance (src dst : CpiAccountInfo) : Decidable (XferApart src dst) := by unfold XferApart; infer_instance

/-- What the handler checks before a transfer: the checks `XferDone` lists, and that the words it writes lie apart. -/
def XferOk (mem : Mem) (inv : CpiInvocation) (src mint dst auth : CpiAccountInfo) : Prop :=
  bytesAt mem src.dataPtr 32 = bytesAt mem mint.keyPtr 32 ∧ bytesAt mem dst.dataPtr 32 = bytesAt mem mint.keyPtr 32 ∧
  82 ≤ mint.dataLen ∧ mem (mint.dataPtr + 45) = 1 ∧ mem (mint.dataPtr + 44) = mem (inv.dataPtr + 9) ∧
  src.isWritable = true ∧ dst.isWritable = true ∧ 165 ≤ src.dataLen ∧ 165 ≤ dst.dataLen ∧
  AuthOk mem src.dataPtr auth.keyPtr (rd mem (inv.dataPtr + 1)) ∧
  (rd mem (inv.dataPtr + 1)).toNat ≤ (rd mem (src.dataPtr + tokBalance)).toNat ∧
  (rd mem (dst.dataPtr + tokBalance)).toNat + (rd mem (inv.dataPtr + 1)).toNat < 2 ^ 64 ∧
  (NativeAcct mem src.dataPtr →
    (rd mem (inv.dataPtr + 1)).toNat ≤ (rd mem src.lamportsPtr).toNat ∧
    (rd mem dst.lamportsPtr).toNat + (rd mem (inv.dataPtr + 1)).toNat < 2 ^ 64) ∧
  XferApart src dst

instance (mem : Mem) (inv : CpiInvocation) (src mint dst auth : CpiAccountInfo) :
    Decidable (XferOk mem inv src mint dst auth) := by unfold XferOk; infer_instance

/-- The memory after a transfer: the balances; if the source is native, the lamports; on the delegate path, the
allowance. -/
def xferOut (mem : Mem) (inv : CpiInvocation) (src dst auth : CpiAccountInfo) : Mem :=
  let amt := rd mem (inv.dataPtr + 1)
  let m1 := w64 (w64 mem (src.dataPtr + tokBalance) (rd mem (src.dataPtr + tokBalance) - amt))
    (dst.dataPtr + tokBalance) (rd mem (dst.dataPtr + tokBalance) + amt)
  let m2 := if NativeAcct mem src.dataPtr then
    w64 (w64 m1 src.lamportsPtr (rd mem src.lamportsPtr - amt)) dst.lamportsPtr (rd mem dst.lamportsPtr + amt)
    else m1
  if DelegatePath mem src.dataPtr auth.keyPtr then
    w64 m2 (src.dataPtr + tokAllowance) (rd mem (src.dataPtr + tokAllowance) - amt) else m2

theorem xfer_done {mem : Mem} {inv : CpiInvocation} {src mint dst auth : CpiAccountInfo}
    (g : XferOk mem inv src mint dst auth) : XferDone mem inv src mint dst auth (xferOut mem inv src dst auth) := by
  obtain ⟨b1, b2, l1, i1, d1, w1, w2, l2, l3, au, am1, am2, nat,
    lS, lD, lA, lsl, ldl, sSD, sSA, sDA, sSs, sSd, sDs, sDd, sAs, sAd, ssd⟩ := g
  refine ⟨b1, b2, l1, i1, d1, w1, w2, l2, l3, au, am1, am2, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [xferOut]
    by_cases hd : DelegatePath mem src.dataPtr auth.keyPtr <;> by_cases hn : NativeAcct mem src.dataPtr <;>
      simp only [hd, hn, ↓reduceIte] <;> simp (disch := assumption) only [rd_w64_same, rd_w64_ne, rd_w64_ne']
  · simp only [xferOut]
    by_cases hd : DelegatePath mem src.dataPtr auth.keyPtr <;> by_cases hn : NativeAcct mem src.dataPtr <;>
      simp only [hd, hn, ↓reduceIte] <;> simp (disch := assumption) only [rd_w64_same, rd_w64_ne, rd_w64_ne']
  · intro hn
    obtain ⟨n1, n2⟩ := nat hn
    refine ⟨n1, n2, ?_, ?_⟩ <;> simp only [xferOut, hn, ↓reduceIte] <;>
      by_cases hd : DelegatePath mem src.dataPtr auth.keyPtr <;> simp only [hd, ↓reduceIte] <;>
      simp (disch := assumption) only [rd_w64_same, rd_w64_ne, rd_w64_ne']
  · intro hd
    simp only [xferOut, hd, ↓reduceIte]
    by_cases hn : NativeAcct mem src.dataPtr <;> simp only [hn, ↓reduceIte] <;>
      simp (disch := assumption) only [rd_w64_same, rd_w64_ne, rd_w64_ne']
  · intro x hx
    simp only [XferMay, not_or, not_and] at hx
    obtain ⟨hS, hD, hN, -, hA⟩ := hx
    have oS := out_of lS hS; have oD := out_of lD hD; have oA := out_of lA hA
    simp only [xferOut]
    by_cases hn : NativeAcct mem src.dataPtr
    · obtain ⟨o1, o2⟩ := hN hn
      have os := out_of lsl o1; have od := out_of ldl o2
      by_cases hd : DelegatePath mem src.dataPtr auth.keyPtr <;> simp only [hd, hn, ↓reduceIte] <;>
        simp (disch := assumption) only [w64_out]
    · by_cases hd : DelegatePath mem src.dataPtr auth.keyPtr <;> simp only [hd, hn, ↓reduceIte] <;>
        simp (disch := assumption) only [w64_out]

/-! ## `Burn` and `BurnChecked` -/

/-- What the handler checks before a burn: the checks `BurnDoneX` lists, and that the words it writes lie apart. -/
def BurnOk (mem : Mem) (inv : CpiInvocation) (acct mint auth : CpiAccountInfo) : Prop :=
  bytesAt mem acct.dataPtr 32 = bytesAt mem mint.keyPtr 32 ∧
  82 ≤ mint.dataLen ∧ mem (mint.dataPtr + 45) = 1 ∧
  acct.isWritable = true ∧ mint.isWritable = true ∧ 165 ≤ acct.dataLen ∧
  (Unowned mem acct.dataPtr ∨ AuthOk mem acct.dataPtr auth.keyPtr (rd mem (inv.dataPtr + 1))) ∧
  (rd mem (inv.dataPtr + 1)).toNat ≤ (rd mem (acct.dataPtr + tokBalance)).toNat ∧
  (rd mem (inv.dataPtr + 1)).toNat ≤ (rd mem (mint.dataPtr + 36)).toNat ∧
  Low (acct.dataPtr + tokBalance) ∧ Low (mint.dataPtr + 36) ∧ Low (acct.dataPtr + tokAllowance) ∧
  Sep (acct.dataPtr + tokBalance) (mint.dataPtr + 36) ∧ Sep (acct.dataPtr + tokBalance) (acct.dataPtr + tokAllowance) ∧
  Sep (mint.dataPtr + 36) (acct.dataPtr + tokAllowance)

instance (mem : Mem) (inv : CpiInvocation) (acct mint auth : CpiAccountInfo) :
    Decidable (BurnOk mem inv acct mint auth) := by unfold BurnOk; infer_instance

/-- The memory after a burn: the balance and the supply; on the delegate path, the allowance. -/
def burnOut (mem : Mem) (inv : CpiInvocation) (acct mint auth : CpiAccountInfo) : Mem :=
  let amt := rd mem (inv.dataPtr + 1)
  let m1 := w64 (w64 mem (acct.dataPtr + tokBalance) (rd mem (acct.dataPtr + tokBalance) - amt))
    (mint.dataPtr + 36) (rd mem (mint.dataPtr + 36) - amt)
  if ¬ Unowned mem acct.dataPtr ∧ DelegatePath mem acct.dataPtr auth.keyPtr then
    w64 m1 (acct.dataPtr + tokAllowance) (rd mem (acct.dataPtr + tokAllowance) - amt) else m1

theorem burn_done {mem : Mem} {inv : CpiInvocation} {acct mint auth : CpiAccountInfo}
    (g : BurnOk mem inv acct mint auth) : BurnDoneX mem inv acct mint auth (burnOut mem inv acct mint auth) := by
  obtain ⟨b1, l1, i1, w1, w2, l2, au, am1, am2, lB, lM, lA, sBM, sBA, sMA⟩ := g
  refine ⟨b1, l1, i1, w1, w2, l2, au, am1, am2, ?_, ?_, ?_, ?_⟩
  · simp only [burnOut]
    by_cases hc : ¬ Unowned mem acct.dataPtr ∧ DelegatePath mem acct.dataPtr auth.keyPtr <;>
      (first | rw [ite_eq_left hc] | rw [ite_eq_right hc]) <;> simp (disch := assumption) only [rd_w64_same, rd_w64_ne, rd_w64_ne']
  · simp only [burnOut]
    by_cases hc : ¬ Unowned mem acct.dataPtr ∧ DelegatePath mem acct.dataPtr auth.keyPtr <;>
      (first | rw [ite_eq_left hc] | rw [ite_eq_right hc]) <;> simp (disch := assumption) only [rd_w64_same, rd_w64_ne, rd_w64_ne']
  · intro hu hd
    simp only [burnOut]; rw [ite_eq_left ⟨hu, hd⟩]
    simp (disch := assumption) only [rd_w64_same, rd_w64_ne, rd_w64_ne']
  · intro x hx
    simp only [BurnMay, not_or] at hx
    obtain ⟨hB, hM, -, hA⟩ := hx
    have oB := out_of lB hB; have oM := out_of lM hM; have oA := out_of lA hA
    simp only [burnOut]
    by_cases hc : ¬ Unowned mem acct.dataPtr ∧ DelegatePath mem acct.dataPtr auth.keyPtr <;>
      (first | rw [ite_eq_left hc] | rw [ite_eq_right hc]) <;> simp (disch := assumption) only [w64_out]

/-! ## `MintTo` -/

/-- What the handler checks before minting: the checks `MintToDone` lists. -/
def MintOk (mem : Mem) (inv : CpiInvocation) (mint dst auth : CpiAccountInfo) : Prop :=
  bytesAt mem dst.dataPtr 32 = bytesAt mem mint.keyPtr 32 ∧
  bytesAt mem mint.dataPtr 4 = ⟨#[1, 0, 0, 0]⟩ ∧ bytesAt mem (mint.dataPtr + 4) 32 = bytesAt mem auth.keyPtr 32 ∧
  mint.isWritable = true ∧ dst.isWritable = true ∧ 82 ≤ mint.dataLen ∧ 165 ≤ dst.dataLen ∧
  (rd mem (mint.dataPtr + 36)).toNat + (rd mem (inv.dataPtr + 1)).toNat < 2 ^ 64 ∧
  (rd mem (dst.dataPtr + 64)).toNat + (rd mem (inv.dataPtr + 1)).toNat < 2 ^ 64

instance (mem : Mem) (inv : CpiInvocation) (mint dst auth : CpiAccountInfo) :
    Decidable (MintOk mem inv mint dst auth) := by unfold MintOk; infer_instance

/-- The memory after minting: the supply and the destination's balance. -/
def mintOut (mem : Mem) (inv : CpiInvocation) (mint dst : CpiAccountInfo) : Mem :=
  ((({ mem := mem } : SvmState).writeU64 (mint.dataPtr + 36)
    (rd mem (mint.dataPtr + 36) + rd mem (inv.dataPtr + 1))).writeU64 (dst.dataPtr + 64)
    (rd mem (dst.dataPtr + 64) + rd mem (inv.dataPtr + 1))).mem

theorem mint_done {mem : Mem} {inv : CpiInvocation} {mint dst auth : CpiAccountInfo}
    (g : MintOk mem inv mint dst auth) : MintToDone mem inv mint dst auth (mintOut mem inv mint dst) := by
  obtain ⟨b1, b2, b3, w1, w2, l1, l2, o1, o2⟩ := g
  exact ⟨b1, b2, b3, w1, w2, l1, l2, o1, o2, rfl⟩

instance (x a : UInt64) (n : Nat) : Decidable (In x a n) := by unfold In; infer_instance

/-! ## Token metadata `Initialize` -/

/-- Bytes laid out as `E`. -/
theorem bytesAt_eq {m : Mem} {a : UInt64} {E : ByteArray}
    (h : ∀ i, i < E.size → m (a + i.toUInt64) = E.get! i) : bytesAt m a E.size = E := by
  obtain ⟨arr⟩ := E
  unfold bytesAt
  congr 1
  apply Array.ext
  · simp [ByteArray.size]
  · intro i h1 h2
    simp only [List.size_toArray, List.length_map, List.length_range] at h1
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
    have := h i (by simpa [ByteArray.size] using h1)
    rw [this]
    simp [ByteArray.get!, h2]

/-- The length of the metadata account after `Initialize`. -/
def mlen (inv : CpiInvocation) : Nat := acctLen (298 + inv.dataLen.toNat)

/-- The bytes `Initialize` installs at 234 (`MetadataInitSpec`): the entry and the zeros `acctLen` adds. -/
def metaBytes (mem : Mem) (inv : CpiInvocation) (upd mnt : CpiAccountInfo) : ByteArray :=
  metaEntry (bytesAt mem upd.keyPtr 32) (bytesAt mem mnt.keyPtr 32) (bytesAt mem (inv.dataPtr + 8) (inv.dataLen.toNat - 8)) ++
    zeros (mlen inv - (298 + inv.dataLen.toNat))

theorem acctLen_ge (n : Nat) : n ≤ acctLen n := by unfold acctLen; split <;> omega

theorem metaBytes_size {mem : Mem} {inv : CpiInvocation} {upd mnt : CpiAccountInfo} (h8 : 8 ≤ inv.dataLen.toNat) :
    (metaBytes mem inv upd mnt).size = mlen inv - 234 := by
  have := acctLen_ge (298 + inv.dataLen.toNat)
  simp only [metaBytes, metaEntry, ByteArray.size_append, le16_size, le32_size, zeros_size, bytesAt_size, mlen] at *
  omega

/-- What the handler checks before `Initialize`: the account is writable, the new length within the runtime's
10 KiB of growth, the info record does not wrap, and the two length words it writes lie apart from each other
and from the entry. -/
def MetaInitOk (mem : Mem) (inv : CpiInvocation) (md : CpiAccountInfo) : Prop :=
  md.isWritable = true ∧ mlen inv ≤ 234 + 10240 ∧ md.infoPtr.toNat + 224 < 2 ^ 64 ∧
  Low (md.lamportsPtr + 8) ∧ Low (md.infoPtr + 16) ∧ Sep (md.lamportsPtr + 8) (md.infoPtr + 16) ∧
  ((md.infoPtr + 16).toNat + 8 ≤ md.dataPtr.toNat + 234 ∨ md.dataPtr.toNat + mlen inv ≤ (md.infoPtr + 16).toNat)

instance (mem : Mem) (inv : CpiInvocation) (md : CpiAccountInfo) : Decidable (MetaInitOk mem inv md) := by
  unfold MetaInitOk; infer_instance

/-- The memory after `Initialize`: the entry at 234, and the new length in both length words. -/
def metaOut (mem : Mem) (inv : CpiInvocation) (md upd mnt : CpiAccountInfo) : Mem :=
  fun x => if In x (md.dataPtr + 234) (mlen inv - 234) then
      (metaBytes mem inv upd mnt).get! (x.toNat - (md.dataPtr + 234).toNat)
    else w64 (w64 mem (md.lamportsPtr + 8) (mlen inv).toUInt64) (md.infoPtr + 16) (mlen inv).toUInt64 x

theorem rd_congr {m m' : Mem} {p : UInt64} (h : ∀ k : UInt64, k < 8 → m' (p + k) = m (p + k)) : rd m' p = rd m p :=
  readU64_congr (s := { mem := m }) (s' := { mem := m' }) h

theorem meta_done {mem : Mem} {inv : CpiInvocation} {md upd mnt : CpiAccountInfo} (h8 : 8 ≤ inv.dataLen)
    (hLD : md.lamportsPtr.toNat + 16 ≤ md.dataPtr.toNat) (hD : md.dataPtr.toNat + 10474 < 2 ^ 64)
    (g : MetaInitOk mem inv md) :
    let m' := metaOut mem inv md upd mnt
    md.isWritable = true ∧ acctLen (298 + inv.dataLen.toNat) ≤ 234 + 10240 ∧
    (rd m' (md.lamportsPtr + 8)).toNat = acctLen (298 + inv.dataLen.toNat) ∧
    (rd m' (md.infoPtr + 16)).toNat = acctLen (298 + inv.dataLen.toNat) ∧
    bytesAt m' (md.dataPtr + 234) (acctLen (298 + inv.dataLen.toNat) - 234) =
      metaEntry (bytesAt mem upd.keyPtr 32) (bytesAt mem mnt.keyPtr 32)
        (bytesAt mem (inv.dataPtr + 8) (inv.dataLen.toNat - 8)) ++
      zeros (acctLen (298 + inv.dataLen.toNat) - (298 + inv.dataLen.toNat)) ∧
    ∀ x : UInt64, (x.toNat < md.lamportsPtr.toNat + 8 ∨
      (md.lamportsPtr.toNat + 16 ≤ x.toNat ∧ x.toNat < md.dataPtr.toNat + 234) ∨
      md.dataPtr.toNat + acctLen (298 + inv.dataLen.toNat) ≤ x.toNat) →
      (x.toNat < md.infoPtr.toNat ∨ md.infoPtr.toNat + 224 ≤ x.toNat) → m' x = mem x := by
  intro m'
  obtain ⟨w, hL, hIP, lL, lI, sLI, hI⟩ := g
  have h8' : 8 ≤ inv.dataLen.toNat := by have := UInt64.le_iff_toNat_le.mp h8; simpa using this
  have hge := acctLen_ge (298 + inv.dataLen.toNat)
  unfold mlen at hL hI
  have eD : (md.dataPtr + 234).toNat = md.dataPtr.toNat + 234 := by
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have eL : (md.lamportsPtr + 8).toNat = md.lamportsPtr.toNat + 8 := by
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have eI : (md.infoPtr + 16).toNat = md.infoPtr.toNat + 16 := by
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have nL : (acctLen (298 + inv.dataLen.toNat)).toUInt64.toNat = acctLen (298 + inv.dataLen.toNat) := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  -- outside the entry, the memory is the two length words over `mem`
  have outE : ∀ x : UInt64, ¬ In x (md.dataPtr + 234) (acctLen (298 + inv.dataLen.toNat) - 234) →
      m' x = w64 (w64 mem (md.lamportsPtr + 8) (acctLen (298 + inv.dataLen.toNat)).toUInt64) (md.infoPtr + 16)
        (acctLen (298 + inv.dataLen.toNat)).toUInt64 x := by
    intro x hx; simp only [m', metaOut, mlen, hx, ↓reduceIte]
  refine ⟨w, hL, ?_, ?_, ?_, ?_⟩
  · rw [rd_congr (m := w64 (w64 mem (md.lamportsPtr + 8) _) (md.infoPtr + 16) _) (fun k hk => outE _ (by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp only [UInt64.reduceToNat] at this
      have ek : (md.lamportsPtr + 8 + k).toNat = (md.lamportsPtr + 8).toNat + k.toNat := by rw [UInt64.toNat_add, eL]; omega
      unfold In; rw [ek, eD]; omega))]
    rw [rd_w64_ne' sLI lI lL, rd_w64_same, nL]
  · rw [rd_congr (m := w64 (w64 mem (md.lamportsPtr + 8) _) (md.infoPtr + 16) _) (fun k hk => outE _ (by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp only [UInt64.reduceToNat] at this
      have ek : (md.infoPtr + 16 + k).toNat = (md.infoPtr + 16).toNat + k.toNat := by rw [UInt64.toNat_add, eI]; omega
      unfold In; rw [ek, eD]; omega))]
    rw [rd_w64_same, nL]
  · have hs := metaBytes_size (mem := mem) (upd := upd) (mnt := mnt) h8'
    unfold mlen at hs
    rw [← hs]
    apply bytesAt_eq
    intro i hi
    rw [hs] at hi
    have ei : (md.dataPtr + 234 + i.toUInt64).toNat = md.dataPtr.toNat + 234 + i := by
      rw [UInt64.toNat_add, eD, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    have hin : In (md.dataPtr + 234 + i.toUInt64) (md.dataPtr + 234) (acctLen (298 + inv.dataLen.toNat) - 234) := by
      unfold In; rw [ei, eD]; omega
    have hx : (md.dataPtr + 234 + i.toUInt64).toNat - (md.dataPtr + 234).toNat = i := by rw [ei, eD]; omega
    simp only [m', metaOut, mlen, hin, ↓reduceIte, hx]
  · intro x h1 h2
    rw [outE x (by unfold In; rw [eD]; omega)]
    have o1 : x < md.infoPtr + 16 ∨ md.infoPtr + 16 + 8 ≤ x := by
      rcases h2 with h2 | h2
      · left; apply UInt64.lt_iff_toNat_lt.mpr; omega
      · right; apply UInt64.le_iff_toNat_le.mpr; rw [UInt64.toNat_add, eI]; simp only [UInt64.reduceToNat]; omega
    have o2 : x < md.lamportsPtr + 8 ∨ md.lamportsPtr + 8 + 8 ≤ x := by
      rcases h1 with h1 | h1 | h1
      · left; apply UInt64.lt_iff_toNat_lt.mpr; omega
      · right; apply UInt64.le_iff_toNat_le.mpr; rw [UInt64.toNat_add, eL]; simp only [UInt64.reduceToNat]; omega
      · right; apply UInt64.le_iff_toNat_le.mpr; rw [UInt64.toNat_add, eL]; simp only [UInt64.reduceToNat]; omega
    rw [w64_out lI o1, w64_out lL o2]

/-! ## Token metadata `UpdateAuthority` -/

/-- The memory after `UpdateAuthority`: the entry's update authority (32 bytes at 238) is the 32 bytes after the
discriminator. -/
def updOut (mem : Mem) (inv : CpiInvocation) (md : CpiAccountInfo) : Mem :=
  fun x => if In x (md.dataPtr + 238) 32 then mem (inv.dataPtr + 8 + (x - (md.dataPtr + 238))) else mem x

theorem upd_done {mem : Mem} {inv : CpiInvocation} {md : CpiAccountInfo} (hD : md.dataPtr.toNat + 10474 < 2 ^ 64)
    (w : md.isWritable = true) :
    md.isWritable = true ∧ bytesAt (updOut mem inv md) (md.dataPtr + 238) 32 = bytesAt mem (inv.dataPtr + 8) 32 ∧
    ∀ x : UInt64, (x.toNat < md.dataPtr.toNat + 238 ∨ md.dataPtr.toNat + 270 ≤ x.toNat) →
      (x.toNat < md.infoPtr.toNat ∨ md.infoPtr.toNat + 112 ≤ x.toNat) → (updOut mem inv md) x = mem x := by
  have eD : (md.dataPtr + 238).toNat = md.dataPtr.toNat + 238 := by
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  refine ⟨w, bytesAt_ext fun i hi => ?_, fun x h1 _ => ?_⟩
  · have ei : (md.dataPtr + 238 + i.toUInt64).toNat = md.dataPtr.toNat + 238 + i := by
      rw [UInt64.toNat_add, eD, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    have hin : In (md.dataPtr + 238 + i.toUInt64) (md.dataPtr + 238) 32 := by unfold In; rw [ei, eD]; omega
    simp only [updOut, hin, ↓reduceIte]
    congr 2
    rw [UInt64.add_comm (md.dataPtr + 238), UInt64.add_sub_cancel]
  · have : ¬ In x (md.dataPtr + 238) 32 := by unfold In; rw [eD]; omega
    simp only [updOut, this, ↓reduceIte]


/-! ## `SetAuthority(MintTokens, none)` -/

/-- What the handler checks before revoking: the checks `RevokeSpec` lists. -/
def RevokeOk (mem : Mem) (mint auth : CpiAccountInfo) : Prop :=
  mint.isWritable = true ∧ 82 ≤ mint.dataLen ∧ bytesAt mem mint.dataPtr 4 = ⟨#[1, 0, 0, 0]⟩ ∧
    bytesAt mem (mint.dataPtr + 4) 32 = bytesAt mem auth.keyPtr 32

instance (mem : Mem) (mint auth : CpiAccountInfo) : Decidable (RevokeOk mem mint auth) := by
  unfold RevokeOk; infer_instance

/-- The memory after revoking: the authority's 36 bytes (tag and key) zero. -/
def revokeOut (mem : Mem) (mint : CpiAccountInfo) : Mem :=
  fun x => if mint.dataPtr.toNat ≤ x.toNat ∧ x.toNat < mint.dataPtr.toNat + 36 then 0 else mem x

/-! ## The handler -/

/-- SPL Token and Token-2022: the seven calls the launchpad makes, each by its first data byte (the two metadata
calls by their 8-byte discriminators, whose first bytes, 0xd2 and 0xd7, are no opcode the others use). -/
def tokenH (mem : Mem) (inv : CpiInvocation) : UInt64 × Mem :=
  if 10 ≤ inv.dataLen ∧ mem inv.dataPtr = 12 then
    match inv.infos with
    | src :: mint :: dst :: auth :: _ =>
      if src.dataPtr ≠ dst.dataPtr ∧ XferOk mem inv src mint dst auth then (0, xferOut mem inv src dst auth)
      else (1, mem)
    | _ => (1, mem)
  else if 9 ≤ inv.dataLen ∧ mem inv.dataPtr = 8 then
    match inv.infos with
    | acct :: mint :: auth :: _ =>
      if BurnOk mem inv acct mint auth then (0, burnOut mem inv acct mint auth) else (1, mem)
    | _ => (1, mem)
  else if 10 ≤ inv.dataLen ∧ mem inv.dataPtr = 15 then
    match inv.infos with
    | acct :: mint :: auth :: _ =>
      if BurnOk mem inv acct mint auth ∧ mem (mint.dataPtr + 44) = mem (inv.dataPtr + 9) then
        (0, burnOut mem inv acct mint auth) else (1, mem)
    | _ => (1, mem)
  else if 9 ≤ inv.dataLen ∧ mem inv.dataPtr = 7 then
    match inv.infos with
    | mint :: dst :: auth :: _ => if MintOk mem inv mint dst auth then (0, mintOut mem inv mint dst) else (1, mem)
    | _ => (1, mem)
  else if 3 ≤ inv.dataLen ∧ mem inv.dataPtr = 6 ∧ mem (inv.dataPtr + 1) = 0 ∧ mem (inv.dataPtr + 2) = 0 then
    match inv.infos with
    | mint :: auth :: _ => if RevokeOk mem mint auth then (0, revokeOut mem mint) else (1, mem)
    | _ => (1, mem)
  else if 8 ≤ inv.dataLen ∧ rd mem inv.dataPtr = discInit then
    match inv.infos with
    | md :: upd :: mnt :: _ => if MetaInitOk mem inv md then (0, metaOut mem inv md upd mnt) else (1, mem)
    | _ => (1, mem)
  else if 40 ≤ inv.dataLen ∧ rd mem inv.dataPtr = discFreeze then
    match inv.infos with
    | md :: _ => if md.isWritable = true then (0, updOut mem inv md) else (1, mem)
    | _ => (1, mem)
  else (1, mem)

/-- The System program: `Allocate` of 0 bytes changes nothing (on a writable account with no data); everything
else as lean-svm's model. -/
def sysH (mem : Mem) (inv : CpiInvocation) : UInt64 × Mem :=
  if 12 ≤ inv.dataLen ∧ memReadU32 mem inv.dataPtr = 8 ∧ memReadU64 mem (inv.dataPtr + 4) = 0 then
    match inv.infos with
    | acc :: _ =>
      if acc.isWritable = true ∧ acc.dataLen = 0 ∧ memReadU64 mem (acc.infoPtr + 16) = 0 ∧
          memReadU64 mem (acc.lamportsPtr + 8) = 0 then (0, mem) else (1, mem)
    | [] => (1, mem)
  else defaultCpiHandler mem inv

/-- The handler: the System program, the two token programs, and nothing else. -/
def witH (mem : Mem) (inv : CpiInvocation) : UInt64 × Mem :=
  if key { mem := mem } inv.progKeyPtr = (0, 0, 0, 0) then sysH mem inv
  else if key { mem := mem } inv.progKeyPtr = tokenProgramKey ∨ key { mem := mem } inv.progKeyPtr = token2022Key then
    tokenH mem inv
  else (1, mem)

/-! ## The same handler, quicker to run -/

/-- Read through a table of byte ranges read once: inside an entry's range, the entry's byte; elsewhere `r`. -/
def look (tbl : List (UInt64 × Array UInt8)) (r : Mem) (a : UInt64) : UInt8 :=
  match tbl.find? (fun e => (a - e.1).toNat < e.2.size) with
  | some e => e.2[(a - e.1).toNat]!
  | none => r a

/-- The `n` bytes of `r` at `p`, read once. -/
def region (r : Mem) (p : UInt64) (n : Nat) : UInt64 × Array UInt8 := (p, Array.ofFn fun k : Fin n => r (p + k.val.toUInt64))

/-- Every byte of `r` the write-back may take from a writable account: its lamports and length word, its owner,
the info's length word and its data up to the length the call gives (within the runtime's 10 KiB of growth). -/
def snap (r : Mem) : List CpiAccountInfo → List (UInt64 × Array UInt8)
  | [] => []
  | i :: is =>
    if i.isWritable then
      let n := max i.dataLen.toNat (min (memReadU64 r (i.infoPtr + 16)).toNat (i.dataLen.toNat + 10240))
      region r i.lamportsPtr 16 :: region r i.ownerPtr 32 :: region r (i.infoPtr + 16) 8 :: region r i.dataPtr n ::
        snap r is
    else snap r is

theorem look_eq {tbl : List (UInt64 × Array UInt8)} {r : Mem}
    (h : ∀ e ∈ tbl, ∀ k : Nat, (hk : k < e.2.size) → e.2[k] = r (e.1 + k.toUInt64)) : look tbl r = r := by
  funext a
  unfold look
  split
  · rename_i e he
    have hp := List.find?_some he
    have hm := List.mem_of_find?_eq_some he
    simp only [decide_eq_true_eq] at hp
    rw [getElem!_pos e.2 _ hp, h e hm _ hp]
    congr 1
    rw [show (a - e.1).toNat.toUInt64 = a - e.1 from UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel]
  · rfl

theorem snap_ok (r : Mem) (infos : List CpiAccountInfo) :
    ∀ e ∈ snap r infos, ∀ k : Nat, (hk : k < e.2.size) → e.2[k] = r (e.1 + k.toUInt64) := by
  induction infos with
  | nil => intro e he; simp [snap] at he
  | cons i is ih =>
    intro e he k hk
    unfold snap at he
    split at he
    · simp only [List.mem_cons] at he
      rcases he with rfl | rfl | rfl | rfl | he
      all_goals first | (simp only [region, Array.getElem_ofFn]) | exact ih e he k hk
    · exact ih e he k hk

/-- `witH`, with each proposal's bytes that the write-back may take read once into a table (`witFast_eq`: it is
`witH`). lean-svm's write-back reads the proposal's length words on every later read of memory
(`cpiAccountWritable`), so read through `witH`'s own closures a run's cost grows exponentially in its calls. -/
def witFast (mem : Mem) (inv : CpiInvocation) : UInt64 × Mem :=
  let r := witH mem inv
  let t := snap r.2 inv.infos
  (r.1, look t r.2)

theorem witFast_eq : witFast = witH := by
  funext mem inv
  simp only [witFast, look_eq (snap_ok _ _)]

/-! ## The handler meets every contract -/

theorem low_byte (m : Mem) (p : UInt64) : (rd m p).toUInt8 = m p := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8]
  unfold rd
  rw [Kit.readU64_toNat, Kit.readU32_toNat, Kit.readU32_toNat]
  dsimp only
  have := (m p).toNat_lt
  omega

theorem witH_tok {mem : Mem} {inv : CpiInvocation} {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hK : K = tokenProgramKey ∨ K = token2022Key) (hk : key { mem := mem } inv.progKeyPtr = K) :
    witH mem inv = tokenH mem inv := by
  have h0 : key { mem := mem } inv.progKeyPtr ≠ (0, 0, 0, 0) := by
    rw [hk]; rcases hK with rfl | rfl <;> decide
  have h1 : key { mem := mem } inv.progKeyPtr = tokenProgramKey ∨ key { mem := mem } inv.progKeyPtr = token2022Key := by
    rw [hk]; exact hK
  unfold witH
  rw [ite_eq_right h0, ite_eq_left h1]

theorem witH_sys {mem : Mem} {inv : CpiInvocation} (hk : key { mem := mem } inv.progKeyPtr = (0, 0, 0, 0)) :
    witH mem inv = sysH mem inv := by
  unfold witH; rw [ite_eq_left hk]

theorem rc_one {m : Mem} (h : ((1, m) : UInt64 × Mem).1 = 0) : False := by simp at h

theorem witH_transfer (P : ByteArray → Prop) {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hK : K = tokenProgramKey ∨ K = token2022Key) : TransferSpec P witH K := by
  intro mem inv src mint dst auth rest hk hl h0 hinf hne hP hrc
  rw [witH_tok hK hk] at hrc ⊢
  have e : tokenH mem inv = if src.dataPtr ≠ dst.dataPtr ∧ XferOk mem inv src mint dst auth then
      (0, xferOut mem inv src dst auth) else (1, mem) := by
    simp [tokenH, hl, h0, hinf]
  rw [e] at hrc ⊢
  by_cases g : src.dataPtr ≠ dst.dataPtr ∧ XferOk mem inv src mint dst auth
  · rw [ite_eq_left g]; exact xfer_done g.2
  · rw [ite_eq_right g] at hrc; exact (rc_one hrc).elim

theorem witH_burn {K : UInt64 × UInt64 × UInt64 × UInt64} (hK : K = tokenProgramKey ∨ K = token2022Key) :
    TokenBurnSpec witH K := by
  intro mem inv acct mint auth rest hk hl h0 hinf hrc
  rw [witH_tok hK hk] at hrc ⊢
  have e : tokenH mem inv = if BurnOk mem inv acct mint auth then (0, burnOut mem inv acct mint auth)
      else (1, mem) := by
    simp [tokenH, hl, h0, hinf]
  rw [e] at hrc ⊢
  by_cases g : BurnOk mem inv acct mint auth
  · rw [ite_eq_left g]; exact burn_done g
  · rw [ite_eq_right g] at hrc; exact (rc_one hrc).elim

theorem witH_burnChecked (P : ByteArray → Prop) {K : UInt64 × UInt64 × UInt64 × UInt64}
    (hK : K = tokenProgramKey ∨ K = token2022Key) : TokenBurnCheckedSpec P witH K := by
  intro mem inv acct mint auth rest hk hl h0 hinf hP hrc
  rw [witH_tok hK hk] at hrc ⊢
  have e : tokenH mem inv = if BurnOk mem inv acct mint auth ∧ mem (mint.dataPtr + 44) = mem (inv.dataPtr + 9)
      then (0, burnOut mem inv acct mint auth) else (1, mem) := by
    simp [tokenH, hl, h0, hinf]
  rw [e] at hrc ⊢
  by_cases g : BurnOk mem inv acct mint auth ∧ mem (mint.dataPtr + 44) = mem (inv.dataPtr + 9)
  · rw [ite_eq_left g]; exact ⟨burn_done g.1, g.2⟩
  · rw [ite_eq_right g] at hrc; exact (rc_one hrc).elim

theorem witH_mint {K : UInt64 × UInt64 × UInt64 × UInt64} (hK : K = tokenProgramKey ∨ K = token2022Key) :
    MintToSpec witH K := by
  intro mem inv mint dst auth rest hk hl h0 hinf hrc
  rw [witH_tok hK hk] at hrc ⊢
  have e : tokenH mem inv = if MintOk mem inv mint dst auth then (0, mintOut mem inv mint dst) else (1, mem) := by
    simp [tokenH, hl, h0, hinf]
  rw [e] at hrc ⊢
  by_cases g : MintOk mem inv mint dst auth
  · rw [ite_eq_left g]; exact mint_done g
  · rw [ite_eq_right g] at hrc; exact (rc_one hrc).elim

theorem witH_revoke {K : UInt64 × UInt64 × UInt64 × UInt64} (hK : K = tokenProgramKey ∨ K = token2022Key) :
    RevokeSpec witH K := by
  intro mem inv mint auth rest hk hl h0 h1 h2 hinf hrc
  rw [witH_tok hK hk] at hrc ⊢
  have e : tokenH mem inv = if RevokeOk mem mint auth then (0, revokeOut mem mint) else (1, mem) := by
    simp [tokenH, hl, h0, h1, h2, hinf]
  rw [e] at hrc ⊢
  by_cases g : RevokeOk mem mint auth
  · rw [ite_eq_left g]; exact ⟨g.1, g.2.1, g.2.2.1, g.2.2.2, fun x => rfl⟩
  · rw [ite_eq_right g] at hrc; exact (rc_one hrc).elim

theorem witH_metaInit {K : UInt64 × UInt64 × UInt64 × UInt64} (hK : K = tokenProgramKey ∨ K = token2022Key) :
    MetadataInitSpec witH K := by
  intro mem inv md upd mnt rest hk hl hd hinf hlen hptr hLD hD hrc
  rw [witH_tok hK hk] at hrc ⊢
  have hb : mem inv.dataPtr = 210 := by rw [← low_byte mem inv.dataPtr, hd]; rfl
  have e : tokenH mem inv = if MetaInitOk mem inv md then (0, metaOut mem inv md upd mnt) else (1, mem) := by
    simp [tokenH, hl, hb, hd, hinf]
  rw [e] at hrc ⊢
  by_cases g : MetaInitOk mem inv md
  · rw [ite_eq_left g]; exact meta_done hl hLD hD g
  · rw [ite_eq_right g] at hrc; exact (rc_one hrc).elim

theorem witH_metaUpdate {K : UInt64 × UInt64 × UInt64 × UInt64} (hK : K = tokenProgramKey ∨ K = token2022Key) :
    MetadataUpdateSpec witH K := by
  intro mem inv md rest hk hl hd hinf hlast hD hrc
  rw [witH_tok hK hk] at hrc ⊢
  have hb : mem inv.dataPtr = 215 := by rw [← low_byte mem inv.dataPtr, hd]; rfl
  have h8 : 8 ≤ inv.dataLen := UInt64.le_iff_toNat_le.mpr (by have := UInt64.le_iff_toNat_le.mp hl; simp at *; omega)
  have hne : discFreeze ≠ discInit := by decide
  have e : tokenH mem inv = if md.isWritable = true then (0, updOut mem inv md) else (1, mem) := by
    simp [tokenH, hl, hb, hd, hinf, h8, hne]
  rw [e] at hrc ⊢
  by_cases g : md.isWritable = true
  · rw [ite_eq_left g]; exact upd_done hD g
  · rw [ite_eq_right g] at hrc; exact (rc_one hrc).elim

theorem witH_allocZero : AllocateZeroSpec witH := by
  intro mem inv acc rest hk hl h0 h1 h2 h3 h4 hinf hrc x hx
  rw [witH_sys hk] at hrc ⊢
  have h32 : memReadU32 mem inv.dataPtr = 8 := by
    unfold memReadU32; simp only [h0, h1, h2, h3]; decide
  have e : sysH mem inv = if acc.isWritable = true ∧ acc.dataLen = 0 ∧ memReadU64 mem (acc.infoPtr + 16) = 0 ∧
      memReadU64 mem (acc.lamportsPtr + 8) = 0 then (0, mem) else (1, mem) := by
    simp only [sysH, hinf]
    rw [ite_eq_left ⟨hl, h32, h4⟩]
  rw [e]
  split <;> rfl

theorem witH_alloc : AllocateSpec witH := by
  intro mem inv acc rest hk hl hop hinf hIL hLD hD hrc
  rw [witH_sys hk] at hrc ⊢
  by_cases hz : memReadU64 mem (inv.dataPtr + 4) = 0
  · have e : sysH mem inv = if acc.isWritable = true ∧ acc.dataLen = 0 ∧ memReadU64 mem (acc.infoPtr + 16) = 0 ∧
        memReadU64 mem (acc.lamportsPtr + 8) = 0 then (0, mem) else (1, mem) := by
      simp only [sysH, hinf]
      rw [ite_eq_left ⟨hl, hop, hz⟩]
    rw [e] at hrc ⊢
    by_cases g : acc.isWritable = true ∧ acc.dataLen = 0 ∧ memReadU64 mem (acc.infoPtr + 16) = 0 ∧
        memReadU64 mem (acc.lamportsPtr + 8) = 0
    · rw [ite_eq_left g]
      obtain ⟨w, d0, i0, l0⟩ := g
      refine ⟨w, d0, by rw [hz]; decide, i0.trans hz.symm, l0.trans hz.symm, fun i hi => ?_, fun _ _ _ _ => rfl⟩
      rw [hz] at hi; simp at hi
    · rw [ite_eq_right g] at hrc; exact (rc_one hrc).elim
  · have e : sysH mem inv = defaultCpiHandler mem inv := by
      unfold sysH
      rw [ite_eq_right (fun c => hz c.2.2)]
    rw [e] at hrc ⊢
    exact defaultCpiHandler_allocate mem inv acc rest hk hl hop hinf hIL hLD hD hrc

theorem witH_assign : AssignSpec witH := by
  intro mem inv acc rest hk hl hop hinf h1 h2 hrc
  rw [witH_sys hk] at hrc ⊢
  have e : sysH mem inv = defaultCpiHandler mem inv := by
    unfold sysH
    rw [ite_eq_right (fun c => by rw [hop] at c; exact absurd c.2.1 (by decide))]
  rw [e] at hrc ⊢
  exact defaultCpiHandler_assign mem inv acc rest hk hl hop hinf h1 h2 hrc

/-- **The contracts are consistent.** One handler meets every contract the launchpad's theorems take of the token
programs and the System program, for both token programs and every mint policy `P`; `WitnessRuns.lean` runs every
instruction successfully under it. -/
theorem witH_all :
    (∀ P, TransferSpec P witH tokenProgramKey) ∧ (∀ P, TransferSpec P witH token2022Key) ∧
    TokenBurnSpec witH tokenProgramKey ∧ TokenBurnSpec witH token2022Key ∧
    (∀ P, TokenBurnCheckedSpec P witH tokenProgramKey) ∧ (∀ P, TokenBurnCheckedSpec P witH token2022Key) ∧
    MintToSpec witH tokenProgramKey ∧ MintToSpec witH token2022Key ∧
    RevokeSpec witH token2022Key ∧ MetadataInitSpec witH token2022Key ∧ MetadataUpdateSpec witH token2022Key ∧
    AllocateZeroSpec witH ∧ AllocateSpec witH ∧ AssignSpec witH :=
  ⟨fun P => witH_transfer P (.inl rfl), fun P => witH_transfer P (.inr rfl), witH_burn (.inl rfl),
   witH_burn (.inr rfl), fun P => witH_burnChecked P (.inl rfl), fun P => witH_burnChecked P (.inr rfl),
   witH_mint (.inl rfl), witH_mint (.inr rfl), witH_revoke (.inr rfl), witH_metaInit (.inr rfl),
   witH_metaUpdate (.inr rfl), witH_allocZero, witH_alloc, witH_assign⟩

end LaunchpadProofs.Witness
