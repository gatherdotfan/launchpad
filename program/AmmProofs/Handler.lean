import AmmProofs.Deployed

/-!
# One call handler that meets every assumption the AMM's theorems make of the runtime

`ammH_all`: the handler `ammH` has the three properties `Spec.Amm.amm_refines_cpi` assumes (`CpiSeesContents`,
`CpiLensBounded`, `CpiKeepsLens`) and the five token and System specs `AmmProofs.Deployed.bytecode_ok` adds. So the
assumptions are consistent, and they admit a runtime under which the calls the AMM makes succeed: `ammH` answers
them as the System and SPL Token programs do when they succeed.

* System `Allocate` of 0 bytes (data `[8, 0, 0, 0]` and a zero space): succeeds and changes nothing;
* SPL Token or Token-2022 `TransferChecked` (12), `MintTo` (7), `Burn` (8): checks what the token program checks of
  the accounts' data (the accounts belong to the mint passed, the owner or mint authority is the authority passed,
  the decimals, the balances, the writable flags, the lengths), refuses a transfer from an account to itself, and
  moves exactly the amount between the two words it changes;
* everything else: refused, memory handed back.

It reads the program id and the instruction data only through their bytes, accounts only in the input region, and
refuses unless every account info it uses points where the runtime serializes an account. It does not check
signatures or PDA seeds, frozen accounts, delegates or Token-2022's extensions, and it is not Agave: it shows the
assumptions are not empty and do not force anything absurd, not that Agave meets them (that is argued from Agave's
code in `AmmSpec/Amm/AmmFinal.lean`). `bytecode_succeeds_ammH`: under it, a run of the build that exits with 0 is a
successful run of the source with the same account bytes, on every input `AmmIx` lists.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace AmmProofs.Handler
open Spec LeanSVM LeanSVM.CPI Kit

/-- What `Spec.infoView` gives: key, lamports, data length, data, owner pointers; signer, writable. -/
abbrev IV := UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × Bool × Bool

/-- Laid out as the runtime serializes an account: owner, lamports, data at their offsets from the key, the key in
the input region with 32 MiB before the end of memory, at most 10 MiB of data. -/
def okV (v : IV) : Prop :=
  v.2.2.2.2.1 = v.1 + 32 ∧ v.2.1 = v.1 + 64 ∧ v.2.2.2.1 = v.1 + 80 ∧ 17179869184 ≤ v.1.toNat ∧
    v.1.toNat + 33554432 < 18446744073709551616 ∧ v.2.2.1.toNat ≤ 10485760
instance (v : IV) : Decidable (okV v) := by unfold okV; infer_instance

/-- The input region of `m`, zero below it. -/
def inR (m : Mem) : Mem := fun a => if 17179869184 ≤ a.toNat then m a else 0

/-- The `n` bytes at `p`, moved to address 0, zero past them. -/
def reloc (m : Mem) (p : UInt64) (n : Nat) : Mem := fun a => if a.toNat < n then m (p + a) else 0

/-- What the token program checks of a `TransferChecked` (as `Kit.TransferCheckedDone`), and no self-transfer. -/
def TcOk (r : Mem) (amt : UInt64) (dec : UInt8) (s mi d a : IV) : Prop :=
  okV s ∧ okV mi ∧ okV d ∧ okV a ∧ s.2.2.2.1 ≠ d.2.2.2.1 ∧
  Kit.bytesAt r s.2.2.2.1 32 = Kit.bytesAt r mi.1 32 ∧ Kit.bytesAt r d.2.2.2.1 32 = Kit.bytesAt r mi.1 32 ∧
  Kit.bytesAt r (s.2.2.2.1 + 32) 32 = Kit.bytesAt r a.1 32 ∧ r (mi.2.2.2.1 + 44) = dec ∧
  s.2.2.2.2.2.2 = true ∧ d.2.2.2.2.2.2 = true ∧ 165 ≤ s.2.2.1 ∧ 165 ≤ d.2.2.1 ∧
  amt.toNat ≤ (rd r (s.2.2.2.1 + 64)).toNat ∧ (rd r (d.2.2.2.1 + 64)).toNat + amt.toNat < 2 ^ 64
instance (r : Mem) (amt : UInt64) (dec : UInt8) (s mi d a : IV) : Decidable (TcOk r amt dec s mi d a) := by
  unfold TcOk; infer_instance

/-- What the token program checks of a `MintTo` (as `Kit.MintToDone`). -/
def MtOk (r : Mem) (amt : UInt64) (mi d a : IV) : Prop :=
  okV mi ∧ okV d ∧ okV a ∧
  Kit.bytesAt r d.2.2.2.1 32 = Kit.bytesAt r mi.1 32 ∧ Kit.bytesAt r mi.2.2.2.1 4 = ⟨#[1, 0, 0, 0]⟩ ∧
  Kit.bytesAt r (mi.2.2.2.1 + 4) 32 = Kit.bytesAt r a.1 32 ∧
  mi.2.2.2.2.2.2 = true ∧ d.2.2.2.2.2.2 = true ∧ 82 ≤ mi.2.2.1 ∧ 165 ≤ d.2.2.1 ∧
  (rd r (mi.2.2.2.1 + 36)).toNat + amt.toNat < 2 ^ 64 ∧ (rd r (d.2.2.2.1 + 64)).toNat + amt.toNat < 2 ^ 64
instance (r : Mem) (amt : UInt64) (mi d a : IV) : Decidable (MtOk r amt mi d a) := by unfold MtOk; infer_instance

/-- What the token program checks of a `Burn` (as `Kit.BurnDone`). -/
def BnOk (r : Mem) (amt : UInt64) (ac mi a : IV) : Prop :=
  okV ac ∧ okV mi ∧ okV a ∧
  Kit.bytesAt r ac.2.2.2.1 32 = Kit.bytesAt r mi.1 32 ∧ Kit.bytesAt r (ac.2.2.2.1 + 32) 32 = Kit.bytesAt r a.1 32 ∧
  ac.2.2.2.2.2.2 = true ∧ mi.2.2.2.2.2.2 = true ∧ 165 ≤ ac.2.2.1 ∧ 82 ≤ mi.2.2.1 ∧
  amt.toNat ≤ (rd r (ac.2.2.2.1 + 64)).toNat ∧ amt.toNat ≤ (rd r (mi.2.2.2.1 + 36)).toNat
instance (r : Mem) (amt : UInt64) (ac mi a : IV) : Decidable (BnOk r amt ac mi a) := by unfold BnOk; infer_instance

/-- Refused (`none`), accepted with no change (`some none`), or accepted with two words written. -/
abbrev Plan := Option (Option (UInt64 × UInt64 × UInt64 × UInt64))

def tcPlan (r : Mem) (amt : UInt64) (dec : UInt8) (dl : UInt64) (s mi d a : IV) : Plan :=
  if 10 ≤ dl ∧ TcOk r amt dec s mi d a then
    some (some (s.2.2.2.1 + 64, rd r (s.2.2.2.1 + 64) - amt, d.2.2.2.1 + 64, rd r (d.2.2.2.1 + 64) + amt))
  else none

def mtPlan (r : Mem) (amt : UInt64) (mi d a : IV) : Plan :=
  if MtOk r amt mi d a then
    some (some (mi.2.2.2.1 + 36, rd r (mi.2.2.2.1 + 36) + amt, d.2.2.2.1 + 64, rd r (d.2.2.2.1 + 64) + amt))
  else none

def bnPlan (r : Mem) (amt : UInt64) (ac mi a : IV) : Plan :=
  if BnOk r amt ac mi a then
    some (some (ac.2.2.2.1 + 64, rd r (ac.2.2.2.1 + 64) - amt, mi.2.2.2.1 + 36, rd r (mi.2.2.2.1 + 36) - amt))
  else none

def tc4 (r : Mem) (amt : UInt64) (dec : UInt8) (dl : UInt64) : List IV → Plan
  | s :: mi :: d :: a :: _ => tcPlan r amt dec dl s mi d a
  | _ => none

def mt3 (r : Mem) (amt : UInt64) : List IV → Plan
  | mi :: d :: a :: _ => mtPlan r amt mi d a
  | _ => none

def bn3 (r : Mem) (amt : UInt64) : List IV → Plan
  | ac :: mi :: a :: _ => bnPlan r amt ac mi a
  | _ => none

/-- The decision, from the program id `K`, the data `d` (moved to 0) and its length `dl`, the input region `r` and
the account infos' views. -/
def plan (K : UInt64 × UInt64 × UInt64 × UInt64) (d : Mem) (dl : UInt64) (r : Mem) (vs : List IV) : Plan :=
  if K = (0, 0, 0, 0) then
    if 12 ≤ dl ∧ d 0 = 8 ∧ d 1 = 0 ∧ d 2 = 0 ∧ d 3 = 0 ∧ rd d 4 = 0 ∧ vs ≠ [] then some none else none
  else if (K = tokenProgramKey ∨ K = token2022Key) ∧ 9 ≤ dl then
    if d 0 = 12 then tc4 r (rd d 1) (d 9) dl vs
    else if d 0 = 7 then mt3 r (rd d 1) vs
    else if d 0 = 8 then bn3 r (rd d 1) vs
    else none
  else none

def out (m : Mem) : Plan → UInt64 × Mem
  | none => (1, m)
  | some none => (0, m)
  | some (some (a1, v1, a2, v2)) => (0, M.w64 (M.w64 m a1 v1) a2 v2)

/-- The handler. -/
def ammH (m : Mem) (inv : CpiInvocation) : UInt64 × Mem :=
  out m (plan (key { mem := reloc m inv.progKeyPtr 32 } 0) (reloc m inv.dataPtr inv.dataLen.toNat) inv.dataLen
    (inR m) (inv.infos.map infoView))

/-! ## Reading through the masks -/

theorem bytesAt_get' {m1 m2 : UInt64 → UInt8} {p1 p2 : UInt64} {n : Nat}
    (h : Spec.bytesAt m1 p1 n = Spec.bytesAt m2 p2 n) (i : Nat) (hi : i < n) :
    m1 (p1 + UInt64.ofNat i) = m2 (p2 + UInt64.ofNat i) := by
  have := congrArg (fun l => l[i]?) h
  simpa [Spec.bytesAt, hi] using this

theorem decode_lens' (m : UInt64 → UInt8) : ∀ (n : Nat) (p : UInt64),
    newLens m (decodeCpiInfos m p n) = (decodeCpiInfos m p n).map (·.dataLen)
  | 0, _ => rfl
  | n + 1, p => by
    simp only [decodeCpiInfos, newLens, List.map_cons, List.cons.injEq, true_and]
    exact decode_lens' m n (p + 56)

theorem reloc_eq {m1 m2 : Mem} {p1 p2 : UInt64} {n : Nat} (h : Spec.bytesAt m1 p1 n = Spec.bytesAt m2 p2 n) :
    reloc m1 p1 n = reloc m2 p2 n := by
  funext a; unfold reloc; split
  · rename_i ha
    have := bytesAt_get' h a.toNat ha
    simpa using this
  · rfl

theorem rd_shift (m : Mem) (p x : UInt64) : rd (fun a => m (p + a)) x = rd m (p + x) := by
  unfold rd SvmState.readU64 SvmState.readU32; simp only [UInt64.add_assoc]

theorem rd_reloc {m : Mem} {p x : UInt64} {n : Nat} (h : x.toNat + 8 ≤ n) : rd (reloc m p n) x = rd m (p + x) := by
  rw [← rd_shift]; unfold rd
  apply Kit.readU64_congr
  intro k hk
  show reloc m p n (x + k) = m (p + (x + k))
  unfold reloc
  have hk' := UInt64.lt_iff_toNat_lt.mp hk
  have : (x + k).toNat < n := by
    rw [UInt64.toNat_add]; have := Nat.mod_le (x.toNat + k.toNat) (2 ^ 64); simp at hk'; omega
  rw [if_pos this]

theorem reloc_at {m : Mem} {p x : UInt64} {n : Nat} (h : x.toNat < n) : reloc m p n x = m (p + x) := by
  unfold reloc; rw [if_pos h]

theorem key_reloc (m : Mem) (p : UInt64) : key { mem := reloc m p 32 } 0 = key { mem := m } p := by
  unfold key
  have r : ∀ x : UInt64, x.toNat + 8 ≤ 32 → ({ mem := reloc m p 32 } : SvmState).readU64 x = rd m (p + x) :=
    fun x hx => rd_reloc hx
  rw [r 0 (by decide), show (0 : UInt64) + 8 = 8 from rfl, show (0 : UInt64) + 16 = 16 from rfl,
    show (0 : UInt64) + 24 = 24 from rfl, r 8 (by decide), r 16 (by decide), r 24 (by decide), UInt64.add_zero]
  rfl

theorem inR_at {m : Mem} {a : UInt64} (h : 17179869184 ≤ a.toNat) : inR m a = m a := by
  unfold inR; rw [if_pos h]

theorem rd_inR {m : Mem} {a : UInt64} (h1 : 17179869184 ≤ a.toNat) (h2 : a.toNat + 8 ≤ 2 ^ 64) :
    rd (inR m) a = rd m a := by
  unfold rd; apply Kit.readU64_congr; intro k hk
  show inR m (a + k) = m (a + k)
  apply inR_at
  have hk' := UInt64.lt_iff_toNat_lt.mp hk; simp at hk'
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega

theorem bytesAt_inR {m : Mem} {a : UInt64} {n : Nat} (h1 : 17179869184 ≤ a.toNat) (h2 : a.toNat + n ≤ 2 ^ 64) :
    Kit.bytesAt (inR m) a n = Kit.bytesAt m a n := by
  unfold Kit.bytesAt
  congr 2
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  apply inR_at
  rw [UInt64.toNat_add]
  have e : (i.toUInt64).toNat = i := by
    show (UInt64.ofNat i).toNat = i
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [e, Nat.mod_eq_of_lt (by omega)]; omega

/-! ## Where an account's fields lie -/

theorem okV_key {v : IV} (h : okV v) : 17179869184 ≤ v.1.toNat ∧ v.1.toNat + 32 ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, h1, h2, -⟩ := h; constructor <;> omega

theorem okV_dat {v : IV} (h : okV v) : (v.2.2.2.1).toNat = v.1.toNat + 80 := by
  obtain ⟨-, -, hd, h1, h2, -⟩ := h
  rw [hd, UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)

theorem okV_d0 {v : IV} (h : okV v) : 17179869184 ≤ (v.2.2.2.1).toNat ∧ (v.2.2.2.1).toNat + 32 ≤ 2 ^ 64 := by
  have := okV_dat h; obtain ⟨-, -, -, h1, h2, -⟩ := h; constructor <;> omega

theorem okV_dc {v : IV} (h : okV v) {c : UInt64} {n : Nat} (hc : c.toNat + n ≤ 16777216) :
    17179869184 ≤ (v.2.2.2.1 + c).toNat ∧ (v.2.2.2.1 + c).toNat + n ≤ 2 ^ 64 ∧
      (v.2.2.2.1 + c).toNat = v.1.toNat + 80 + c.toNat := by
  have := okV_dat h; obtain ⟨-, -, -, h1, h2, -⟩ := h
  have e : (v.2.2.2.1 + c).toNat = v.1.toNat + 80 + c.toNat := by
    rw [UInt64.toNat_add, this]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, e⟩ <;> omega

/-! ## Which words a plan writes: inside a writable account's data -/

/-- `a` is `c` bytes into the data of a writable info of `infos` with at least `c + 8` bytes of data, laid out as
the runtime serializes accounts. -/
def W (infos : List CpiAccountInfo) (a : UInt64) : Prop :=
  ∃ x ∈ infos, ∃ c : UInt64, a = x.dataPtr + c ∧ x.isWritable = true ∧ c.toNat + 8 ≤ x.dataLen.toNat ∧
    okV (infoView x)

theorem le_toNat {a : UInt64} {n : Nat} (hn : n < 2 ^ 64) (h : (OfNat.ofNat n : UInt64) ≤ a) : n ≤ a.toNat := by
  have := UInt64.le_iff_toNat_le.mp h
  have e : (OfNat.ofNat n : UInt64).toNat = n := by
    show (UInt64.ofNat n).toNat = n; rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hn
  omega

theorem W_of {infos : List CpiAccountInfo} {x : CpiAccountInfo} (hx : x ∈ infos) (c : UInt64) {n : Nat}
    (hw : x.isWritable = true) (hl : (OfNat.ofNat n : UInt64) ≤ x.dataLen) (hcn : c.toNat + 8 ≤ n) (hn : n < 2 ^ 64)
    (hok : okV (infoView x)) : W infos (x.dataPtr + c) :=
  ⟨x, hx, c, rfl, hw, by have := le_toNat hn hl; omega, hok⟩

theorem plan_shape {K : UInt64 × UInt64 × UInt64 × UInt64} {d r : Mem} {dl : UInt64} {infos : List CpiAccountInfo}
    {a1 v1 a2 v2 : UInt64} (h : plan K d dl r (infos.map infoView) = some (some (a1, v1, a2, v2))) :
    W infos a1 ∧ W infos a2 := by
  unfold plan at h
  split at h
  · split at h <;> simp at h
  · split at h
    · split at h
      · rcases infos with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, rest⟩⟩⟩⟩ <;> simp only [List.map_cons, List.map_nil, tc4, reduceCtorEq] at h
        unfold tcPlan at h
        split at h
        · rename_i hc
          obtain ⟨-, hs, -, hd, -, -, -, -, -, -, ws, wd, ls, ld, -, -⟩ := hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl, -⟩ := h
          exact ⟨W_of (by simp) 64 ws ls (by decide) (by decide) hs, W_of (by simp) 64 wd ld (by decide) (by decide) hd⟩
        · simp at h
      · split at h
        · rcases infos with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩ <;> simp only [List.map_cons, List.map_nil, mt3, reduceCtorEq] at h
          unfold mtPlan at h
          split at h
          · rename_i hc
            obtain ⟨hmi, hd, -, -, -, -, wmi, wd, lmi, ld, -, -⟩ := hc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, rfl, -⟩ := h
            exact ⟨W_of (by simp) 36 wmi lmi (by decide) (by decide) hmi, W_of (by simp) 64 wd ld (by decide) (by decide) hd⟩
          · simp at h
        · split at h
          · rcases infos with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩ <;> simp only [List.map_cons, List.map_nil, bn3, reduceCtorEq] at h
            unfold bnPlan at h
            split at h
            · rename_i hc
              obtain ⟨hac, hmi, -, -, -, wac, wmi, lac, lmi, -, -⟩ := hc
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -, rfl, -⟩ := h
              exact ⟨W_of (by simp) 64 wac lac (by decide) (by decide) hac, W_of (by simp) 36 wmi lmi (by decide) (by decide) hmi⟩
            · simp at h
          · simp at h
    · simp at h

theorem W_reg {infos : List CpiAccountInfo} {a : UInt64} (h : W infos a) :
    17179869184 ≤ a.toNat ∧ a.toNat + 8 ≤ 2 ^ 64 := by
  obtain ⟨x, -, c, rfl, -, hc, hok⟩ := h
  have hl : x.dataLen.toNat ≤ 10485760 := hok.2.2.2.2.2
  have := okV_dc hok (c := c) (n := 8) (by omega)
  simp only [infoView] at this
  exact ⟨this.1, this.2.1⟩

/-! ## The length words: a writable account's data never reaches another account's length word -/

theorem acctW {p : Mem} {x : CpiAccountInfo} {c : UInt64} {j : Nat} (hw : x.isWritable = true)
    (hl : x.dataLen.toNat ≤ 10485760) (hc : c.toNat + 8 ≤ x.dataLen.toNat) (hj : j < 8) :
    cpiAccountWritable p x (x.dataPtr + c + UInt64.ofNat j) = true := by
  unfold cpiAccountWritable
  have e : x.dataPtr + c + UInt64.ofNat j - x.dataPtr = c + UInt64.ofNat j := by
    rw [UInt64.add_assoc, UInt64.add_comm x.dataPtr, UInt64.add_sub_cancel]
  have ej : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have ecj : (c + UInt64.ofNat j).toNat = c.toNat + j := by
    rw [UInt64.toNat_add, ej]; exact Nat.mod_eq_of_lt (by omega)
  simp only [hw, Bool.not_true, Bool.false_eq_true, ite_false, e, Bool.or_eq_true, decide_eq_true_eq]
  right
  rw [UInt64.lt_iff_toNat_lt, ecj]
  split
  · split
    · rename_i h1 h2; have := UInt64.lt_iff_toNat_lt.mp h1; omega
    · rw [UInt64.toNat_add]; simp; omega
  · omega

theorem noHit {m p : Mem} {infos : List CpiAccountInfo} {i : CpiAccountInfo} {a : UInt64}
    (hW : W infos a) (hS : ∀ j ∈ infos, SerialInfo j) (hown : OwnLenWord m p infos i)
    {k : UInt64} (hk : k < 8) : ∀ j < 8, i.lamportsPtr + 8 + k ≠ a + UInt64.ofNat j := by
  obtain ⟨x, hx, c, rfl, hw, hc, hok⟩ := hW
  have hlen : x.dataLen.toNat ≤ 10485760 := hok.2.2.2.2.2
  intro j hj e
  by_cases hl : x.lamportsPtr = i.lamportsPtr
  · obtain ⟨-, xl, xd, -, -, -⟩ := hS x hx
    rw [← hl, xl, xd] at e
    have := congrArg UInt64.toNat e
    have hk' := UInt64.lt_iff_toNat_lt.mp hk
    have ej : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    simp only [UInt64.toNat_add, ej] at this
    simp at hk' this
    have := x.keyPtr.toNat_lt
    omega
  · have hf := hown.2 x hx hl k hk
    rw [e, acctW hw hlen hc hj] at hf
    exact absurd hf (by decide)

theorem mw64_skip {m : Mem} {a v y : UInt64} (h : ∀ j < 8, y ≠ a + UInt64.ofNat j) : M.w64 m a v y = m y :=
  Spec.mem_w64_far ({ mem := m } : SvmState) a y v h

/-- A successful answer of `ammH` leaves every length word of a laid-out account as it was. -/
theorem ammH_keeps {m : Mem} {inv : CpiInvocation} {i : CpiAccountInfo}
    (hrc : (ammH m inv).1 = 0) (hS : ∀ j ∈ inv.infos, SerialInfo j)
    (hown : OwnLenWord m (ammH m inv).2 inv.infos i) (k : UInt64) (hk : k < 8) :
    (ammH m inv).2 (i.lamportsPtr + 8 + k) = m (i.lamportsPtr + 8 + k) := by
  unfold ammH at *
  generalize hp : plan _ _ _ _ _ = P at *
  rcases P with _ | _ | ⟨a1, v1, a2, v2⟩
  · simp [out] at hrc
  · rfl
  · obtain ⟨w1, w2⟩ := plan_shape hp
    simp only [out] at hown ⊢
    rw [mw64_skip (noHit w2 hS hown hk), mw64_skip (noHit w1 hS hown hk)]

/-! ## The three hypotheses of `amm_refines_cpi` -/

/-- As `Spec.Amm.CpiKeepsLens` (AmmSpec/Amm/DepLemmas.lean), but for every call, not only token transfers. -/
theorem ammH_keepsLens : ∀ m inv, (ammH m inv).1 = 0 → (∀ j ∈ inv.infos, SerialInfo j) → ∀ i ∈ inv.infos,
    i.isWritable = true → OwnLenWord m (ammH m inv).2 inv.infos i → ∀ k : UInt64, k < 8 →
    (ammH m inv).2 (i.lamportsPtr + 8 + k) = m (i.lamportsPtr + 8 + k) :=
  fun _ _ hrc hS _ _ _ hown k hk => ammH_keeps hrc hS hown k hk

/-- As `Spec.Amm.CpiLensBounded` (AmmSpec/Amm/CpiLen.lean). -/
theorem ammH_lensBounded : ∀ m inv, (ammH m inv).1 = 0 → (∀ j ∈ inv.infos, SerialInfo j) → ∀ i ∈ inv.infos,
    i.isWritable = true → OwnLenWord m (ammH m inv).2 inv.infos i → i.dataLen.toNat ≤ 10485760 →
    (memReadU64 (ammH m inv).2 (i.lamportsPtr + 8)).toNat ≤ 10485760 := by
  intro m inv hrc hS i _ _ hown hl
  have e : memReadU64 (ammH m inv).2 (i.lamportsPtr + 8) = memReadU64 m (i.lamportsPtr + 8) :=
    Kit.readU64_congr (s := { mem := m }) (s' := { mem := (ammH m inv).2 }) fun k hk => ammH_keeps hrc hS hown k hk
  rw [e, hown.1]; exact hl

theorem ammH_sees : CpiSeesContents ammH := by
  intro m1 m2 ix1 ip1 il1 sp1 sl1 ix2 ip2 il2 sp2 sl2; dsimp only; intro hag hv hser hs2
  have L1 := decode_lens' m1 il1.toNat ip1
  have L2 := decode_lens' m2 il2.toNat ip2
  change newLens m1 (decodeCpiInvocation m1 ix1 ip1 il1 sp1 sl1).infos = _ at L1
  change newLens m2 (decodeCpiInvocation m2 ix2 ip2 il2 sp2 sl2).infos = _ at L2
  change _ = (decodeCpiInvocation m1 ix1 ip1 il1 sp1 sl1).infos.map (·.dataLen) at L1
  change _ = (decodeCpiInvocation m2 ix2 ip2 il2 sp2 sl2).infos.map (·.dataLen) at L2
  generalize decodeCpiInvocation m1 ix1 ip1 il1 sp1 sl1 = I1 at *
  generalize decodeCpiInvocation m2 ix2 ip2 il2 sp2 sl2 = I2 at *
  have hA : Agree m1 m2 := fun x hx => hag x (by have := UInt64.le_iff_toNat_le.mp hx; simpa [inputStart] using this)
  have hpk : Spec.bytesAt m1 I1.progKeyPtr 32 = Spec.bytesAt m2 I2.progKeyPtr 32 := congrArg (fun x => x.1) hv
  have hinfo : I1.infos.map infoView = I2.infos.map infoView := congrArg (fun x => x.2.2.2.1) hv
  have hdata : Spec.bytesAt m1 I1.dataPtr I1.dataLen.toNat = Spec.bytesAt m2 I2.dataPtr I2.dataLen.toNat :=
    congrArg (fun x => x.2.2.1) hv
  have hdl : I1.dataLen = I2.dataLen := by
    have := congrArg List.length hdata; simp [Spec.bytesAt] at this; exact UInt64.toNat_inj.mp this
  have hlens : I1.infos.map (·.dataLen) = I2.infos.map (·.dataLen) := by
    have := congrArg (List.map (fun v => v.2.2.1)) hinfo
    simp only [List.map_map] at this; exact this
  have hK : key { mem := reloc m1 I1.progKeyPtr 32 } 0 = key { mem := reloc m2 I2.progKeyPtr 32 } 0 := by
    rw [reloc_eq hpk]
  have hD : reloc m1 I1.dataPtr I1.dataLen.toNat = reloc m2 I2.dataPtr I2.dataLen.toNat := by
    rw [← hdl] at hdata ⊢; exact reloc_eq hdata
  have hR : inR m1 = inR m2 := by
    funext a; unfold inR; split
    · rename_i ha; exact hag a (by simpa [inputStart] using ha)
    · rfl
  have hP : plan (key { mem := reloc m1 I1.progKeyPtr 32 } 0) (reloc m1 I1.dataPtr I1.dataLen.toNat) I1.dataLen
      (inR m1) (I1.infos.map infoView) = plan (key { mem := reloc m2 I2.progKeyPtr 32 } 0)
      (reloc m2 I2.dataPtr I2.dataLen.toNat) I2.dataLen (inR m2) (I2.infos.map infoView) := by
    rw [hK, hD, hdl, hR, hinfo]
  unfold ammH
  rw [← hP]
  generalize hp : plan _ _ _ _ (I1.infos.map infoView) = P
  rcases P with _ | _ | ⟨a1, v1, a2, v2⟩
  · exact ⟨rfl, hag, by simp only [out]; rw [L1, L2, hlens]⟩
  · exact ⟨rfl, hag, by simp only [out]; rw [L1, L2, hlens]⟩
  · obtain ⟨w1, w2⟩ := plan_shape hp
    have r1 := W_reg w1
    have r2 := W_reg w2
    refine ⟨rfl, fun a ha => agree_w64 rfl rfl (agree_w64 rfl rfl hA) a
      (UInt64.le_iff_toNat_le.mpr (by simpa [inputStart] using ha)), ?_⟩
    simp only [out]
    have keep : ∀ (m : UInt64 → UInt8) (l : List CpiAccountInfo),
        (∀ i ∈ l, i.infoPtr.toNat + 24 ≤ inputStart.toNat) →
        newLens (M.w64 (M.w64 m a1 v1) a2 v2) l = newLens m l := by
      intro m l hl
      apply List.map_congr_left; intro i hi
      have hi' := hl i hi
      have far : ∀ q : UInt64, 17179869184 ≤ q.toNat → q.toNat + 8 ≤ 2 ^ 64 → Far (i.infoPtr + 16) 8 q 8 := by
        intro q hq1 hq2
        refine ⟨Or.inl ?_, ?_, hq2⟩ <;> rw [UInt64.toNat_add] <;> simp only [inputStart, UInt64.reduceToNat] at * <;> omega
      rw [r64w64_far (far _ r2.1 r2.2), r64w64_far (far _ r1.1 r1.2)]
    rw [keep m1 _ (fun i hi => (hser i hi).2.2.2.2.2), keep m2 _ hs2, L1, L2, hlens]

/-! ## The four token and system specs of `bytecode_ok` -/

theorem dl_facts {dl : UInt64} {n : Nat} (hn : n < 2 ^ 64) (h : (OfNat.ofNat n : UInt64) ≤ dl) : n ≤ dl.toNat :=
  le_toNat hn h

theorem tok_ne_zero (tk : UInt64 × UInt64 × UInt64 × UInt64) (h : tk = tokenProgramKey ∨ tk = token2022Key) :
    tk ≠ (0, 0, 0, 0) := by
  rcases h with rfl | rfl <;> decide

theorem ammH_tc (P : Mem → UInt64 → UInt64 → Prop) (tk : UInt64 × UInt64 × UInt64 × UInt64)
    (htk : tk = tokenProgramKey ∨ tk = token2022Key) : TransferCheckedSpecFor P ammH tk := by
  intro mem inv src mint dst auth rest hk hdl hd0 hinf _ hrc
  have hK : key { mem := reloc mem inv.progKeyPtr 32 } 0 = tk := (key_reloc _ _).trans hk
  have hdl' : 10 ≤ inv.dataLen.toNat := by have := UInt64.le_iff_toNat_le.mp hdl; simp at this; omega
  have hd0' : reloc mem inv.dataPtr inv.dataLen.toNat 0 = 12 := by
    rw [reloc_at (by simp; omega), UInt64.add_zero]; exact hd0
  have hamt : rd (reloc mem inv.dataPtr inv.dataLen.toNat) 1 = rd mem (inv.dataPtr + 1) := rd_reloc (by simp; omega)
  have hdec : reloc mem inv.dataPtr inv.dataLen.toNat 9 = mem (inv.dataPtr + 9) := reloc_at (by simp; omega)
  have hpl : plan (key { mem := reloc mem inv.progKeyPtr 32 } 0) (reloc mem inv.dataPtr inv.dataLen.toNat)
      inv.dataLen (inR mem) (inv.infos.map infoView) =
      tcPlan (inR mem) (rd mem (inv.dataPtr + 1)) (mem (inv.dataPtr + 9)) inv.dataLen
        (infoView src) (infoView mint) (infoView dst) (infoView auth) := by
    unfold plan
    rw [hK, if_neg (tok_ne_zero tk htk), if_pos ⟨htk, UInt64.le_iff_toNat_le.mpr (by simp; omega)⟩, if_pos hd0', hinf, hamt, hdec]
    rfl
  unfold ammH at hrc ⊢
  rw [hpl] at hrc ⊢
  unfold tcPlan at hrc ⊢
  split at hrc
  · rename_i hc
    rw [if_pos hc]
    obtain ⟨-, hs, hmi, hd, ha, -, b1, b2, b3, b4, ws, wd, ls, ld, am1, am2⟩ := hc
    simp only [infoView] at hs hmi hd ha b1 b2 b3 b4 ws wd ls ld am1 am2 ⊢
    have ks := okV_d0 hs; have km := okV_key hmi; have kd := okV_d0 hd; have ka := okV_key ha
    have s32 := okV_dc hs (c := 32) (n := 32) (by decide)
    have s64 := okV_dc hs (c := 64) (n := 8) (by decide)
    have d64 := okV_dc hd (c := 64) (n := 8) (by decide)
    have m44 := okV_dc hmi (c := 44) (n := 1) (by decide)
    simp only [infoView] at ks km kd ka s32 s64 d64 m44
    rw [bytesAt_inR ks.1 ks.2, bytesAt_inR km.1 km.2] at b1
    rw [bytesAt_inR kd.1 kd.2, bytesAt_inR km.1 km.2] at b2
    rw [bytesAt_inR s32.1 s32.2.1, bytesAt_inR ka.1 ka.2] at b3
    rw [inR_at m44.1] at b4
    rw [rd_inR s64.1 s64.2.1] at am1 ⊢
    rw [rd_inR d64.1 d64.2.1] at am2 ⊢
    exact ⟨b1, b2, b3, b4, ws, wd, ls, ld, am1, am2, rfl⟩
  · simp [out] at hrc

theorem ammH_mint : MintToSpec ammH tokenProgramKey := by
  intro mem inv mint dst auth rest hk hdl hd0 hinf hrc
  have hK : key { mem := reloc mem inv.progKeyPtr 32 } 0 = tokenProgramKey := (key_reloc _ _).trans hk
  have hdl' : 9 ≤ inv.dataLen.toNat := by have := UInt64.le_iff_toNat_le.mp hdl; simp at this; omega
  have hd0' : reloc mem inv.dataPtr inv.dataLen.toNat 0 = 7 := by
    rw [reloc_at (by simp; omega), UInt64.add_zero]; exact hd0
  have hamt : rd (reloc mem inv.dataPtr inv.dataLen.toNat) 1 = rd mem (inv.dataPtr + 1) := rd_reloc (by simp; omega)
  have hpl : plan (key { mem := reloc mem inv.progKeyPtr 32 } 0) (reloc mem inv.dataPtr inv.dataLen.toNat)
      inv.dataLen (inR mem) (inv.infos.map infoView) =
      mtPlan (inR mem) (rd mem (inv.dataPtr + 1)) (infoView mint) (infoView dst) (infoView auth) := by
    unfold plan
    rw [hK, if_neg (tok_ne_zero _ (Or.inl rfl)), if_pos ⟨Or.inl rfl, hdl⟩, if_neg (by rw [hd0']; decide),
      if_pos hd0', hinf, hamt]
    rfl
  unfold ammH at hrc ⊢
  rw [hpl] at hrc ⊢
  unfold mtPlan at hrc ⊢
  split at hrc
  · rename_i hc
    rw [if_pos hc]
    obtain ⟨hmi, hd, ha, b1, b2, b3, wmi, wd, lmi, ld, am1, am2⟩ := hc
    simp only [infoView] at hmi hd ha b1 b2 b3 wmi wd lmi ld am1 am2 ⊢
    have km := okV_key hmi; have kd := okV_d0 hd; have ka := okV_key ha
    have m0 := okV_d0 hmi
    have m4 := okV_dc hmi (c := 4) (n := 32) (by decide)
    have m36 := okV_dc hmi (c := 36) (n := 8) (by decide)
    have d64 := okV_dc hd (c := 64) (n := 8) (by decide)
    simp only [infoView] at km kd ka m0 m4 m36 d64
    rw [bytesAt_inR kd.1 kd.2, bytesAt_inR km.1 km.2] at b1
    rw [bytesAt_inR m0.1 (by omega)] at b2
    rw [bytesAt_inR m4.1 m4.2.1, bytesAt_inR ka.1 ka.2] at b3
    rw [rd_inR m36.1 m36.2.1] at am1 ⊢
    rw [rd_inR d64.1 d64.2.1] at am2 ⊢
    exact ⟨b1, b2, b3, wmi, wd, lmi, ld, am1, am2, rfl⟩
  · simp [out] at hrc

theorem ammH_burn : BurnSpec ammH tokenProgramKey := by
  intro mem inv acct mint auth rest hk hdl hd0 hinf hrc
  have hK : key { mem := reloc mem inv.progKeyPtr 32 } 0 = tokenProgramKey := (key_reloc _ _).trans hk
  have hdl' : 9 ≤ inv.dataLen.toNat := by have := UInt64.le_iff_toNat_le.mp hdl; simp at this; omega
  have hd0' : reloc mem inv.dataPtr inv.dataLen.toNat 0 = 8 := by
    rw [reloc_at (by simp; omega), UInt64.add_zero]; exact hd0
  have hamt : rd (reloc mem inv.dataPtr inv.dataLen.toNat) 1 = rd mem (inv.dataPtr + 1) := rd_reloc (by simp; omega)
  have hpl : plan (key { mem := reloc mem inv.progKeyPtr 32 } 0) (reloc mem inv.dataPtr inv.dataLen.toNat)
      inv.dataLen (inR mem) (inv.infos.map infoView) =
      bnPlan (inR mem) (rd mem (inv.dataPtr + 1)) (infoView acct) (infoView mint) (infoView auth) := by
    unfold plan
    rw [hK, if_neg (tok_ne_zero _ (Or.inl rfl)), if_pos ⟨Or.inl rfl, hdl⟩, if_neg (by rw [hd0']; decide),
      if_neg (by rw [hd0']; decide), if_pos hd0', hinf, hamt]
    rfl
  unfold ammH at hrc ⊢
  rw [hpl] at hrc ⊢
  unfold bnPlan at hrc ⊢
  split at hrc
  · rename_i hc
    rw [if_pos hc]
    obtain ⟨hac, hmi, ha, b1, b2, wac, wmi, lac, lmi, am1, am2⟩ := hc
    simp only [infoView] at hac hmi ha b1 b2 wac wmi lac lmi am1 am2 ⊢
    have km := okV_key hmi; have kc := okV_d0 hac; have ka := okV_key ha
    have c32 := okV_dc hac (c := 32) (n := 32) (by decide)
    have c64 := okV_dc hac (c := 64) (n := 8) (by decide)
    have m36 := okV_dc hmi (c := 36) (n := 8) (by decide)
    simp only [infoView] at km kc ka c32 c64 m36
    rw [bytesAt_inR kc.1 kc.2, bytesAt_inR km.1 km.2] at b1
    rw [bytesAt_inR c32.1 c32.2.1, bytesAt_inR ka.1 ka.2] at b2
    rw [rd_inR c64.1 c64.2.1] at am1 ⊢
    rw [rd_inR m36.1 m36.2.1] at am2 ⊢
    exact ⟨b1, b2, wac, wmi, lac, lmi, am1, am2, rfl⟩
  · simp [out] at hrc

theorem ammH_alloc : AllocateZeroSpec ammH := by
  intro mem inv acc rest hk _ _ _ _ _ _ _ _ x _
  have hK : key { mem := reloc mem inv.progKeyPtr 32 } 0 = (0, 0, 0, 0) := (key_reloc _ _).trans hk
  unfold ammH plan
  rw [hK, if_pos rfl]
  split <;> rfl

/-! ## Together -/

open Spec.Amm in
theorem ammH_all :
    CpiSeesContents ammH ∧ CpiLensBounded ammH ∧ CpiKeepsLens ammH ∧
    TransferCheckedSpecFor MintHarmless ammH tokenProgramKey ∧ TransferCheckedSpecFor MintHarmless ammH token2022Key ∧
    MintToSpec ammH tokenProgramKey ∧ BurnSpec ammH tokenProgramKey ∧ AllocateZeroSpec ammH :=
  ⟨ammH_sees,
   fun m inv hrc hS i hi hw hown hl => ammH_lensBounded m inv hrc hS i hi hw hown hl,
   fun m inv _ hrc hS i hi hw hown k hk => ammH_keepsLens m inv hrc hS i hi hw hown k hk,
   ammH_tc _ _ (Or.inl rfl), ammH_tc _ _ (Or.inr rfl), ammH_mint, ammH_burn, ammH_alloc⟩

open Spec.Amm in
/-- Under `ammH`, `bytecode_succeeds`'s only remaining premises are the layout (`Loaded`, `AmmIx`) and the run. -/
theorem bytecode_succeeds_ammH {env env' : SvmState} {fuel : Nat} (hh : env.cpiHandler = ammH)
    (hl : Loaded Built.lean_amm env) (hix : AmmIx env)
    (hrun : run Built.lean_amm fuel (start Built.lean_amm env) = some (.exit 0 env')) :
    ∃ s', LeanAmm.entrypoint inputStart env = .ok () s' ∧ (∀ a, a ≥ inputStart → s'.mem a = env'.mem a) := by
  obtain ⟨h1, h2, h3, -⟩ := ammH_all
  rw [← hh] at h1 h2 h3
  exact AmmProofs.Deployed.bytecode_succeeds hl hix h1 h2 h3 hrun

end AmmProofs.Handler
