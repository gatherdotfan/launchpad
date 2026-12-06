import LaunchpadProofs.Checks
import Spec.Layout

/-!
# Where the runtime puts the accounts

From `Spec.InputLaidOut` (the input as the runtime serializes it): the input walk's accounts lie in the
input region, in order; a non-duplicate account's header, its data and the 10 KiB after them lie below the next
account. So the words of two different accounts' records never overlap, and every account lies above the
stack (which ends at `0x200001000`, below the input region at `0x400000000`).
-/

namespace LaunchpadProofs

open LeanSVM Kit Spec

theorem acc_succ (s : SvmState) (k : Nat) : acc s (k + 1) = nextAcc s (acc s k) := skipV_succ' s k _

theorem acc_inRegion {s : SvmState} (hP : InputLaidOut s) {k : Nat} (hk : k ≤ (nAcc s).toNat) :
    InRegion (acc s k) := (hP.2 k (by unfold nAcc at hk; exact hk)).1

/-- Each account lies at least 8 bytes after the one before; a non-duplicate one with at most 10 MiB of data,
at least 10,336 bytes after it plus its data. -/
theorem acc_next {s : SvmState} (hP : InputLaidOut s) {k : Nat} (hk : k < (nAcc s).toNat) :
    (acc s k).toNat + 8 ≤ (acc s (k + 1)).toNat ∧
    (s.readU8 (acc s k) = 0xFF →
      (acc s k).toNat + (s.readU64 (acc s k + 80)).toNat + 10336 ≤ (acc s (k + 1)).toNat) := by
  unfold nAcc at hk
  have hr := hP.2 k (by omega)
  rw [acc_succ]
  exact ⟨next_ge hr.1 (hr.2 hk), fun hd => next_gap hr.1 hd (hr.2 hk hd)⟩

theorem acc_mono {s : SvmState} (hP : InputLaidOut s) {i j : Nat} (hij : i ≤ j) (hj : j ≤ (nAcc s).toNat) :
    (acc s i).toNat ≤ (acc s j).toNat := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have := (acc_next hP (k := i + d) (by omega)).1
    rw [← Nat.add_assoc]; exact Nat.le_trans (ih (by omega) (by omega)) (by omega)

/-- Two non-duplicate accounts of the walk, `i` before `j`: `i`'s record (88-byte header and 10,248 bytes
after it) lies wholly below `j`. -/
theorem acc_spaced {s : SvmState} (hP : InputLaidOut s) {i j : Nat} (hij : i < j) (hj : j ≤ (nAcc s).toNat)
    (hd : s.readU8 (acc s i) = 0xFF) : (acc s i).toNat + 10336 ≤ (acc s j).toNat := by
  have h1 := (acc_next hP (k := i) (by omega)).2 hd
  have h2 := acc_mono hP (i := i + 1) (j := j) (by omega) hj
  omega

/-- The input region lies above the stack the loader gives the program, with 16 MiB to spare before the end of
memory: what Kit's call theorems ask of every account they are given. -/
theorem acc_aboveStack {s : SvmState} (hP : InputLaidOut s) (hsp : s.stackSp = 0x200001000) {k : Nat}
    (hk : k ≤ (nAcc s).toNat) : AboveStack s.stackSp (acc s k) := by
  obtain ⟨h1, h2⟩ := acc_inRegion hP hk
  rw [hsp]; exact ⟨by simp; omega, h2⟩

end LaunchpadProofs
