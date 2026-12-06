import AmmSpec.Amm.OpenLemmas

/-! What a curve's opening keeps of the accounts after the pool's authority, through the `Allocate` and the pool's
record, so its creator's accounts read the same afterwards. -/

namespace Spec.Amm
open LeanSVM

theorem toNat_add80 {c : UInt64} (hc : InInput c) : (c + 80).toNat = c.toNat + 80 := by
  have := hc.2; rw [UInt64.toNat_add]; simp; omega

theorem AgreeFrom.write8_left {lo : UInt64} {a b : SvmState} (h : AgreeFrom lo a b) {p : UInt64} (v : UInt8)
    (hp : p.toNat + 1 ≤ lo.toNat) : AgreeFrom lo (a.writeU8 p v) b := by
  intro x hx
  rw [Kit.mem_writeU8_ne _ _ _ _ (fun e => by subst e; omega)]
  exact h x hx

theorem AgreeFrom.write16_left {lo : UInt64} {a b : SvmState} (h : AgreeFrom lo a b) {p : UInt64} (v : UInt16)
    (hp : p.toNat + 2 ≤ lo.toNat) : AgreeFrom lo (a.writeU16 p v) b := by
  have := lo.toNat_lt
  unfold SvmState.writeU16
  refine (h.write8_left _ (by omega)).write8_left _ ?_
  rw [UInt64.toNat_add]; simp; omega

theorem keyCopy_left {lo : UInt64} {a b : SvmState} (h : AgreeFrom lo a b) {d : UInt64} (src : UInt64)
    (hd : d.toNat + 32 ≤ lo.toNat) : AgreeFrom lo (keyCopy a d src) b := by
  have := lo.toNat_lt
  unfold keyCopy; dsimp only
  refine (((h.write64_left _ (by omega)).write64_left _ ?_).write64_left _ ?_).write64_left _ ?_ <;>
    (rw [UInt64.toNat_add]; simp; omega)

theorem nextAcc_lo {lo : UInt64} {a b : SvmState} (h : AgreeFrom lo a b) {c : UInt64} (hc : InInput c)
    (hl : lo.toNat ≤ c.toNat) : nextAcc a c = nextAcc b c := by
  unfold nextAcc
  have h80 := inIn_add hc 80 (by decide); have e := toNat_add80 hc
  rw [show a.readU8 c = b.readU8 c from h c hl, h.read64 (p := c + 80) (by omega) (by omega)]

theorem len_lo {lo : UInt64} {a b : SvmState} (h : AgreeFrom lo a b) {c : UInt64} (hc : InInput c)
    (hl : lo.toNat ≤ c.toNat + 80) : a.readU64 (c + 80) = b.readU64 (c + 80) := by
  have h80 := inIn_add hc 80 (by decide); have e := toNat_add80 hc
  exact h.read64 (by omega) (by omega)

theorem alloc_lo {sys pda space key y : UInt64} {tag : UInt32} {bump : UInt8} {S : SvmState}
    (hsp : 1224 ≤ S.stackSp.toNat) (hsp' : S.stackSp.toNat + 144 ≤ inputStart.toNat)
    (hp : InInput pda) (hlp : (S.readU64 (pda + 80)).toNat ≤ 10485760) (hg : Gap S pda y) (hy : InInput y) :
    AgreeFrom (y + 80) (after (CPI.systemAllocateSigned sys pda space tag key bump S)) S := by
  intro a ha
  have h80 := inIn_add hy 80 (by decide); have e := toNat_add80 hy
  exact alloc_keep hsp hsp' (by omega) hp hlp (away_lt hg (by omega))

@[simp] theorem keyCopy_cpiHandler (s : SvmState) (d src : UInt64) : (keyCopy s d src).cpiHandler = s.cpiHandler := rfl

@[simp] theorem keyCopy_stackSp (s : SvmState) (d src : UInt64) : (keyCopy s d src).stackSp = s.stackSp := rfl

@[simp] theorem writeU16_cpiHandler' (s : SvmState) (a : UInt64) (v : UInt16) : (s.writeU16 a v).cpiHandler = s.cpiHandler := rfl

@[simp] theorem writeU16_stackSp' (s : SvmState) (a : UInt64) (v : UInt16) : (s.writeU16 a v).stackSp = s.stackSp := rfl

theorem nextAcc_ge {s : SvmState} {x : UInt64} (hx : InInput x) (hl : (s.readU64 (x + 80)).toNat ≤ 10485760) :
    x.toNat + 8 ≤ (nextAcc s x).toNat := by
  by_cases hd : s.readU8 x = 255
  · have := gap_of_next hx hd hl; unfold Gap at this; omega
  · unfold nextAcc; simp only [hd, ite_false]
    have := hx.2; rw [UInt64.toNat_add]; simp; omega

end Spec.Amm
