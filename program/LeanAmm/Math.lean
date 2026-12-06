/-!
# The pool's arithmetic, and what is proven about it

Everything the program computes about amounts is one of the functions below, on natural numbers; the
program computes the same with 64-bit words and 128-bit intermediate products (`LeanSVM.Math.mulDiv64`
and `mulDiv64Ceil`, which lean-svm proves exact), refusing any result that does not fit.

What is proven, by Lean's kernel, with no `sorry` and no axiom of our own:

* a swap never lowers the product of the reserves, and never empties a reserve;
* a deposit never lowers what each share is worth in either token (the depositor pays at least the
  shares' worth, rounded up), and never takes more than the depositor allowed;
* a withdrawal never pays out more than the shares are worth (rounded down), and never more than the pool
  holds, so what each remaining share is worth never falls.

The swap proofs follow lean-svm's (`Examples/Amm.lean`, by Anatoly Yakovenko, Apache-2.0).
-/

namespace LeanAmm.Math

/-- Fees are in hundredths of a percent. -/
def feeDenom : Nat := 10000

/-- What a swap of `amountIn` pays out of a pool holding `resIn` and `resOut`, after a fee of `feeBps`,
which stays in the pool (all of it, for those who provide the liquidity). -/
def swapOut (resIn resOut amountIn feeBps : Nat) : Nat :=
  let inAfterFee := amountIn * (feeDenom - feeBps) / feeDenom
  inAfterFee * resOut / (resIn + inAfterFee)

/-- Shares a deposit of up to `maxA` and `maxB` gets from a pool holding `resA` and `resB` with `supply`
shares out: as many as the scarcer side pays for. -/
def sharesFor (maxA maxB resA resB supply : Nat) : Nat :=
  min (maxA * supply / resA) (maxB * supply / resB)

/-- What `shares` cost in a token the pool holds `res` of, with `supply` shares out: their worth, rounded
up, so that the pool never pays for a share. -/
def cost (shares res supply : Nat) : Nat := (shares * res + supply - 1) / supply

/-- What `shares` are paid in a token the pool holds `res` of: their worth, rounded down. -/
def payout (shares res supply : Nat) : Nat := shares * res / supply

/-- Shares that stay with the pool for ever from its first deposit, so that a share's worth cannot be
made large enough for the rounding of later deposits to matter. -/
def locked : Nat := 1000

theorem swap_keeps_k (x y dx feeBps : Nat) :
    (x + dx) * (y - swapOut x y dx feeBps) ≥ x * y := by
  unfold swapOut
  generalize hd : dx * (feeDenom - feeBps) / feeDenom = d
  have hdx : d ≤ dx := by
    subst hd
    exact Nat.div_le_of_le_mul (by have := Nat.mul_le_mul_left dx (Nat.sub_le feeDenom feeBps); unfold feeDenom at *; omega)
  by_cases hz : x + d = 0
  · have : x = 0 := by omega
    subst this; simp
  · have hmul : d * y / (x + d) * (x + d) ≤ d * y := Nat.div_mul_le_self (d * y) (x + d)
    generalize ho : d * y / (x + d) = out at hmul
    have h1 : (x + d) * (y - out) ≥ x * y := by
      rw [Nat.mul_sub_left_distrib]
      have : (x + d) * out ≤ d * y := by rw [Nat.mul_comm]; exact hmul
      have : (x + d) * y = x * y + d * y := Nat.add_mul x d y
      omega
    have h2 : (x + d) * (y - out) ≤ (x + dx) * (y - out) := Nat.mul_le_mul_right (y - out) (by omega)
    omega

theorem swap_never_drains (x y dx feeBps : Nat) (hx : x > 0) (hy : y > 0) :
    swapOut x y dx feeBps < y := by
  unfold swapOut
  generalize dx * (feeDenom - feeBps) / feeDenom = d
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < x + d)).mpr
  have : 0 < x * y := Nat.mul_pos hx hy
  have : y * (x + d) = x * y + d * y := by rw [Nat.mul_comm, Nat.add_mul]
  omega

/-- A deposit pays at least what its shares are worth: what each share is worth does not fall. -/
theorem deposit_pays_for_shares (shares res supply : Nat) (hs : supply > 0) :
    shares * res ≤ cost shares res supply * supply := by
  unfold cost
  have h := Nat.mod_add_div (shares * res + supply - 1) supply
  have := Nat.mod_lt (shares * res + supply - 1) hs
  rw [Nat.mul_comm ((shares * res + supply - 1) / supply) supply]
  omega

theorem deposit_keeps_share_value (shares res supply : Nat) (hs : supply > 0) :
    (res + cost shares res supply) * supply ≥ res * (supply + shares) := by
  have := deposit_pays_for_shares shares res supply hs
  rw [Nat.add_mul, Nat.mul_add]
  have : res * shares = shares * res := Nat.mul_comm _ _
  omega

/-- A deposit takes no more than the depositor allowed, on either side. -/
theorem deposit_within_max (maxA maxB resA resB supply : Nat) (hs : supply > 0) :
    cost (sharesFor maxA maxB resA resB supply) resA supply ≤ maxA := by
  unfold cost sharesFor
  generalize hm : min (maxA * supply / resA) (maxB * supply / resB) = s
  have hle : s ≤ maxA * supply / resA := by rw [← hm]; exact Nat.min_le_left _ _
  have h1 : s * resA ≤ maxA * supply / resA * resA := Nat.mul_le_mul_right resA hle
  have h2 : maxA * supply / resA * resA ≤ maxA * supply := Nat.div_mul_le_self _ _
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hs).mpr
  rw [Nat.succ_mul]
  omega

theorem deposit_within_max_b (maxA maxB resA resB supply : Nat) (hs : supply > 0) :
    cost (sharesFor maxA maxB resA resB supply) resB supply ≤ maxB := by
  unfold cost sharesFor
  generalize hm : min (maxA * supply / resA) (maxB * supply / resB) = s
  have hle : s ≤ maxB * supply / resB := by rw [← hm]; exact Nat.min_le_right _ _
  have h1 : s * resB ≤ maxB * supply / resB * resB := Nat.mul_le_mul_right resB hle
  have h2 : maxB * supply / resB * resB ≤ maxB * supply := Nat.div_mul_le_self _ _
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hs).mpr
  rw [Nat.succ_mul]
  omega

/-- A withdrawal is paid no more than its shares are worth. -/
theorem payout_at_most_worth (shares res supply : Nat) :
    payout shares res supply * supply ≤ shares * res :=
  Nat.div_mul_le_self _ _

/-- Nor more than the pool holds. -/
theorem payout_within_reserve (shares res supply : Nat) (h : shares ≤ supply) :
    payout shares res supply ≤ res := by
  unfold payout
  rcases Nat.eq_zero_or_pos supply with hz | hs
  · subst hz; simp
  · calc shares * res / supply ≤ supply * res / supply := Nat.div_le_div_right (Nat.mul_le_mul_right res h)
      _ = res := Nat.mul_div_cancel_left res hs

theorem withdrawal_keeps_share_value (shares res supply : Nat) (h : shares ≤ supply) :
    (res - payout shares res supply) * supply ≥ res * (supply - shares) := by
  have h1 := payout_at_most_worth shares res supply
  have h2 := payout_within_reserve shares res supply h
  rw [Nat.mul_sub_right_distrib, Nat.mul_sub_left_distrib]
  have : res * shares ≤ res * supply := Nat.mul_le_mul_left res h
  have : res * shares = shares * res := Nat.mul_comm _ _
  omega

end LeanAmm.Math
