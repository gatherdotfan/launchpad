import AmmSpec.Amm.WithdrawFinal
import AmmSpec.Amm.DepositFinal
import AmmSpec.Amm.CurveFinal
import AmmSpec.Amm.RefusedFinal

/-!
# The AMM build refines its source

`amm_refines_cpi`: build/lean_amm.so refines `LeanAmm.entrypoint` on the inputs `AmmIx` lists: every run of the
build's instruction words that finishes, as the kit's sBPF semantics run them, ends with the source's exit code and
leaves the input region (the accounts) as the source leaves it. `AmmIx` lists pool openings (`OpenPoolIx`), deposits
(`DepositIx`), swaps (`SwapIx`), withdrawals (`WithdrawIx`), curve openings (`OpenCurveIx`), and inputs the program
refuses at once (`RefusedIx`: an empty instruction, a first byte of 5 to 255, or another number of accounts than the
instruction takes). It holds for every CPI handler that

* sees only what a called program sees (`CpiSeesContents`, the kit's Spec/Cpi.lean: for account infos laid out as
  Agave serializes accounts, its answer depends on the invocation's contents and the accounts' bytes, not on where
  in the caller's stack the structures lie),
* leaves each account it may write with at most 10 MiB of data (`CpiLensBounded`), and
* does not resize an account in a token transfer (`CpiKeepsLens`).

The first two constrain every call whose account infos lie in the caller's stack and point where Agave serializes
the accounts (`SerialInfo`); the third constrains only a `TransferChecked` to SPL Token or Token-2022. Each is
plausibly true of Agave's handling of calls, and each docstring says why: Agave translates an invocation into owned
values, reading an account info's bytes through its pointers and matching infos by key (for the first, Agave
without its checks of where the call's structures lie, which abort the transaction when they fail);
`set_data_length` refuses an account above 10 MiB (`CpiLen.lean`); neither token program resizes an account in
`TransferChecked` (`DepLemmas.lean`). This is argued from Agave's code, not proven: Agave has no formal semantics.
`AmmProofs/Handler.lean` proves that one model handler, which answers the AMM's calls as the System and token
programs do in their common case, has all three, so the assumptions are consistent and do not rule out the
calls the AMM's instructions need succeeding. The handler is also a fixed function of the memory and the invocation; Agave's state outside the
caller's memory (the transaction's accounts as the runtime holds them) is the same for the two runs compared, which
make the same calls in the same order.

Under lean-solana-kit v0.1.0 to v0.1.3 the first assumption was stated too strongly for any handler that hands the
memory back to meet, so the theorem then said nothing about any run with a call. Kit v0.2.0 restated it, and these
proofs check against it with no proof changed.

## Inputs `AmmIx` leaves out

Each instruction's premise (`SwapAccts`, `AcctsN`, `AcctsN'`) asks of every cursor of the account walk, a duplicate
entry's too, that the word 80 bytes past it be at most 10 MiB, which for a full account is its data length. At a
duplicate entry (8 bytes) that word lies 72 bytes into the next entry: a full next account's lamports, or for the
last account bytes of the instruction, the program id and what follows the input (taken as zero there: Agave maps
nothing past the input, so a run that completes never reads it). So no input in which a duplicate entry is followed
by an account holding more than 10,485,760 lamports (0.0105 SOL) is in `AmmIx`, and nothing is proven of such an
input. On mainnet that leaves out most curve openings (the tenth account, B's token program, is always a duplicate
and the creator follows it), and deposits, withdrawals, pool openings and curve openings with mint A on SPL Token and mint B
on Token-2022 (the Token-2022 program's account holds about 0.075 SOL). Valid swaps are not affected: their only
duplicate is the last account. For a crafted input of any instruction with a duplicate before such an account, it
is not proven that the build refuses it as the source does. Asking the bound of full entries only, as the kit's
`InputLaidOut` does, is open work.
-/

namespace Spec.Amm
open LeanSVM

theorem refinesOn_or {P Q : SvmState → Prop} {p : Prog} {src : Ptr → SolanaM Unit}
    (hP : RefinesOn P p src) (hQ : RefinesOn Q p src) : RefinesOn (fun env => P env ∨ Q env) p src :=
  fun env env' fuel r0 hl h hr => h.elim (fun h => hP env env' fuel r0 hl h hr) (fun h => hQ env env' fuel r0 hl h hr)

theorem refinesOn_mono {P Q : SvmState → Prop} {p : Prog} {src : Ptr → SolanaM Unit}
    (hP : RefinesOn P p src) (hQP : ∀ env, Q env → P env) : RefinesOn Q p src :=
  fun env env' fuel r0 hl h hr => hP env env' fuel r0 hl (hQP env h) hr

/-- The inputs the theorem covers: one of the AMM's five instructions (a swap, a deposit, a withdrawal, a pool
opening or a curve opening) laid out as each premise asks, or one the program refuses at once (`RefusedIx`). Not
every valid input: see the module doc. -/
def AmmIx (env : SvmState) : Prop :=
  SwapIx env ∨ DepositIx env ∨ WithdrawIx env ∨ OpenPoolIx env ∨ OpenCurveIx env ∨ RefusedIx env

theorem amm_refines_cpi :
    RefinesOn (fun env => AmmIx env ∧ CpiSeesContents env.cpiHandler ∧ CpiLensBounded env.cpiHandler ∧
      CpiKeepsLens env.cpiHandler) Built.lean_amm LeanAmm.entrypoint := by
  refine refinesOn_mono (refinesOn_or amm_swap_refines_cpi (refinesOn_or amm_deposit_refines_cpi
    (refinesOn_or amm_withdraw_refines_cpi (refinesOn_or amm_open_pool_refines_cpi
      (refinesOn_or amm_open_curve_refines_cpi amm_refused_refines))))) ?_
  rintro env ⟨hx | hx | hx | hx | hx | hx, hH, hL, hK⟩
  · exact Or.inl ⟨hx, hH⟩
  · exact Or.inr (Or.inl ⟨hx, hH, hK⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hx, hH, hL⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hH⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hH⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx))))

end Spec.Amm
