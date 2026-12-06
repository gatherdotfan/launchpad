# Proving the launchpad: plan and progress

The goal: every property the launchpad claims is a theorem checked by Lean's kernel, about the bytes that are
deployed, on Lean's three standard axioms only (plus stated, argued assumptions about Solana's runtime and the
SPL Token / Token-2022 / System programs, which are not ours to prove). This file is the plan and the tracker;
it is updated as work lands.

## The three layers

1. **Arithmetic (Layer 1).** What each step function computes. `Launchpad/Verify.lean`.
2. **Whole instructions (Layer 2).** For every successful run of an instruction of `Launchpad.entrypoint` (the
   Lean source), on an input laid out as the runtime lays it out: which accounts it read, which checks they
   passed, exactly which balances and records changed by how much, and that nothing else changed. Stated with
   the accounts the input walk gives (`∀`), not picked (`∃`), so a theorem cannot hold vacuously (lean-amm's
   stated its with `∃ … Layout → Done`; `AmmProofs/Summary.lean` says so).
3. **Bytecode (Layer 3).** `build/launchpad.so`'s instruction words refine `Launchpad.entrypoint`: whenever the
   build finishes, the source exits with the same code and leaves every byte of the input region as the build did
   (`Spec.RefinesOn`, lean-solana-kit). Layer 2's theorems then hold of the build.

## Layer 3 strategy

The kit's `refine_auto` steps a whole build symbolically and runs out at programs of ~900 instructions
(Spec/AUTO.md: DutchAuction, ~15 min and ~30 GB just to step it). The launchpad is ~6,600 instructions. The
scalable route, named in AUTO.md as what is needed: **one proof per compiled function**. Each `@[noinline]`
function of the source is compiled as a function of its own; prove once that the function, from any frame,
returns what its source returns (`Spec.CallDoes`, Spec/Callee.lean), on memories agreeing from the input region
up (`Spec.AgreeFrom`, Spec/Calls.lean); then a caller's proof steps over each call with `call_step` instead of
re-entering the callee. Work items:

* L3.1 the compilation conventions (arguments, returned structs, how an error leaves a helper and is passed up)
* L3.2 `FunRefines`: a function of the build refines a source function (definition, composition theorem,
  `call_step` for it, and `refines_of_entry`: an entrypoint that refines gives `RefinesOn`)
* L3.3 `refine_fun`: `refine_auto` for one function, using `FunRefines` facts of its callees
* L3.4 the generator: each function's address in the build, and which source function it is
* L3.5 every function of `launchpad.so`, bottom up; then the entrypoint

## Layer 2 strategy

Reuse lean-amm's AmmProofs infrastructure (frames, token-transfer specs, signer rule) and Kit's (input walk
`skipV`, `InputLaidOut`). Per instruction, a `…Done` property and a theorem `∀ input s s', entrypoint input s =
.ok () s' → InputLaidOut s → op = k → …Done (walk s) s s'`. The protocol-level invariants then follow:

* **Solvency:** a pool's SOL vault holds at least its reserve plus its three fee ledgers, after every instruction
  (exactly, where no one else pays into it).
* **Supply:** a launch's supply is 10^15 and can never change (no mint authority); the curve sells at most 8·10^14.
* **Locked liquidity:** a launch's first shares can never be withdrawn.
* **Fees:** every fee is split exactly as `feeSplit` says, into the ledgers, and leaves them only by Sweep (to the
  Config's vaults) and Claim (to the creator).
* **Buyback:** the buyback vault is spent only by BuybackAndBurn, only on LEAN in the Config's LEAN pool, at most
  the cap a call, and exactly the LEAN bought is burnt.
* **Authority:** Config changes only by its admin, within the caps; InitConfig only by the upgrade authority, once.

## Progress

| Item | State |
|---|---|
| Layer 1: feeSplit, surcharge, curve sell, curve buy | done, standard axioms only |
| Layer 1: lean-amm's swap, deposit, withdraw steps | done upstream (AmmProofs.Checks, kernel-checked) |
| L3.1 conventions | surveyed (below) |
| L3.2 FunRefines | |
| L3.3 refine_fun | |
| L3.4 generator | |
| L3.5 functions of launchpad.so | |
| Layer 2 infrastructure | `LaunchpadProofs/Checks.lean`: stepping lemmas (`run_simp`), the input walk (`acc`, `nAcc`, `opOf`, `progIdOf`), `checkPool_ok`, `checkPoolRead_ok`, `checkConfig_ok`, `addAt_ok` |
| Layer 2 per instruction (15) | 9 of 15: Graduate, UpdateParams, SetRole, SetLeanPool, Sweep, Claim, Buy, Sell, Swap (`entrypoint_…`) |
| Protocol invariants | |

## Layer 2: the form of a theorem

`LaunchpadProofs/Graduate.lean` is the template. `graduate_ok` is about the instruction's function: if it
succeeds, it lists every fact each check established, and the final state **exactly** (`graduated`: the
writes in the order the program makes them, and the event). `entrypoint_graduate` lifts it to
`Launchpad.entrypoint 0x400000000 s = .ok u s'` with `opOf s = 7`, for the accounts the input walk gives
(`acc s k`): nothing is chosen, so the theorem cannot hold vacuously. Proof method: unfold to the
primitives, `run_simp` turns the chain into nested `if … then … else err`, `ite_err_ok` turns "it
succeeded" into the conjunction of the conditions and the final state.

## Layer 2: instructions that call the token program

`LaunchpadProofs/Sweep.lean` is the template. A call's effect is an `Xfer` (balances moved by exactly the
amount, nothing else above the stack changed; "no call" is an `Xfer` of 0, so a branch that skips a call
has the same shape). `LaunchpadProofs/Layout.lean` derives from `Spec.InputLaidOut` that the walk's
non-duplicate accounts lie above the stack and 10,336 bytes apart in order, which keeps every record word
apart from every balance. Assumptions are named in each theorem: SPL Token's `TransferChecked`
(`Kit.TransferCheckedSpec`), Agave's signer rule (`Kit.AgaveSigners`, for the signer part only), the
input as laid out (`Spec.InputLaidOut`), and the loader's stack (`0x200001000`).

## Layer 2: the curve buy

`LaunchpadProofs/Buy.lean`. `curveBuy_ok` is about the buy shared by Buy and Launch's creator buy: from any
state that agrees with the starting one above its stack (`StackOnly`), a successful buy is `Bought`: the
curve was open; the amounts are exactly Layer 1's (`BuyMath` is `curveBuyStep_ok`'s conclusion, `SplitMath`
is `feeSplit_ok`'s); the user's wSOL paid `net + fee` into the SOL vault and the token vault paid `out` to
the user; the reserves, the four fee ledgers and the volume moved by exactly those amounts; the phase became
"complete" exactly when the curve sold out; nothing else above the stack changed; and the token vault paid
only on a call signed for the pool's authority. `entrypoint_buy` lifts it to the entrypoint for the walk's
accounts. One more assumption than Sweep's: Token-2022's `TransferChecked` behaves as specified for mints
with some property `P` of their own data (`MintLocal`, e.g. "no transfer-fee or transfer-hook extension"),
and the launch's mint has it. `LaunchpadProofs/Sell.lean` is the same for a sale (`Sold`): the seller gets
`gross - fee`, at least their minimum, with `gross` Layer 1's `curveSellStep` and the fee on it.
`LaunchpadProofs/Swap.lean`: a graduated pool's swap, both directions (`SwapInDone`: the fee from the SOL in,
the rest swapped; `SwapOutDone`: the swap, then the fee from the SOL out), the swap lean-amm's `swapStep`;
side A's token program SPL Token or Token-2022 (`TransferCheckedSpecFor` for whichever it is).

## L3.1: how lean-svm compiles functions (surveyed from lean-svm's compiler)

* A source function becomes an sBPF function of its own when it is `@[noinline]` (or a size/count heuristic
  says so) **and** its shape is scalar: arguments are words (an `AccountView` is one), at most 12 of them;
  the result is a word, `SolanaM Unit` or `SolanaM <word>`. Functions returning tuples or structures are
  always inlined. `nextCursor`, `pubkeyEq`, `pubkeyCopy` are inlined at four call sites or fewer. Each
  outlined name is compiled once.
* Arguments: r1–r5; beyond five, r5 points to a pack in the caller's frame. A fallible `SolanaM <word>`
  returns its value through an 8-byte slot in the caller's frame (pointer in the last argument register).
* Errors: a helper returns r0 = 0 for success or the error code; the caller tests r0 and passes the code
  up; only the entrypoint exits. (An error code of 0 would read as success: the program uses none.)
* Frames: each function has its own (r10 + 4096 per call, in the kit's VM); the source's `stackSp` only
  falls. Hence `AgreeFrom` (memories agree from the input region up) is the right relation across calls.
* Syscalls are emitted at the use site. The ELF has no symbol table: function addresses come from
  `--dump-ir` (function order) matched with `--dump-asm` labels (L3.4).
