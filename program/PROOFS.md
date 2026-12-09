# Proving the launchpad: plan and progress

The goal: every property the launchpad claims is a theorem checked by Lean's kernel, about the bytes that are
deployed, on Lean's three standard axioms only (plus stated, argued assumptions about Solana's runtime and the
SPL Token / Token-2022 / System programs, which are not ours to prove). This file is the plan and the tracker;
it is updated as work lands.

**Where it stands.** Layers 1 and 2 are done: every instruction is proved whole, from the entrypoint, about the Lean
source. Layer 3 has not started, so **no theorem is yet about the deployed bytes** (`build/launchpad.so`), and the
protocol-wide invariants below are goals, not yet theorems.

## The three layers

1. **Arithmetic (Layer 1).** What each step function computes. `Launchpad/Verify.lean`.
2. **Whole instructions (Layer 2).** For every successful run of an instruction of `Launchpad.entrypoint` (the
   Lean source), on an input laid out as the runtime lays it out: which accounts it checked and changed, which
   checks they passed, exactly which balances and records changed by how much, and that nothing else changed.
   (Not which addresses it read: a load leaves the state as it was, so no statement about states can tell an
   extra read from none.) Stated with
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
.ok () s' → InputLaidOut s → op = k → …Done (walk s) s s'`.

The protocol-level invariants are **goals, not yet theorems**: each would be a fold of the fifteen `…Done` frames
over a sequence of instructions, and none is proved yet (see the tracker). The per-instruction theorems are what
they would be built from:

* **Solvency:** a pool's SOL vault holds at least its reserve plus its three fee ledgers, after every instruction
  (exactly, where no one else pays into it).
* **Supply:** a launch's supply is 10^15 and can never change (no mint authority); the curve sells at most 8·10^14.
* **Locked liquidity:** a launch's first shares can never be withdrawn.
* **Fees:** every fee is split exactly as `feeSplit` says, into the ledgers, and leaves them only by Sweep (to the
  vaults of the pool's own Config, the one it recorded when it was launched or opened) and Claim (to the creator).
* **Buyback:** the buyback vault is spent only by BuybackAndBurn, only on LEAN in the Config's LEAN pool, at most
  the cap a call, and exactly the LEAN bought is burnt.
* **Authority:** Config changes only by its admin, within the caps; InitConfig only by the upgrade authority. Not
  "once": the upgrade authority can make one Config per off-curve bump of `["config", bump]` (lean-svm offers no
  syscall to check that a bump is the canonical one), so the program binds each pool to the Config it was created
  under instead (below, "A pool's Config").

## Progress

| Item | State |
|---|---|
| Layer 1: feeSplit, surcharge, curve sell, curve buy | done, standard axioms only |
| Layer 1: lean-amm's swap, deposit, withdraw steps | re-proven on the kit's multiply-and-divide (`LaunchpadProofs/AmmMath.lean`), standard axioms only |
| L3.1 conventions | surveyed (below) |
| L3.2 FunRefines | |
| L3.3 refine_fun | |
| L3.4 generator | |
| L3.5 functions of launchpad.so | |
| Layer 2 infrastructure | `LaunchpadProofs/Checks.lean`: stepping lemmas (`run_simp`), the input walk (`acc`, `nAcc`, `opOf`, `progIdOf`), `checkPool_ok`, `checkPoolRead_ok`, `checkConfig_ok`, `addAt_ok` (ledgers), `addStat_run` (statistics) |
| Layer 2 per instruction (15) | 15 of 15: Graduate, UpdateParams, SetRole, SetLeanPool, Sweep, Claim, Buy, Sell, Swap, Deposit, Withdraw, OpenPool, InitConfig, BuybackAndBurn, Launch (`entrypoint_…`) |
| Protocol invariants | not started: the list above is goals |
| The contracts admit the program's runs | `LaunchpadProofs/Witness.lean` (`witH_all`) and `WitnessRuns.lean`: one handler meets every contract, and every instruction runs successfully under it (below, "For auditors") |

## Layer 2: a pool's Config, statistics, the admin

**A pool's Config.** Launch and OpenPool write the Config they were given into the pool's record (bytes 400 to 432,
`PoolRecord.kConfig`, `openedPool`). Sweep, Graduate and Claim take only that Config with the pool (`configRec` in
`SweepDone` and `ClaimDone`; `graduate_ok`), so a second Config, which only the upgrade authority can make, can
never receive or count another Config's pools' fees.

**Statistics.** The running totals (a pool's volume, fees, payouts to the creator, buyback and treasury; Config's
launches, graduations, sweeps, creator payouts, SOL spent, LEAN burnt and buybacks) are statistics: each rises by
its amount and stops at `2^64 - 1` (`satAdd`, `addStat_run`), so no count can ever block a trade. The fee ledgers
and the reserves, which hold value, use checked addition (`addAt_ok`): an overflow there fails the instruction.

**The admin.** `updateParams_ok`: the parameters are within their caps, the least time between buybacks among them
(at most 7 days, `ParamsOk.interval`), and Config changes exactly as `paramsSet` says. `setRole_ok`: a new admin
must sign too. `setLeanPool_ok`: the admin may replace the LEAN pool with another pool of LEAN against wSOL in its
AMM phase. `buybackAndBurn_ok`: there was no buyback before, or the last was at least Config's interval ago
(`BuybackDone.interval`); the default is an hour.

## Layer 2: the form of a theorem

`LaunchpadProofs/Graduate.lean` is the template. `graduate_ok` is about the instruction's function: if it
succeeds, it lists every fact each check established, and the final state **exactly** (`graduated`: the
writes in the order the program makes them, and the event). `entrypoint_graduate` lifts it to
`Launchpad.entrypoint 0x400000000 s = .ok u s'` with `opOf s = 7`, for the accounts the input walk gives
(`acc s k`): nothing is chosen, so the theorem cannot hold vacuously. Proof method: unfold to the
primitives, `run_simp` turns the chain into nested `if … then … else err`, `ite_err_ok` turns "it
succeeded" into the conjunction of the conditions and the final state.

Every `…Done` ends with `Ends s s' ev` (`LaunchpadProofs/Keeps.lean`): from the state before to the state after only
memory and the stack pointer changed, and the logs are the old logs followed by the instruction's event; the clock,
the epoch fields and the CPI handler are as they were. `KeepsOnly` carries this through each step (every primitive
the program uses but the log keeps all but memory and the stack pointer). The event is stated by its five words,
`event a b c d e`, as lean-svm renders `sol_log_64` (decimals separated by spaces); Agave prints the same five words
as `Program log: ` and comma-separated hexadecimals, and may replace an over-long log with a truncation notice.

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
"complete" exactly when the curve sold out; nothing else above the stack changed; and the pool's authority is the
address `["auth", pool, bump]` derives unless it signed (`signer`, under Agave's signer rule). That field is an
equation between addresses, not a record of which call carried which signature: the payments are stated by their
balances, the signature's origin by the address. `entrypoint_buy` lifts it to the entrypoint for the walk's
accounts. One more assumption than Sweep's: Token-2022's `TransferChecked` behaves as specified for mints
with some property `P` of their own data (`MintLocal`, e.g. "no transfer-fee or transfer-hook extension"),
and the launch's mint has it. `LaunchpadProofs/Sell.lean` is the same for a sale (`Sold`): the seller gets
`gross - fee`, at least their minimum, with `gross` Layer 1's `curveSellStep` and the fee on it.
`LaunchpadProofs/Swap.lean`: a graduated pool's swap, both directions (`SwapInDone`: the fee from the SOL in,
the rest swapped; `SwapOutDone`: the swap, then the fee from the SOL out), the swap lean-amm's `swapStep`;
side A's token program SPL Token or Token-2022 (`TransferCheckedSpecFor` for whichever it is).

## Layer 2: deposits and withdrawals

`LaunchpadProofs/Liquidity.lean`. Fourteen accounts, the last two (each side's token program) possibly
duplicates: `walkLiq` is the walk with the program's own resolution of those (`tokenProgramAt_ok`), so the
theorems are still about the walk's accounts, not chosen ones. `deposit_ok`: the first deposit
(`FirstDeposit`: the mints' owner, initialization and decimals checked, no freezing authority, both mints
`MintHarmless`, `firstShares` above the 1,000 locked) or a
later one (`LaterDeposit`: lean-amm's `depositStep`), then `Deposited` (the two payments in, the LP minted, the
record, the frame, the signer). `withdraw_ok`: the pool's locked shares stay (`shares ≤ supply − locked`),
lean-amm's `withdrawStep`, then `Withdrawn` (the LP burned from the user's own LP account, the two payments out,
the record, the frame, the signer). Two more token-program assumptions, for the LP mint (SPL Token):
`Kit.MintToSpec` and `Kit.BurnSpec`. Both sides' token programs may be Token-2022, so both mints are assumed to
have `P`. `MintHarmless` is what the program's walk over a Token-2022 mint's extensions accepted: every extension it finds
is one of an allowlist. The walk is a filter, not a parser: it stops at the end it is given and does not reject
malformed trailing bytes, as Token-2022's own parser would. A mint is owned by its token program, which writes
only well-formed data, so on real mints the two agree. Not restated: `firstShares`'s value (an integer square
root; the theorem names the program's function).

## Layer 2: opening a pool

`LaunchpadProofs/OpenPool.lean`. Eleven accounts, side A's token program possibly a duplicate of SPL Token
(`walkOpen`). `openPool_ok`: every check, in the state before (`OpenOk`, with the vaults' and the LP mint's in full:
`VaultOk`, `LpMintOk`); the authority is the address `["auth", pool, bump]` derives unless it signed
(`Kit.systemAllocateSigned_ok`); and the state after is *exactly* `openedPool` of the state the authority's
zero-byte allocation left, a state that differs from the one before only in the 200 bytes below the stack. Both
mints are `MintHarmless` (the extension allowlist above). A vault's `empty` is its public amount (offset 64) at
zero: Token-2022's confidential balances and the non-confidential-credits flag live in extension fields the check
does not read. One more assumption: `Kit.AllocateZeroSpec`.

## Layer 2: initializing Config

`LaunchpadProofs/Cpi.lean`: `cpiExec_ok`, the program's own call helper with one to four accounts: the frame it
lays out and the call it makes. `LaunchpadProofs/Invoke.lean`: `invoke_ok` (what a successful call keeps of the
memory its handler proposed), raw-memory lemmas, and the System program's `Allocate` and `Assign` as properties
(`AllocateSpec`, `AssignSpec`), each shown met by lean-svm's own model. `LaunchpadProofs/InitConfig.lean`:
`createConfig_ok` (Allocate of 384 bytes, then Assign to this program), `initConfig_ok` and
`entrypoint_initConfig`: a successful InitConfig checked `InitOk` (among it: the signer is the program's upgrade
authority, as the program's ProgramData records it); the global authority is `["auth", config, authBump]` unless
it signed; after the three System calls only Config's owner, length and data changed above the stack; the final
state is exactly `initedConfig` of that state (the record, then the default parameters, the least time between
buybacks, an hour, among them); the LEAN mint is `MintHarmless`. Config did not sign, so under
Agave's signer rule its address is the one `["config", bump]` derives for the program (`createConfig_pda`,
`LaunchpadProofs/Signers.lean`): the System calls that create it could only have been signed by those seeds. The
bump is the instruction's, so one Config per bump is possible; each is the program's own address, and each pool
takes only the Config it was created under ("A pool's Config", above).

## Layer 2: buyback and burn

`LaunchpadProofs/Buyback.lean`. Thirteen accounts (`walkBuyback`). `buybackAndBurn_ok` and
`entrypoint_buybackAndBurn`: a successful BuybackAndBurn checked `BuybackOk` (Config's keeper signed; Config
records the authority, buyback vault, LEAN pool, LEAN mint and burn account given; the pool records its authority,
vaults and mints); it spent `buyIn` SOL (the amount asked, at most the buyback vault's balance and Config's cap,
more than 0) on lean-amm's `swapStep` against the pool's reserves; and `BuybackDone`: the buyback vault paid that
wSOL into the SOL vault, the LEAN vault paid the LEAN out into the burn account, which burnt it at once (its
balance ends as it began, the supply fell by exactly that much, and the account is of the LEAN mint and owned by
Config's authority); the pool's reserves are the swap's and its volume rose by the SOL; Config's totals rose by
the SOL, the LEAN and one buyback (statistics, `satAdd`); the last buyback was none or at least Config's interval
before the clock's time, which is now the last buyback's; nothing else above the stack changed;
each vault paid only on a call signed for its authority. The clock's time is carried through the four calls by
`KeepsClock` (`kc_transferSigned`, `kc_burnSigned`: no call the program makes changes it). Two more assumptions:
Token-2022's `TransferChecked` and `BurnChecked` for the LEAN mint.

## Layer 2: launch

`LaunchpadProofs/Launch.lean` (the parts), `LaunchpadProofs/Metadata.lean` (the two metadata calls) and
`LaunchpadProofs/LaunchMain.lean` (the whole). Fourteen accounts (`walkLaunch`). `launch_ok` and
`entrypoint_launch`: a successful Launch checked `LaunchOk` (the instruction data's name, symbol and URI lengths; no
duplicates; the creator and the pool signed; the pool this program's, a pool's size and fresh; Config; the System
program, SPL Token, Token-2022 and the wSOL mint; the authority not a signer; the mint as `LaunchMintOk` says:
Token-2022's, 234 bytes, supply 0, 6 decimals, its minting authority the pool's authority, no freezing authority,
one extension, the metadata pointer to itself with no authority; the two vaults and the LP mint the authority's,
empty; the mint and the token vault writable). `LaunchMintOk` is the program's checks, field by field; it does not
by itself say the bytes decode as a Token-2022 mint (Token-2022 also requires the padding before byte 165 to be
zero). The writable flags are not checked by the program: `MintTo` requires them, so every successful launch had
them (`tokenMintToSigned_writable`). The authority is `["auth", pool, bump]` unless it signed.

Then `Launched`: the pool's record is exactly `PoolRecord` (every field: the keys given, Config's parameters at the
time, the curve's reserves, the launch slot); the mint's supply is `supply`, all of it in the token vault; the mint's
minting authority is revoked (its 36 bytes zero); the rest of the mint's first 234 bytes are as they were; Config's
count of launches rose by one; nothing else above the stack changed outside the mint's data length and its data up
to 560 bytes (the mint's lamports included); the clock and the handler are as they were. The record ends with
Config's address (`kConfig`), and is zero elsewhere from byte 328 (`tail`, `tail2`). And `LaunchMetadata`: the
mint's data ends with its token-metadata entry, byte for byte (`metaEntry`): update authority none (32 zero bytes),
so no one can change it; the mint's own address; the name, symbol and URI from the instruction (`launchStrings`);
no additional fields; the length Token-2022 gives it (`acctLen`: 318 bytes and the strings', 2 more if that is a
multisig's 355), the rest zero.

Then the creator's buy: if the instruction asks for none (0 at byte 2), nothing else changed; if it asks for one,
it is `Bought` (the curve buy of `Buy.lean`, with no surcharge, from the state `Launched` describes) of at most
Config's cap (`supply / 10000 * devBuyCap`), and the metadata is still `LaunchMetadata`. The buy pays the tokens to
account 12, which must be a token account of the creator's own: at least 165 bytes, its owner field (bytes 32 to 64)
the creator's key (`LaunchDone`); Token-2022's transfer checks its mint.

Four more Token-2022 assumptions, one per call (`MetadataInitSpec`, `MetadataUpdateSpec`, `MintToSpec`,
`RevokeSpec`; see the table). The transfer assumptions for the creator's buy are premises inside `LaunchDone`
(`TransferSpecAll` for SPL Token, `TransferSpec P` for Token-2022 with `MintLocal P` of the mint as the launch left
it), asked of the buy alone.

## For auditors

**Reproduce.** From `program/`, with the toolchain in `lean-toolchain`: `make audit`. It builds every proof (Lean's
kernel checks each one), fails on any `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`,
`unsafe`, `opaque` or `partial def` in `LaunchpadProofs/`, `Launchpad/Verify.lean` and the program source the proofs
unfold and lean-svm compiles (`Launchpad/Program.lean`, `LeanAmm/Program.lean`, `LeanAmm/Math.lean`; comments
stripped first), re-runs every instruction under the witness handler (`LaunchpadProofs/WitnessRuns.lean`, below),
and fails unless every
launchpad theorem in `scripts/Axioms.lean` rests on `propext`, `Classical.choice` and `Quot.sound` only. lean-amm's
own `LeanAmm.Verify` theorems are printed there for comparison; they also rest on `bv_decide`'s native
certificates, which is why the launchpad re-proves the one it uses (`LaunchpadProofs/AmmMath.lean`).

**What is proven, and what is not yet.**
* Layer 2's theorems are about the Lean source, `Launchpad.entrypoint`, run by lean-svm's `SolanaM` semantics.
  They say nothing yet about `build/launchpad.so`: that is Layer 3, not started (see the tracker). Until it is
  done, a compiler bug in lean-svm would not be caught by these proofs.
* They are partial-correctness statements: *if* an instruction succeeds, then the stated checks held and exactly
  the stated changes happened. They do not claim that a valid request succeeds, and they say nothing of a failed
  run: the source returns its error with whatever state it had reached; on Solana a failed transaction's program
  writes are rolled back (its fee is still charged, and a durable nonce may advance).
* "Nothing else changed" (each theorem's `frame`) covers every byte at or above the stack pointer, which
  includes every account's lamports, owner, flags and data, not only the fields named.
* The protocol-wide invariants ("Layer 2 strategy") are not yet proven; the per-instruction theorems are.

**The contracts are consistent, and admit the program's own runs.** Every `entrypoint_…` theorem reads "the run
succeeded → the handler meets these contracts → conclusion". A handler that refuses every call meets every contract,
so that alone shows nothing; were the contracts contradictory, or at odds with the calls the program makes, no run
could both succeed and meet them, and the theorems would be true of no run. Two checks rule this out:
* `witH_all` (`LaunchpadProofs/Witness.lean`, checked by the kernel): one handler, `witH`, meets every contract
  the theorems take, together: `TransferSpec` for both token programs and every mint policy, `TokenBurnSpec`,
  `TokenBurnCheckedSpec`, `MintToSpec`, `RevokeSpec`, `MetadataInitSpec`, `MetadataUpdateSpec`,
  `AllocateZeroSpec`, `AllocateSpec` and `AssignSpec`. It answers each call as the token programs do when they
  succeed (checking what the contract lists, writing exactly what it says) and lean-svm's model of the System
  program; it does not check signatures, seeds or extensions, so it shows consistency, not that Agave is `witH`.
* `LaunchpadProofs/WitnessRuns.lean` (evaluated by Lean, not the kernel): the source entrypoint runs under `witH`
  on one recorded input per instruction (all 15, and Launch with and without the creator's buy), the loader's
  input exactly as Agave serializes it for the compiled program in the Rust tests (`witness/`, `make witness`).
  Every run succeeds, and every account the program owns ends byte for byte as the compiled program left it in
  LiteSVM. A contract no successful run could meet, or a source that differs from the build on these runs, fails
  the build and the audit.

**Design choices reviewers asked about.** Kept as they are, on purpose:
* Sweep pays the buyback and treasury ledgers in one instruction, so a treasury account that can no longer receive
  blocks both until the admin points Config at another (`SetRole`).
* Launch, Graduate, Sweep and Claim take Config writable, for its running totals; every one of them therefore
  write-locks the one Config account. The totals are kept for the site's statistics; the cost is that these four
  instructions are serialized protocol-wide within a block.

**Which real runs a theorem covers.** Every program assumption (`TransferSpec`, `MintToSpec`,
`MetadataInitSpec`, …) is a `∀` over all memories and calls. The real token programs do not meet several of them on
*every* memory: they accept call shapes, encodings or states the spec excludes (an Assign that keeps the owner, an
Allocate on an account with data, a mint's authority option with nonzero padding bytes, a balance above the supply,
a data length Agave would refuse on writeback). That does not make a theorem vacuous for real runs. A run evaluates
the handler only on the calls it makes. Take the real program as `h`, and let `h'` answer those calls as `h` does
and refuse every other. The run under `h'` is the same run, and `h'` meets the spec exactly when each call the run
makes behaves as the spec says. So a theorem **covers a real run when each call that run makes behaves as the spec
describes**. Our calls are of one shape each: the one Assign changes Config's owner from System to this program; the
one Allocate is 384 bytes on an account that started empty; the LP mint's authority option is written by SPL Token;
balances and supplies are those token programs produce. The specs also constrain the whole memory a handler
proposes, of which the runtime copies back only the writable accounts' bytes: a faithful handler proposes nothing
outside the accounts it writes, so it meets them; and the theorems' frames are stated on the caller's memory after
the copy. lean-svm accepting more than Agave (a length change Agave refuses, a flag byte above 1) only widens the
runs the theorems cover.

**Roles by position.** The contracts name a call's accounts by their place among its infos; Agave resolves an
instruction's metas by key. The program's call helper builds both from one table, in the same order
(`metas_infos_keys`: the `i`-th meta's key is the `i`-th info's), and writes each flag as 0 or 1, so on every call
the program makes the two agree. `cpiExec_ok` itself says where the data and the seeds are (pointers and lengths),
not what they hold: each call site proves its bytes (the discriminators, the amounts, the metadata strings).

**Signer clauses.** A `signer` conclusion reads: for every signer set `cs` and program id `pid` with Agave's rule
(`AgaveSigners h cs pid`), if the key did not sign (`¬ cs key`), it is the address the seeds derive for `pid`. To use
one, take `cs := InputSigners s accs` (the keys the input marks as signers) and `pid` the 32 bytes at `progIdOf s`
(`LaunchpadProofs/Signers.lean`). `not_inputSigner` turns the program's own check that the account's signer flag
is clear (with no other input record holding its key) into `¬ cs key`. `progIdOf s` is the program id when the
input is the loader's serialization: `InputLaidOut` bounds the accounts, not the instruction data's length, so a
reader taking an arbitrary `s` should add that bound (InitConfig states it: at most 10 KiB).

**Search, not proof.** Files that set `launchpad.aomega` run `omega` after clearing the address facts the goal
does not use (`LaunchpadProofs/Omega.lean`). It changes only how long the search takes; the kernel checks the same
kind of proof.

**Trust base.** Lean's kernel; lean-svm's model of the runtime (`SvmState`, `SolanaM`, syscalls, the CPI handler
as a function of memory); lean-solana-kit's lemmas (themselves kernel-checked, standard axioms). Each theorem
names its remaining assumptions as hypotheses; there are no others. The external assumptions of the entrypoint
theorems:

| Hypothesis | Meaning | Used by |
|---|---|---|
| `Spec.InputLaidOut s` | the input region is laid out as the loader serializes it (account count, each account in range, data ≤ 10 MiB) | every `entrypoint_…` theorem that calls another program |
| `s.stackSp = 0x200001000` | the loader's initial stack pointer | same |
| `TransferSpec P h K`, `TransferSpecAll h K` | the token program at `K`'s `TransferChecked`, when it succeeds, on a call whose two accounts differ and whose mint's bytes have `P` (`TransferSpecAll`: any mint): the mint is initialized (at least 82 bytes, `is_initialized` 1) and its decimals are the ones given; both accounts are of the mint; the authority is the source's delegate with allowance for the amount or, if it is not the delegate, the source's owner (the real programs try the delegate first); the balances move by exactly the amount; if the source is native (wrapped SOL), both accounts' lamports move with them; on the delegate path the allowance falls by the amount (and the delegate option may be cleared); nothing else written | Sweep, Claim, Buy, Sell, Swap, Deposit, Withdraw, BuybackAndBurn; Launch's creator buy (a premise inside `LaunchDone`) |
| `MintLocal P s mint` | `P` holds of the mint's data bytes (`P (bytesAt mem (mint + 88) len)`): a property of the bytes alone, so it does not depend on where the mint lies | with `TransferSpec P` on Token-2022: Buy, Sell, Swap and Deposit/Withdraw for sides on Token-2022, BuybackAndBurn; Launch's creator buy, of the mint as the launch left it |
| `MintToSpec h tokenProgramKey` | SPL Token's `MintTo`, when it succeeds: the destination is of the mint, the mint's authority is the one given, and the supply and the destination's balance rise by exactly the amount; nothing else written | Deposit |
| `MintToSpec h token2022Key` | the same for Token-2022 | Launch (the supply, to the token vault) |
| `MetadataInitSpec h token2022Key` | Token-2022's token-metadata `Initialize`, when it succeeds on a 234-byte mint whose one extension is the metadata pointer: the mint was writable; its data grows by the metadata entry (`metaEntry`: type 19, its length, the update authority's and the mint's addresses from the call's second and third accounts, the instruction's strings after the discriminator, no additional fields), to `acctLen` of 298 bytes and the instruction's length, within the runtime's 10 KiB, zero-padded; both copies of the length become that; nothing else written outside the call's four 56-byte account infos (not the lamports, not the first 234 bytes) | Launch |
| `MetadataUpdateSpec h token2022Key` | Token-2022's token-metadata `UpdateAuthority`, when it succeeds on a mint whose data ends with its metadata entry (`MetadataLast`, what `Initialize` leaves): the mint was writable; the entry's update authority (32 bytes at 238) becomes the 32 bytes after the discriminator; nothing else written outside the call's two account infos (not the lamports, not the length) | Launch |
| `RevokeSpec h token2022Key` | Token-2022's `SetAuthority` of the minting authority to none, when it succeeds: the mint was writable, at least 82 bytes, its minting authority set to the authority given; it zeroes those 36 bytes and writes nothing else | Launch |
| `TokenBurnSpec h tokenProgramKey` | SPL Token's `Burn`, when it succeeds: the account is of the mint, the mint initialized, both writable; either the account is owned by the System program or the incinerator (`Unowned`: no authority is checked, as the real programs do) or the authority is its delegate with allowance or else its owner; balance and supply held the amount and fall by it; on the delegate path the allowance falls by it; nothing else written but the account's delegate option and allowance | Withdraw (which itself requires the LP account's owner to be the signing user, so the `Unowned` path cannot burn someone else's LP) |
| `TokenBurnCheckedSpec P h token2022Key` | Token-2022's `BurnChecked`, when it succeeds, for mints whose bytes have `P`: what `TokenBurnSpec` says, and the decimals given are the mint's. lean-svm's `defaultCpiHandler` does not model it | BuybackAndBurn |
| `AllocateZeroSpec h` | the System program's `Allocate` of zero bytes, when it succeeds, writes nothing outside its account's 56-byte info record | OpenPool, InitConfig, Launch |
| `AllocateSpec h` | the System program's `Allocate(space)`, when it succeeds (the call's info below the account's record, its length field below its data): the account was writable and empty, space ≤ 10 KiB; both length copies become the space, that much data is zeroed, nothing else written. lean-svm's `defaultCpiHandler` meets it (`defaultCpiHandler_allocate`) | InitConfig |
| `AssignSpec h` | the System program's `Assign(owner)`, when it succeeds (the owner bytes below the account's owner field): the account was writable, its owner becomes those 32 bytes, nothing else written. `defaultCpiHandler` meets it (`defaultCpiHandler_assign`) | InitConfig |
| `(s.readU64 (ixAt s)).toNat ≤ 10240` | the instruction data is at most 10 KiB (the runtime's limit for a call's data); places the program id past the accounts | InitConfig |
| `AgaveSigners` | Agave's rule for which signatures a CPI may carry | only the `signer` conclusions (see "Signer clauses") |

Layer 1's theorems stand alone and have their own domains, which the entrypoint proofs discharge where they use
them:

| Theorem | Hypotheses besides the run |
|---|---|
| `feeSplit_ok`, `curveSellStep_ok`, the AMM steps (`AmmMath.lean`) | at least 32 bytes of stack |
| `curveBuyStep_ok` | at least 64 bytes of stack |
| `mulDiv64_ok`, `mulDiv64Ceil_ok`, `feeSplit_fee` | the stack given, at least 8 (16) bytes |
| `surcharge_le`, `surcharge_eq` | start and duration below 2^16 (they are read from 16-bit fields) |
| `surcharge_antitone` | the same, and the elapsed slots below 2^64 − 1 (so one more does not wrap) |

The administrative instructions read the accounts the input lists in full: SetRole's target cannot be the
signing admin (Agave serializes a repeated account as a duplicate), so appointing the admin as keeper, or the admin
again, is two calls or none.

**Where to look.** `LaunchpadProofs/Checks.lean` (the input walk `acc`, `nAcc`, `opOf`, `progIdOf`, and the entry
tactic), `Layout.lean` (account spacing from `InputLaidOut`), `Keeps.lean` (`Ends`, what each step keeps),
`Cpi.lean` and `Invoke.lean` (the call helper and the syscall), `TokenSpec.lean` (the token programs' contracts),
`Signers.lean` (signer clauses, Config's address), `Metadata.lean` (Launch's two metadata calls), then one file per
instruction; each ends with its `entrypoint_…` theorem. The `Hold` wrapper in `Buy.lean` is the identity (`def Hold (p : Prop) : Prop := p`); it
only keeps `omega` from case-splitting on Layer 1 facts.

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
