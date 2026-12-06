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
| Layer 1: lean-amm's swap, deposit, withdraw steps | re-proven on the kit's multiply-and-divide (`LaunchpadProofs/AmmMath.lean`), standard axioms only |
| L3.1 conventions | surveyed (below) |
| L3.2 FunRefines | |
| L3.3 refine_fun | |
| L3.4 generator | |
| L3.5 functions of launchpad.so | |
| Layer 2 infrastructure | `LaunchpadProofs/Checks.lean`: stepping lemmas (`run_simp`), the input walk (`acc`, `nAcc`, `opOf`, `progIdOf`), `checkPool_ok`, `checkPoolRead_ok`, `checkConfig_ok`, `addAt_ok` |
| Layer 2 per instruction (15) | 15 of 15: Graduate, UpdateParams, SetRole, SetLeanPool, Sweep, Claim, Buy, Sell, Swap, Deposit, Withdraw, OpenPool, InitConfig, BuybackAndBurn, Launch (`entrypoint_…`) |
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

## Layer 2: deposits and withdrawals

`LaunchpadProofs/Liquidity.lean`. Fourteen accounts, the last two (each side's token program) possibly
duplicates: `walkLiq` is the walk with the program's own resolution of those (`tokenProgramAt_ok`), so the
theorems are still about the walk's accounts, not chosen ones. `deposit_ok`: the first deposit
(`FirstDeposit`: the mints' owner, initialization and decimals checked, `firstShares` above the 1,000 locked) or a
later one (`LaterDeposit`: lean-amm's `depositStep`), then `Deposited` (the two payments in, the LP minted, the
record, the frame, the signer). `withdraw_ok`: the pool's locked shares stay (`shares ≤ supply − locked`),
lean-amm's `withdrawStep`, then `Withdrawn` (the LP burned from the user's own LP account, the two payments out,
the record, the frame, the signer). Two more token-program assumptions, for the LP mint (SPL Token):
`Kit.MintToSpec` and `Kit.BurnSpec`. Both sides' token programs may be Token-2022, so both mints are assumed to
have `P`. Not restated: `firstShares`'s value (an integer square root; the theorem names the program's function)
and the result of the first deposit's walk over Token-2022 extensions (proven only to read nothing but the mint).

## Layer 2: opening a pool

`LaunchpadProofs/OpenPool.lean`. Eleven accounts, side A's token program possibly a duplicate of SPL Token
(`walkOpen`). `openPool_ok`: every check, in the state before (`OpenOk`, with the vaults' and the LP mint's in full:
`VaultOk`, `LpMintOk`); the authority is the address `["auth", pool, bump]` derives unless it signed
(`Kit.systemAllocateSigned_ok`); and the state after is *exactly* `openedPool` of the state the authority's
zero-byte allocation left, a state that differs from the one before only in the 200 bytes below the stack. One more
assumption: `Kit.AllocateZeroSpec`.

## Layer 2: initializing Config

`LaunchpadProofs/Cpi.lean`: `cpiExec_ok`, the program's own call helper with one to four accounts: the frame it
lays out and the call it makes. `LaunchpadProofs/Invoke.lean`: `invoke_ok` (what a successful call keeps of the
memory its handler proposed), raw-memory lemmas, and the System program's `Allocate` and `Assign` as properties
(`AllocateSpec`, `AssignSpec`), each shown met by lean-svm's own model. `LaunchpadProofs/InitConfig.lean`:
`createConfig_ok` (Allocate of 384 bytes, then Assign to this program), `initConfig_ok` and
`entrypoint_initConfig`: a successful InitConfig checked `InitOk` (among it: the signer is the program's upgrade
authority, as the program's ProgramData records it); the global authority is `["auth", config, authBump]` unless
it signed; after the three System calls only Config's owner, length and data changed above the stack; the final
state is exactly `initedConfig` of that state. Not stated: that Config's address is `["config", bump]` (the specs
do not model the signer check).

## Layer 2: buyback and burn

`LaunchpadProofs/Buyback.lean`. Thirteen accounts (`walkBuyback`). `buybackAndBurn_ok` and
`entrypoint_buybackAndBurn`: a successful BuybackAndBurn checked `BuybackOk` (Config's keeper signed; Config
records the authority, buyback vault, LEAN pool, LEAN mint and burn account given; the pool records its authority,
vaults and mints); it spent `buyIn` SOL (the amount asked, at most the buyback vault's balance and Config's cap,
more than 0) on lean-amm's `swapStep` against the pool's reserves; and `BuybackDone`: the buyback vault paid that
wSOL into the SOL vault, the LEAN vault paid the LEAN out into the burn account, which burnt it at once (its
balance ends as it began, the supply fell by exactly that much, and the account is of the LEAN mint and owned by
Config's authority); the pool's reserves are the swap's and its volume rose by the SOL; Config's totals rose by
the SOL, the LEAN and one buyback; the last buyback's time is the clock's; nothing else above the stack changed;
each vault paid only on a call signed for its authority. The clock's time is carried through the four calls by
`KeepsClock` (`kc_transferSigned`, `kc_burnSigned`: no call the program makes changes it). Two more assumptions:
Token-2022's `TransferChecked` and `BurnChecked` for the LEAN mint.

## Layer 2: launch

`LaunchpadProofs/Launch.lean` (the parts) and `LaunchpadProofs/LaunchMain.lean` (the whole). Fourteen accounts
(`walkLaunch`). `launch_ok` and `entrypoint_launch`: a successful Launch checked `LaunchOk` (the instruction data's
name, symbol and URI lengths; no duplicates; the creator and the pool signed; the pool this program's, a pool's size
and fresh; Config; the System program, SPL Token, Token-2022 and the wSOL mint; the authority not a signer; the mint
as `LaunchMintOk` says: Token-2022's, 234 bytes, supply 0, 6 decimals, its minting authority the pool's authority, no
freezing authority, one extension, the metadata pointer to itself with no authority; the two vaults and the LP mint
the authority's, empty). The authority is `["auth", pool, bump]` unless it signed. Then `Launched`: the pool's record
is exactly `PoolRecord` (every field: the keys given, Config's parameters at the time, the curve's reserves, the
launch slot); the mint's supply is `supply`, all of it in the token vault; the mint's minting authority is revoked
(its 36 bytes zero); the rest of the mint's first 234 bytes are as they were; Config's count of launches rose by
one; nothing else above the stack changed, outside the mint's account and the 10 KiB past its data (where
Token-2022 writes the metadata); the clock and the handler are as they were. Then the creator's buy: if the
instruction asks for none (0 at byte 2), nothing else changed; if it asks for one, it is `Bought` (the curve buy of
`Buy.lean`, with no surcharge, from the state `Launched` describes) of at most Config's cap
(`supply / 10000 * devBuyCap`).

Four more Token-2022 assumptions, one per call (`MetadataInitSpec`, `MetadataUpdateSpec`, `MintToSpec`,
`RevokeSpec`; see the table). The metadata calls are specified only by where they may write, not by what: the
theorem does not state the metadata's contents (name, symbol, URI) or that its update authority is none afterwards.
The transfer assumption for the creator's buy is `TransferCheckedSpecFor P` with `P` holding of the launch's mint
whatever its contents (`∀ m l, P m (acc s 1 + 88) l`), because the launch changes that mint before the buy; take
`P := fun _ d _ => d = acc s 1 + 88`.

## For auditors

**Reproduce.** From `program/`, with the toolchain in `lean-toolchain`: `make audit`. It builds every proof (Lean's
kernel checks each one), fails on any `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`,
`unsafe`, `opaque` or `partial def` in `LaunchpadProofs/` and `Launchpad/Verify.lean`, and fails unless every
launchpad theorem in `scripts/Axioms.lean` rests on `propext`, `Classical.choice` and `Quot.sound` only. lean-amm's
own `LeanAmm.Verify` theorems are printed there for comparison; they also rest on `bv_decide`'s native
certificates, which is why the launchpad re-proves the one it uses (`LaunchpadProofs/AmmMath.lean`).

**What is proven, and what is not yet.**
* Layer 2's theorems are about the Lean source, `Launchpad.entrypoint`, run by lean-svm's `SolanaM` semantics.
  They say nothing yet about `build/launchpad.so`: that is Layer 3, not started (see the tracker). Until it is
  done, a compiler bug in lean-svm would not be caught by these proofs.
* They are partial-correctness statements: *if* an instruction succeeds, then the stated checks held and exactly
  the stated changes happened. They do not claim that a valid request succeeds (a failed instruction changes
  nothing on Solana).
* "Nothing else changed" (each theorem's `frame`) covers every byte at or above the stack pointer, which
  includes every account's lamports, owner, flags and data, not only the fields named.
* Instructions not yet proven at Layer 2: see the tracker.

**Trust base.** Lean's kernel; lean-svm's model of the runtime (`SvmState`, `SolanaM`, syscalls, the CPI handler
as a function of memory); lean-solana-kit's lemmas (themselves kernel-checked, standard axioms). Each theorem
names its remaining assumptions as hypotheses; there are no others:

| Hypothesis | Meaning | Used by |
|---|---|---|
| `Spec.InputLaidOut s` | the input region is laid out as the loader serializes it (account count, each account in range, data ≤ 10 MiB) | every `entrypoint_…` theorem that calls another program |
| `s.stackSp = 0x200001000` | the loader's initial stack pointer | same |
| `TransferCheckedSpec h tokenProgramKey` | SPL Token's `TransferChecked`, when it succeeds, moves exactly the amount between the two balances and writes nothing else | Sweep, Claim, Buy, Sell, Swap, Deposit, Withdraw, BuybackAndBurn, Launch (the creator's buy) |
| `TransferCheckedSpecFor P h token2022Key`, `MintLocal P s mint` | the same for Token-2022, for mints satisfying a property `P` of their own data, which the trade's mint satisfies | Buy, Sell, Swap (side A on Token-2022), Deposit and Withdraw (either side), BuybackAndBurn (the LEAN leg); Launch with `∀ m l, P m (acc s 1 + 88) l` in place of `MintLocal` |
| `MintToSpec h tokenProgramKey` | SPL Token's `MintTo`, when it succeeds: the destination is of the mint, the mint's authority is the one given, and the supply and the destination's balance rise by exactly the amount; nothing else written | Deposit |
| `MintToSpec h token2022Key` | the same for Token-2022 | Launch (the supply, to the token vault) |
| `MetadataInitSpec h token2022Key` | Token-2022's token-metadata `Initialize`, when it succeeds: the mint was writable; its data grows by at most 10 KiB; it writes nothing outside the mint's lamports, length and data (grown by at most 10 KiB) and the call's account records, and nothing in the mint's first 234 bytes of data | Launch |
| `MetadataUpdateSpec h token2022Key` | Token-2022's token-metadata `UpdateAuthority`, when it succeeds: it writes nothing outside the mint's lamports and data, nothing past the data's length, not the length, nothing in the first 234 bytes, and not the call's account records | Launch |
| `RevokeSpec h token2022Key` | Token-2022's `SetAuthority` of the minting authority to none, when it succeeds: the mint was writable, at least 82 bytes, its minting authority set to the authority given; it zeroes those 36 bytes and writes nothing else | Launch |
| `BurnSpec h tokenProgramKey` | SPL Token's `Burn`, when it succeeds: the account is of the mint and owned by the authority given, held the amount, and its balance and the supply fall by exactly it; nothing else written | Withdraw |
| `BurnCheckedSpecFor P h token2022Key` | Token-2022's `BurnChecked(amount, decimals)`, when it succeeds, for mints satisfying `P` (the LEAN mint, with `MintLocal`): what `BurnSpec` says, and the decimals given are the mint's. Unlike the System specs, lean-svm's `defaultCpiHandler` does not model this instruction, so no model is shown to meet it | BuybackAndBurn |
| `AllocateZeroSpec h` | the System program's `Allocate` of zero bytes, when it succeeds, writes nothing outside its account's 56-byte info record | OpenPool, InitConfig, Launch |
| `AllocateSpec h` | the System program's `Allocate(space)`, when it succeeds (the call's info below the account's record, its length field below its data): the account was writable and empty, space ≤ 10 KiB; both length copies become the space, that much data is zeroed, nothing else written. lean-svm's `defaultCpiHandler` meets it (`defaultCpiHandler_allocate`) | InitConfig |
| `AssignSpec h` | the System program's `Assign(owner)`, when it succeeds (the owner bytes below the account's owner field): the account was writable, its owner becomes those 32 bytes, nothing else written. `defaultCpiHandler` meets it (`defaultCpiHandler_assign`) | InitConfig |
| `(s.readU64 (ixAt s)).toNat ≤ 10240` | the instruction data is at most 10 KiB (the runtime's limit for a call's data); places the program id past the accounts | InitConfig |
| `AgaveSigners` | Agave's rule for which signatures a CPI may carry | only the `signer` conclusions |

**Where to look.** `LaunchpadProofs/Checks.lean` (the input walk `acc`, `nAcc`, `opOf`, `progIdOf`, and the entry
tactic), `Layout.lean` (account spacing from `InputLaidOut`), then one file per instruction; each ends with its
`entrypoint_…` theorem. The `Hold` wrapper in `Buy.lean` is the identity (`def Hold (p : Prop) : Prop := p`); it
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
