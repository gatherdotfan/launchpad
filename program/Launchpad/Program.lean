import LeanAmm.Program

/-!
# The launchpad program

A token launchpad and AMM on Solana, compiled to sBPF v3 by lean-svm. Forked from lean-amm
(`LeanAmm.Program`, whose account checks and step functions this file reuses unchanged, and whose
proofs about them still hold). 50% of every protocol fee buys back and burns LEAN; 50% goes to the
treasury. Every pool trades a token (A) against wrapped SOL (B), and every fee is taken from the SOL leg.

## Accounts

Config, the PDA `["config", bump]` (384 bytes):

    [0..8] magic "LPCONFIG"   [8] version   [9] config bump   [10] global authority bump
    [16] admin  [48] keeper  [80] treasury (a wSOL token account)  [112] LEAN mint  [144] LEAN pool
    [176] buyback vault (wSOL, the global authority's)  [208] burn account (LEAN, the global authority's)
    [240] global authority, the PDA ["auth", config, bump]
    [272] curve fee bps  [274] curve creator bps  [276] snipe start bps  [278] snipe slots
    [280] creator-buy cap bps  [282] AMM LP bps  [284] AMM protocol bps  [286] AMM creator bps (u16 each)
    [288] graduation SOL  [296] max buyback SOL per call  [304] last buyback time
    [312] SOL spent on buybacks  [320] LEAN burnt  [328] buybacks  [336] SOL swept to the treasury
    [344] SOL paid to creators  [352] launches  [360] graduations  [368] SOL swept to the buyback vault

Pool (512 bytes, a new keypair account owned by the program). Bytes 0..256 keep lean-amm's layout
(mint A is the token, mint B is wSOL; "fee" is the LP fee), with its own magic "LPPOOL01":

    [256] layout version  [257] phase (0 curve, 1 complete, 2 AMM)  [258] kind (0 launch, 1 open)
    [260] curve fee bps  [262] curve creator bps  [264] snipe start bps  [266] snipe slots
    [268] AMM LP bps  [270] AMM protocol bps  [272] AMM creator bps
    [280] creator  [312] launch slot  [320] graduation SOL  [328] locked shares
    [336] creator owed  [344] buyback owed  [352] treasury owed
    [360] SOL volume  [368] fees  [376] paid to the creator  [384] to buyback  [392] to the treasury

In a curve, reserve A is the tokens still for sale, reserve B the real SOL; the virtual reserves are
`Vt = 800M/3` tokens and `Vs = G/3` SOL. The SOL vault holds reserve B plus the three ledgers.

## Instructions (first byte)

    0  InitConfig        [0, config bump, global auth bump]
                         authority (S,W), config (W), program, program data, global authority (W), wSOL mint,
                         buyback vault, LEAN mint, burn account, treasury, keeper, system, token, token-2022
    1  UpdateParams      [1, 8 × u16 bps (as Config 272..288), graduation SOL u64, max buyback u64]
                         admin (S), config (W)
    2  Set               [2, what (0 keeper, 1 admin, 2 treasury)]      admin (S), config (W), new
                         (the new holder cannot be the signing admin itself: it is a distinct account)
    3  SetLeanPool       [3]                                            admin (S), config (W), pool
    4  Launch            [4, bump, dev buy u64, dev min out u64, name len, symbol len, uri len, name, symbol, uri]
                         creator (S), mint (W), pool (S,W), authority (W), token vault (W), SOL vault (W),
                         LP mint, config (W), wSOL mint, system, token, token-2022, the account the creator's
                         tokens go to (W), creator's wSOL (W) (the last two and the SOL vault are written only
                         by a creator buy)
    5  CurveBuy          [5, SOL in u64, min tokens u64]
    6  CurveSell         [6, tokens u64, min SOL u64]
                         user (S), pool (W), authority, mint, wSOL mint, token vault (W), SOL vault (W),
                         user's token (W), user's wSOL (W), token-2022, token
    7  Graduate          [7]                                            pool (W), config (W)
    8  OpenPool          [8, bump]
                         pool (S,W), authority (W), mint A, wSOL mint, vault A, vault B, LP mint, system,
                         token, token program of A (or a duplicate of token), config
    9  Deposit           [9, max A, max B, min shares]    as lean-amm's (14 accounts)
    10 Withdraw          [10, shares, min A, min B]        as lean-amm's
    11 Swap              [11, direction (0: tokens for SOL, 1: SOL for tokens), amount in, min out]
                         user (S), pool (W), authority, mint A, wSOL mint, vault A (W), vault B (W),
                         user's A (W), user's wSOL (W), token program of A, token (or a duplicate of
                         the token program of A, when both are SPL Token)
    12 Sweep             [12]  pool (W), authority, wSOL mint, SOL vault (W), config (W), buyback vault (W),
                         treasury (W), token
    13 ClaimCreatorFees  [13]  creator (S), pool (W), authority, wSOL mint, SOL vault (W), creator's wSOL (W),
                         token, config (W)
    14 BuybackAndBurn    [14, max SOL in u64, min LEAN out u64]
                         keeper (S), config (W), global authority, buyback vault (W), LEAN pool (W),
                         LEAN pool authority, LEAN vault (W), LEAN pool's SOL vault (W), LEAN mint (W),
                         wSOL mint, burn account (W), token, token-2022

Events are logged with `sol_log_64`, first value the event: 1 launch, 2 trade, 3 graduate, 4 sweep,
5 claim, 6 buyback.
-/

open LeanSVM
open LeanSVM.Math
open LeanSVM.CPI
open LeanAmm (nextDistinct requireRecorded checkMint checkVault checkLpMint tokenProgramAt
  swapStep depositStep withdrawStep tagAuth locked)

namespace Launchpad

/-! ## Constants -/

/-- "LPCONFIG" and "LPPOOL01", little-endian. -/
abbrev configMagic : UInt64 := 0x4749464e4f43504c
abbrev poolMagic : UInt64 := 0x31304c4f4f50504c
abbrev configSize : UInt64 := 384
abbrev poolSize : UInt64 := 512
abbrev layoutVersion : UInt8 := 1

abbrev phaseCurve : UInt8 := 0
abbrev phaseComplete : UInt8 := 1
abbrev phaseAmm : UInt8 := 2
abbrev kindLaunch : UInt8 := 0
abbrev kindOpen : UInt8 := 1

/-- A launch: 1,000,000,000 tokens of 6 decimals, 80% on the curve, 20% to the AMM. -/
abbrev supply : UInt64 := 1000000000000000
abbrev curveTokens : UInt64 := 800000000000000
abbrev ammTokens : UInt64 := 200000000000000
/-- `Vt = 800M / 3` tokens. -/
abbrev virtTokens : UInt64 := 266666666666666
abbrev launchDecimals : UInt8 := 6
abbrev wsolDecimals : UInt8 := 9

/-- Hard caps on Config's parameters. -/
abbrev capCurveFee : UInt16 := 200
abbrev capCurveCreator : UInt16 := 20
abbrev capSnipeStart : UInt16 := 1900
abbrev capSnipeSlots : UInt16 := 150
abbrev capDevBuy : UInt16 := 1000
abbrev capAmmLp : UInt16 := 100
abbrev capAmmProtocol : UInt16 := 10
abbrev capAmmCreator : UInt16 := 10
abbrev capGraduation : UInt64 := 500000000000
abbrev minGraduation : UInt64 := 3000000
abbrev capBuyback : UInt64 := 1000000000000
/-- The longest the admin may make buybacks wait between calls: 7 days, in seconds. -/
abbrev capBuybackInterval : UInt64 := 604800

/-- Config offsets. -/
abbrev cMagic : UInt64 := 0
abbrev cVersion : UInt64 := 8
abbrev cBump : UInt64 := 9
abbrev cAuthBump : UInt64 := 10
abbrev cAdmin : UInt64 := 16
abbrev cKeeper : UInt64 := 48
abbrev cTreasury : UInt64 := 80
abbrev cLeanMint : UInt64 := 112
abbrev cLeanPool : UInt64 := 144
abbrev cBuybackVault : UInt64 := 176
abbrev cBurn : UInt64 := 208
abbrev cAuth : UInt64 := 240
abbrev cCurveFee : UInt64 := 272
abbrev cCurveCreator : UInt64 := 274
abbrev cSnipeStart : UInt64 := 276
abbrev cSnipeSlots : UInt64 := 278
abbrev cDevBuyCap : UInt64 := 280
abbrev cAmmLp : UInt64 := 282
abbrev cAmmProtocol : UInt64 := 284
abbrev cAmmCreator : UInt64 := 286
abbrev cGraduation : UInt64 := 288
abbrev cMaxBuyback : UInt64 := 296
abbrev cLastBuyback : UInt64 := 304
abbrev cSolSpent : UInt64 := 312
abbrev cLeanBurnt : UInt64 := 320
abbrev cBuybacks : UInt64 := 328
abbrev cTreasurySwept : UInt64 := 336
abbrev cCreatorPaid : UInt64 := 344
abbrev cLaunches : UInt64 := 352
abbrev cGraduations : UInt64 := 360
abbrev cBuybackSwept : UInt64 := 368
/-- The least time between two buybacks, in seconds (the admin's, through UpdateParams). -/
abbrev cBuybackInterval : UInt64 := 376

/-- Pool offsets: lean-amm's first, then the launchpad's. -/
abbrev offMagic  : UInt64 := 0
abbrev offBump   : UInt64 := 8
abbrev offDecA   : UInt64 := 9
abbrev offDecB   : UInt64 := 10
abbrev offFee    : UInt64 := 12
abbrev offMintA  : UInt64 := 16
abbrev offMintB  : UInt64 := 48
abbrev offVaultA : UInt64 := 80
abbrev offVaultB : UInt64 := 112
abbrev offLpMint : UInt64 := 144
abbrev offAuth   : UInt64 := 176
abbrev offResA   : UInt64 := 208
abbrev offResB   : UInt64 := 216
abbrev offShares : UInt64 := 224
abbrev offVirtA  : UInt64 := 232
abbrev offVirtB  : UInt64 := 240
abbrev offVersion : UInt64 := 256
abbrev offPhase : UInt64 := 257
abbrev offKind : UInt64 := 258
abbrev offCurveFee : UInt64 := 260
abbrev offCurveCreator : UInt64 := 262
abbrev offSnipeStart : UInt64 := 264
abbrev offSnipeSlots : UInt64 := 266
abbrev offAmmLp : UInt64 := 268
abbrev offAmmProtocol : UInt64 := 270
abbrev offAmmCreator : UInt64 := 272
abbrev offCreator : UInt64 := 280
abbrev offLaunchSlot : UInt64 := 312
abbrev offGraduation : UInt64 := 320
abbrev offLocked : UInt64 := 328
abbrev offCreatorOwed : UInt64 := 336
abbrev offBuybackOwed : UInt64 := 344
abbrev offTreasuryOwed : UInt64 := 352
abbrev offVolume : UInt64 := 360
abbrev offFees : UInt64 := 368
abbrev offCreatorPaid : UInt64 := 376
abbrev offToBuyback : UInt64 := 384
abbrev offToTreasury : UInt64 := 392
/-- The Config the pool was launched or opened under: Sweep, Graduate and Claim take only that one. -/
abbrev offConfig : UInt64 := 400

-- The launchpad's own errors (custom program errors), as `Err.custom n`.
namespace E
  abbrev badConfig : UInt64 := 1
  abbrev notAdmin : UInt64 := 2
  abbrev aboveCap : UInt64 := 3
  abbrev wrongPhase : UInt64 := 4
  abbrev slippage : UInt64 := 5
  abbrev notKeeper : UInt64 := 6
  abbrev notCreator : UInt64 := 7
  abbrev notUpgradeAuthority : UInt64 := 8
  abbrev badMint : UInt64 := 9
  abbrev notSolPair : UInt64 := 10
  abbrev freezeAuthority : UInt64 := 11
  abbrev devBuyCap : UInt64 := 12
  abbrev leanPoolSet : UInt64 := 13  -- no longer raised: SetLeanPool may replace the pool
  abbrev nothingToDo : UInt64 := 14
  abbrev badString : UInt64 := 15
  abbrev badAccount : UInt64 := 16
  abbrev tooSoon : UInt64 := 17
  abbrev wrongConfig : UInt64 := 18
end E

/-! ## Pinned addresses -/

@[noinline] def keyIs (k : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  return (← loadU64 k 0) == w0 && (← loadU64 k 8) == w1 && (← loadU64 k 16) == w2 && (← loadU64 k 24) == w3

/-- Wrapped SOL, `So11111111111111111111111111111111111111112` (the same on every network). -/
@[inline] def isWsol (k : Ptr) : SolanaM Bool :=
  keyIs k 0x8481abfe57889b06 0x35c01846637f68fb 0x553beb1adc39c4da 0x0100000000f0a098

/-- The upgradeable BPF loader, `BPFLoaderUpgradeab1e11111111111111111111111`. -/
@[inline] def isLoader3 (k : Ptr) : SolanaM Bool :=
  keyIs k 0xb0a1884e91f6a802 0x2bae63f73e1510e2 0xd224c1163db9c200 0x00008004107a53c0

@[noinline] def checkToken2022 (prog : AccountView) : SolanaM Unit := do
  SolanaM.require (← keyIs (AccountView.keyPtr prog) TOKEN_2022_W0 TOKEN_2022_W1 TOKEN_2022_W2 TOKEN_2022_W3)
    Err.incorrectProgramId

@[noinline] def checkWsolMint (m : AccountView) : SolanaM Unit := do
  SolanaM.require (← isWsol (AccountView.keyPtr m)) (Err.custom 10)

/-! ## The arithmetic of each instruction

As in lean-amm, every amount an instruction moves or counts is the result of one of these functions;
`Launchpad.Verify` proves what they compute whenever they succeed. -/

/-- The fee on `solLeg` at `feeBps`, of which `creatorBps` to the creator, and the rest split 50/50
between buyback and treasury, any odd lamport to the treasury: `(fee, creator, buyback, treasury)`.
The fee is rounded up, each share down. -/
def feeSplit (solLeg feeBps creatorBps : UInt64) : SolanaM (UInt64 × UInt64 × UInt64 × UInt64) := do
  SolanaM.require (feeBps <= 10000 && creatorBps <= feeBps) Err.invalidArgument
  let fee ← mulDiv64Ceil solLeg feeBps 10000
  let c0 ← mulDiv64 solLeg creatorBps 10000
  let creator := if c0 <= fee then c0 else fee
  let protocol := fee - creator
  let buyback := protocol / 2
  return (fee, creator, buyback, protocol - buyback)

/-- The anti-snipe surcharge `elapsed` slots after a launch: `start` at the launch slot, falling in a
straight line to 0 at `slots`. -/
@[inline] def surcharge (start slots elapsed : UInt64) : UInt64 :=
  if elapsed >= slots then 0 else start * (slots - elapsed) / slots

/-- A buy on a curve with effective reserves `x` (SOL) and `y` (tokens), `real` tokens left for sale,
paying at most `gross`: `(tokens out, SOL into the reserve, the SOL the fee is charged on)`.
Normally the fee is charged on `gross` and `gross − fee` goes in. The final buy, the one that would take
every token left, gets exactly `real` and pays only what that costs, `⌈x·real / (y − real)⌉`, plus the
fee on it. Refused for less than `minOut`, or nothing. -/
def curveBuyStep (x y real gross feeBps creatorBps minOut : UInt64) : SolanaM (UInt64 × UInt64 × UInt64) := do
  SolanaM.require (real > 0 && y > real) (Err.custom 4)
  let (fee, _, _, _) ← feeSplit gross feeBps creatorBps
  SolanaM.require (fee < gross) Err.insufficientFunds
  let net := gross - fee
  let total ← checkedAdd64 x net
  let out ← mulDiv64 y net total
  if out >= real then
    let need ← mulDiv64Ceil x real (y - real)
    let (fee2, _, _, _) ← feeSplit need feeBps creatorBps
    let paid ← checkedAdd64 need fee2
    SolanaM.require (need > 0 && paid <= gross && real >= minOut) (Err.custom 5)
    return (real, need, need)
  else
    SolanaM.require (out > 0 && out >= minOut) (Err.custom 5)
    return (out, net, gross)

/-- A sale of `tokens` on a curve with effective reserves `x` and `y` holding `realSol`: the SOL it
takes from the reserve, `⌊x·tokens / (y + tokens)⌋`, which it must hold. -/
def curveSellStep (x y realSol tokens : UInt64) : SolanaM UInt64 := do
  SolanaM.require (tokens > 0) Err.invalidArgument
  let total ← checkedAdd64 y tokens
  let gross ← mulDiv64 x tokens total
  SolanaM.require (gross > 0 && gross <= realSol) Err.insufficientFunds
  return gross

/-- Newton's method for `⌊√(a·b)⌋` from `y`: `⌊(y + ⌊a·b/y⌋)/2⌋` (a sum that cannot wrap), until it stops
falling. -/
def sqrtLoop (a b y : UInt64) (fuel : UInt64) : SolanaM UInt64 := do
  if h : fuel = 0 then
    return y
  else
    let q ← mulDiv64 a b y
    let next := y / 2 + q / 2 + (y % 2 + q % 2) / 2
    if next >= y then
      return y
    else
      sqrtLoop a b next (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- A pool's first shares: `⌊√(a·b)⌋` exactly, though `a·b` need not fit in 64 bits. Newton's method from
`(⌊√a⌋+1)(⌊√b⌋+1)`, above the root; then checked, `y² ≤ a·b < (y+1)²` (as `⌊a·b/y⌋ ≥ y` and
`⌊a·b/(y+1)⌋ < y+1`), so the result does not rest on how fast the method converges. -/
@[noinline] def sqrtProduct (a b : UInt64) : SolanaM UInt64 := do
  if a == 0 || b == 0 then return 0
  let ga := isqrt64 a + 1
  let gb := isqrt64 b + 1
  let g := if ga >= 0x100000000 && gb >= 0x100000000 then 0xFFFFFFFFFFFFFFFF else ga * gb
  let y ← sqrtLoop a b g 80
  SolanaM.require (y > 0) Err.arithmeticOverflow
  SolanaM.require ((← mulDiv64 a b y) >= y) Err.arithmeticOverflow
  if y < 0xFFFFFFFFFFFFFFFF then
    SolanaM.require ((← mulDiv64 a b (y + 1)) < y + 1) Err.arithmeticOverflow
  return y

/-! ## Checks -/

@[noinline] def checkConfig (cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == configSize) (Err.custom 1)
  SolanaM.require ((← loadU64 (AccountView.dataPtr cfg) cMagic) == configMagic) (Err.custom 1)

/-- A pool of this program's, read only. -/
@[noinline] def checkPoolRead (pool : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pool) == poolSize) Err.invalidAccountData
  SolanaM.require ((← loadU64 (AccountView.dataPtr pool) offMagic) == poolMagic) Err.uninitializedAccount

@[noinline] def checkPool (pool : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pool) == poolSize) Err.invalidAccountData
  SolanaM.require ((← loadU64 (AccountView.dataPtr pool) offMagic) == poolMagic) Err.uninitializedAccount

/-- That `acc` is the account Config recorded at `off`. -/
@[noinline] def requireInConfig (cfg acc : AccountView) (off : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.dataPtr cfg + off) (AccountView.keyPtr acc)) (Err.custom 16)

/-- An initialized wSOL token account (of the SPL Token program). -/
@[noinline] def checkWsolAccount (acc : AccountView) : SolanaM Unit := do
  SolanaM.require (← keyIs (AccountView.ownerPtr acc) TOKEN_PROG_W0 TOKEN_PROG_W1 TOKEN_PROG_W2 TOKEN_PROG_W3) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen acc) >= 165) Err.invalidAccountData
  SolanaM.require (← isWsol (AccountView.dataPtr acc)) (Err.custom 10)
  SolanaM.require ((← loadU8 (AccountView.dataPtr acc) 108) == 1) Err.uninitializedAccount

/-- The token amount of a token account (either program). -/
@[inline] def tokenAmount (acc : AccountView) : SolanaM UInt64 :=
  loadU64 (AccountView.dataPtr acc) 64

@[inline] def addAt (d off v : UInt64) : SolanaM Unit := do
  storeU64 d off (← checkedAdd64 (← loadU64 d off) v)

/-- A statistic: `v` added to the word at `d + off`, stopping at `2^64 - 1` rather than failing, so that
no count can ever block a trade. -/
@[inline] def addStat (d off v : UInt64) : SolanaM Unit := do
  let w ← loadU64 d off
  let t := w + v
  storeU64 d off (if t < w then 0xFFFFFFFFFFFFFFFF else t)

/-- That `cfg` is the Config the pool recorded at its launch or opening. -/
@[noinline] def requireConfigOf (pool cfg : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool + offConfig) (AccountView.keyPtr cfg)) (Err.custom 18)

/-- A fee's three shares into the pool's ledgers (they stay in its SOL vault until swept or claimed). -/
@[noinline] def addLedgers (d fee creator buyback treasury : UInt64) : SolanaM Unit := do
  addAt d offCreatorOwed creator
  addAt d offBuybackOwed buyback
  addAt d offTreasuryOwed treasury
  addStat d offFees fee

/-! ## Calls to other programs

lean-svm's CPI module has token transfers, mint-to, burn and the System program's allocate and assign;
these are the others the launchpad makes, written the same way: every buffer on the stack. -/

/-- `["auth", key, bump]` as one `SolSignerSeedsC`, in a 72-byte buffer. -/
@[inline] def authSigner (sbuf key : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 tagAuth
  storeU8 sbuf 4 bump
  storeU64 seedsArr 0 sbuf
  storeU64 seedsArr 8 4
  storeU64 seedsArr 16 key
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4)
  storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

/-- `["config", bump]` as one `SolSignerSeedsC`, in a 56-byte buffer. -/
@[inline] def configSigner (sbuf : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr := sbuf + 8
  let signersArr := sbuf + 40
  storeU64 sbuf 0 0x6769666e6f63
  storeU8 sbuf 6 bump
  storeU64 seedsArr 0 sbuf
  storeU64 seedsArr 8 6
  storeU64 seedsArr 16 (sbuf + 6)
  storeU64 seedsArr 24 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 2
  return signersArr

@[inline] def cpiEntry (accs metas infos i : UInt64) : SolanaM Unit := do
  let a ← loadU64 accs (16 * i)
  let w ← loadU8 accs (16 * i + 8)
  let s ← loadU8 accs (16 * i + 9)
  writeMeta (metas + 16 * i) a w s
  writeAccountInfo (infos + 56 * i) a

/-- One call to `prog` with up to four accounts: `accs` holds `n` 16-byte entries
`[account, writable u8 at 8, signer u8 at 9]`; `signers` is 0, or one `SolSignerSeedsC`. -/
@[noinline] def cpiExec (prog : AccountView) (accs n data dataLen signers : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 328
  let metas := buf + 40
  let infos := buf + 104
  cpiEntry accs metas infos 0
  if n > 1 then cpiEntry accs metas infos 1
  if n > 2 then cpiEntry accs metas infos 2
  if n > 3 then cpiEntry accs metas infos 3
  writeInstruction buf (AccountView.keyPtr prog) metas n data dataLen
  let nSigners : UInt64 := if signers == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos n signers nSigners
  SolanaM.require (rc == 0) rc

@[inline] def setAcc (accs i : UInt64) (a : AccountView) (w s : UInt8) : SolanaM Unit := do
  storeU64 accs (16 * i) a
  storeU8 accs (16 * i + 8) w
  storeU8 accs (16 * i + 9) s

/-- Token `SetAuthority(MintTokens → none)`, signed by the pool's authority: no more can be minted. -/
@[noinline] def revokeMint (tokProg mint auth : AccountView) (poolKey : Ptr) (bump : UInt8) : SolanaM Unit := do
  let b ← stackAlloc 120
  setAcc b 0 mint 1 0
  setAcc b 1 auth 0 1
  let data := b + 32
  storeU8 data 0 6
  storeU8 data 1 0
  storeU8 data 2 0
  let signers ← authSigner (b + 40) poolKey bump
  cpiExec tokProg b 2 data 3 signers

/-- Token-2022's token-metadata `Initialize(name, symbol, uri)`, the strings copied from the
instruction data, signed by the mint authority (the pool's authority), which also becomes the update
authority for the moment. -/
@[noinline] def metadataInit (tok22 mint auth : AccountView) (poolKey : Ptr) (bump : UInt8)
    (name nameLen symbol symbolLen uri uriLen : UInt64) : SolanaM Unit := do
  let b ← stackAlloc 440
  setAcc b 0 mint 1 0
  setAcc b 1 auth 0 0
  setAcc b 2 mint 0 0
  setAcc b 3 auth 0 1
  let signers ← authSigner (b + 64) poolKey bump
  let data := b + 136
  storeU64 data 0 0x8d4db858a21ee1d2
  storeU32 data 8 nameLen.toUInt32
  memcpy (data + 12) name nameLen
  let o1 := 12 + nameLen
  storeU32 data o1 symbolLen.toUInt32
  memcpy (data + o1 + 4) symbol symbolLen
  let o2 := o1 + 4 + symbolLen
  storeU32 data o2 uriLen.toUInt32
  memcpy (data + o2 + 4) uri uriLen
  cpiExec tok22 b 4 data (o2 + 4 + uriLen) signers

/-- Token-2022's token-metadata `UpdateAuthority(none)`: the metadata can never change again. -/
@[noinline] def metadataFreeze (tok22 mint auth : AccountView) (poolKey : Ptr) (bump : UInt8) : SolanaM Unit := do
  let b ← stackAlloc 160
  setAcc b 0 mint 1 0
  setAcc b 1 auth 0 1
  let signers ← authSigner (b + 32) poolKey bump
  let data := b + 104
  storeU64 data 0 0x7b566454e4a6e4d7
  storeU64 data 8 0
  storeU64 data 16 0
  storeU64 data 24 0
  storeU64 data 32 0
  cpiExec tok22 b 2 data 40 signers

/-- `BurnChecked(amount)` from `account`, signed by the global authority `["auth", config, bump]`. -/
@[noinline] def burnSigned (tokProg account mint auth : AccountView) (amount : UInt64) (decimals : UInt8)
    (cfgKey : Ptr) (bump : UInt8) : SolanaM Unit := do
  let b ← stackAlloc 136
  setAcc b 0 account 1 0
  setAcc b 1 mint 1 0
  setAcc b 2 auth 0 1
  let signers ← authSigner (b + 48) cfgKey bump
  let data := b + 120
  storeU8 data 0 15
  storeU64 data 1 amount
  storeU8 data 9 decimals
  cpiExec tokProg b 3 data 10 signers

/-- The System program's `Allocate(space)` then `Assign(program)` for Config, signed `["config", bump]`
(its rent sent to it beforehand). `Allocate` fails on an account that already has data: Config is made
only once. -/
@[noinline] def createConfig (sysProg cfg : AccountView) (progId : Ptr) (bump : UInt8) : SolanaM Unit := do
  let b ← stackAlloc 120
  setAcc b 0 cfg 1 1
  let signers ← configSigner (b + 16) bump
  let data := b + 72
  storeU32 data 0 8
  storeU64 data 4 configSize
  cpiExec sysProg b 1 data 12 signers
  storeU32 data 0 1
  pubkeyCopy (data + 4) progId
  cpiExec sysProg b 1 data 36 signers

/-- The current slot. -/
@[noinline] def currentSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) rc
  loadU64 buf 0

/-- The current Unix time. -/
@[noinline] def currentTime : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) rc
  loadU64 buf 32

/-! ## Config -/

/-- Writes the default parameters (spec §5, §6, §7). -/
@[noinline] def writeDefaults (c : Ptr) : SolanaM Unit := do
  storeU16 c cCurveFee 100
  storeU16 c cCurveCreator 5
  storeU16 c cSnipeStart 400
  storeU16 c cSnipeSlots 25
  storeU16 c cDevBuyCap 500
  storeU16 c cAmmLp 25
  storeU16 c cAmmProtocol 5
  storeU16 c cAmmCreator 5
  storeU64 c cGraduation 50000000000
  storeU64 c cMaxBuyback 250000000
  storeU64 c cBuybackInterval 3600

@[noinline] def initConfig (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 3) Err.invalidInstructionData
  let authority := a0
  AccountView.requireNonDup authority
  let cfg ← nextDistinct authority
  let program ← nextDistinct cfg
  let programData ← nextDistinct program
  let gauth ← nextDistinct programData
  let wsolMint ← nextDistinct gauth
  let buybackVault ← nextDistinct wsolMint
  let leanMint ← nextDistinct buybackVault
  let burn ← nextDistinct leanMint
  let treasury ← nextDistinct burn
  let keeper ← nextDistinct treasury
  let sysProg ← nextDistinct keeper
  let tokenProg ← nextDistinct sysProg
  let tok22 ← nextDistinct tokenProg
  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  checkSystemProg sysProg
  checkTokenProg tokenProg
  checkToken2022 tok22
  checkWsolMint wsolMint
  -- only the program's upgrade authority, as its ProgramData account records it
  SolanaM.require (← pubkeyEq (AccountView.keyPtr program) progId) (Err.custom 8)
  SolanaM.require (← isLoader3 (AccountView.ownerPtr program)) (Err.custom 8)
  SolanaM.require ((← AccountView.dataLen program) >= 36) (Err.custom 8)
  let pd := AccountView.dataPtr program
  SolanaM.require ((← loadU32 pd 0) == 2) (Err.custom 8)
  SolanaM.require (← pubkeyEq (pd + 4) (AccountView.keyPtr programData)) (Err.custom 8)
  SolanaM.require (← isLoader3 (AccountView.ownerPtr programData)) (Err.custom 8)
  SolanaM.require ((← AccountView.dataLen programData) >= 45) (Err.custom 8)
  let dd := AccountView.dataPtr programData
  SolanaM.require ((← loadU32 dd 0) == 3) (Err.custom 8)
  SolanaM.require ((← loadU8 dd 12) == 1) (Err.custom 8)
  SolanaM.require (← pubkeyEq (dd + 13) (AccountView.keyPtr authority)) (Err.custom 8)
  -- Config at ["config", bump]: not a signer, so only the seeds can sign for it; the allocation succeeds only once
  SolanaM.require (!(← AccountView.isSigner cfg)) Err.invalidArgument
  let bump ← loadU8 ixPtr 1
  let authBump ← loadU8 ixPtr 2
  createConfig sysProg cfg progId bump
  -- the global authority is ["auth", config, authBump]: this program can sign for it
  SolanaM.require (!(← AccountView.isSigner gauth)) Err.invalidArgument
  systemAllocateSigned sysProg gauth 0 tagAuth (AccountView.keyPtr cfg) authBump
  let leanDec ← checkMint leanMint tok22
  -- no freeze authority: OpenPool refuses one, and its holder could freeze the LEAN pool's vault
  SolanaM.require ((← AccountView.readDataU32 leanMint 46) == 0) (Err.custom 11)
  checkVault buybackVault wsolMint tokenProg gauth
  checkVault burn leanMint tok22 gauth
  checkWsolAccount treasury
  let _ := leanDec
  let c := AccountView.dataPtr cfg
  storeU64 c cMagic configMagic
  storeU8 c cVersion layoutVersion
  storeU8 c cBump bump
  storeU8 c cAuthBump authBump
  pubkeyCopy (c + cAdmin) (AccountView.keyPtr authority)
  pubkeyCopy (c + cKeeper) (AccountView.keyPtr keeper)
  pubkeyCopy (c + cTreasury) (AccountView.keyPtr treasury)
  pubkeyCopy (c + cLeanMint) (AccountView.keyPtr leanMint)
  pubkeyCopy (c + cBuybackVault) (AccountView.keyPtr buybackVault)
  pubkeyCopy (c + cBurn) (AccountView.keyPtr burn)
  pubkeyCopy (c + cAuth) (AccountView.keyPtr gauth)
  writeDefaults c

/-- The admin and Config, checked. -/
@[noinline] def adminAccounts (a0 : AccountView) (progId : Ptr) : SolanaM AccountView := do
  let admin := a0
  AccountView.requireNonDup admin
  let cfg ← nextDistinct admin
  SolanaM.require (← AccountView.isSigner admin) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkConfig cfg progId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr cfg + cAdmin) (AccountView.keyPtr admin)) (Err.custom 2)
  return cfg

@[inline] def cappedU16 (ixPtr : Ptr) (at_ : UInt64) (cap : UInt16) : SolanaM UInt16 := do
  let v ← loadU16 ixPtr at_
  SolanaM.require (v <= cap) (Err.custom 3)
  return v

/-- New parameters, each within its cap; they apply to pools launched or opened from now on (a pool
keeps the fees it was created with), and to the buyback limit at once. -/
@[noinline] def updateParams (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 41) Err.invalidInstructionData
  let cfg ← adminAccounts a0 progId
  let curveFee ← cappedU16 ixPtr 1 capCurveFee
  let curveCreator ← cappedU16 ixPtr 3 capCurveCreator
  let snipeStart ← cappedU16 ixPtr 5 capSnipeStart
  let snipeSlots ← cappedU16 ixPtr 7 capSnipeSlots
  let devBuyCap ← cappedU16 ixPtr 9 capDevBuy
  let ammLp ← cappedU16 ixPtr 11 capAmmLp
  let ammProtocol ← cappedU16 ixPtr 13 capAmmProtocol
  let ammCreator ← cappedU16 ixPtr 15 capAmmCreator
  let graduation ← loadU64 ixPtr 17
  let maxBuyback ← loadU64 ixPtr 25
  let interval ← loadU64 ixPtr 33
  SolanaM.require (curveCreator <= curveFee) (Err.custom 3)
  SolanaM.require (graduation >= minGraduation && graduation <= capGraduation) (Err.custom 3)
  SolanaM.require (maxBuyback > 0 && maxBuyback <= capBuyback) (Err.custom 3)
  SolanaM.require (interval <= capBuybackInterval) (Err.custom 3)
  let c := AccountView.dataPtr cfg
  storeU16 c cCurveFee curveFee
  storeU16 c cCurveCreator curveCreator
  storeU16 c cSnipeStart snipeStart
  storeU16 c cSnipeSlots snipeSlots
  storeU16 c cDevBuyCap devBuyCap
  storeU16 c cAmmLp ammLp
  storeU16 c cAmmProtocol ammProtocol
  storeU16 c cAmmCreator ammCreator
  storeU64 c cGraduation graduation
  storeU64 c cMaxBuyback maxBuyback
  storeU64 c cBuybackInterval interval

/-- A new keeper (0), admin (1) or treasury (2, a wSOL token account). -/
@[noinline] def setRole (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 2) Err.invalidInstructionData
  let cfg ← adminAccounts a0 progId
  let target ← nextDistinct cfg
  let what ← loadU8 ixPtr 1
  let c := AccountView.dataPtr cfg
  if what == 0 then
    -- not the LEAN pool: BuybackAndBurn takes both, as distinct accounts
    SolanaM.require (!(← pubkeyEq (c + cLeanPool) (AccountView.keyPtr target))) Err.invalidArgument
    pubkeyCopy (c + cKeeper) (AccountView.keyPtr target)
  else if what == 1 then
    -- the new admin signs: a key that cannot sign would lock the admin's instructions for good
    SolanaM.require (← AccountView.isSigner target) Err.missingRequiredSignature
    pubkeyCopy (c + cAdmin) (AccountView.keyPtr target)
  else if what == 2 then
    checkWsolAccount target
    -- not the buyback vault: Sweep pays both, as distinct accounts
    SolanaM.require (!(← pubkeyEq (c + cBuybackVault) (AccountView.keyPtr target))) Err.invalidArgument
    pubkeyCopy (c + cTreasury) (AccountView.keyPtr target)
  else
    SolanaM.fail Err.invalidArgument

/-- The LEAN/SOL pool buybacks swap in: an AMM pool of this program's, of LEAN against wSOL. The admin may
replace it (if the pool's liquidity leaves, or LEAN's market moves). -/
@[noinline] def setLeanPool (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let cfg ← adminAccounts a0 progId
  let pool ← nextDistinct cfg
  checkPoolRead pool progId
  let c := AccountView.dataPtr cfg
  let d := AccountView.dataPtr pool
  SolanaM.require (← pubkeyEq (d + offMintA) (c + cLeanMint)) (Err.custom 9)
  SolanaM.require (← isWsol (d + offMintB)) (Err.custom 10)
  SolanaM.require ((← loadU8 d offPhase) == phaseAmm) (Err.custom 4)
  -- a key that fills the slot (all zeros would leave it empty), and not the keeper's (as SetRole)
  SolanaM.require (!(← keyIs (AccountView.keyPtr pool) 0 0 0 0)) Err.invalidArgument
  SolanaM.require (!(← pubkeyEq (c + cKeeper) (AccountView.keyPtr pool))) Err.invalidArgument
  pubkeyCopy (c + cLeanPool) (AccountView.keyPtr pool)

/-! ## Launch -/

/-- A mint fit for a launch, as the client made it before this instruction: Token-2022, 6 decimals,
nothing minted, minted by the pool's authority alone, no freeze authority, and one extension: a
metadata pointer to the mint itself, with no authority. -/
@[noinline] def checkLaunchMint (mint auth : AccountView) : SolanaM Unit := do
  SolanaM.require (← keyIs (AccountView.ownerPtr mint) TOKEN_2022_W0 TOKEN_2022_W1 TOKEN_2022_W2 TOKEN_2022_W3) (Err.custom 9)
  SolanaM.require ((← AccountView.dataLen mint) == 234) (Err.custom 9)
  let m := AccountView.dataPtr mint
  SolanaM.require ((← loadU32 m 0) == 1) (Err.custom 9)
  SolanaM.require (← pubkeyEq (m + 4) (AccountView.keyPtr auth)) (Err.custom 9)
  SolanaM.require ((← loadU64 m 36) == 0) (Err.custom 9)
  SolanaM.require ((← loadU8 m 44) == launchDecimals) (Err.custom 9)
  SolanaM.require ((← loadU8 m 45) == 1) (Err.custom 9)
  SolanaM.require ((← loadU32 m 46) == 0) (Err.custom 11)
  SolanaM.require ((← loadU8 m 165) == 1) (Err.custom 9)
  SolanaM.require ((← loadU16 m 166) == 18 && (← loadU16 m 168) == 64) (Err.custom 9)
  SolanaM.require ((← loadU64 m 170) == 0 && (← loadU64 m 178) == 0 && (← loadU64 m 186) == 0 &&
    (← loadU64 m 194) == 0) (Err.custom 9)
  SolanaM.require (← pubkeyEq (m + 202) (AccountView.keyPtr mint)) (Err.custom 9)

/-- The pool's record, from Config's current parameters. -/
@[noinline] def writeLaunchPool (d c : Ptr) (bump : UInt8) (mint wsolMint vaultA vaultB lpMint auth creator cfg : AccountView)
    (slot : UInt64) : SolanaM Unit := do
  memset d 0 poolSize
  storeU64 d offMagic poolMagic
  storeU8 d offBump bump
  storeU8 d offDecA launchDecimals
  storeU8 d offDecB wsolDecimals
  storeU16 d offFee 0
  pubkeyCopy (d + offMintA) (AccountView.keyPtr mint)
  pubkeyCopy (d + offMintB) (AccountView.keyPtr wsolMint)
  pubkeyCopy (d + offVaultA) (AccountView.keyPtr vaultA)
  pubkeyCopy (d + offVaultB) (AccountView.keyPtr vaultB)
  pubkeyCopy (d + offLpMint) (AccountView.keyPtr lpMint)
  pubkeyCopy (d + offAuth) (AccountView.keyPtr auth)
  let g ← loadU64 c cGraduation
  storeU64 d offResA curveTokens
  storeU64 d offResB 0
  storeU64 d offVirtA virtTokens
  storeU64 d offVirtB (g / 3)
  storeU8 d offVersion layoutVersion
  storeU8 d offPhase phaseCurve
  storeU8 d offKind kindLaunch
  storeU16 d offCurveFee (← loadU16 c cCurveFee)
  storeU16 d offCurveCreator (← loadU16 c cCurveCreator)
  storeU16 d offSnipeStart (← loadU16 c cSnipeStart)
  storeU16 d offSnipeSlots (← loadU16 c cSnipeSlots)
  storeU16 d offAmmLp (← loadU16 c cAmmLp)
  storeU16 d offAmmProtocol (← loadU16 c cAmmProtocol)
  storeU16 d offAmmCreator (← loadU16 c cAmmCreator)
  pubkeyCopy (d + offCreator) (AccountView.keyPtr creator)
  storeU64 d offLaunchSlot slot
  storeU64 d offGraduation g
  pubkeyCopy (d + offConfig) (AccountView.keyPtr cfg)

/-- The accounts of a curve trade (and a launch's creator buy). -/
structure Trade where
  user : AccountView
  pool : AccountView
  auth : AccountView
  mint : AccountView
  wsolMint : AccountView
  vaultA : AccountView
  vaultB : AccountView
  userA : AccountView
  userB : AccountView
  tok22 : AccountView
  tokenProg : AccountView

/-- A buy on the curve of `t.pool`, `gross` SOL at most, at the curve fee plus `extraBps` (the
surcharge, all of it protocol). Returns the tokens bought. -/
@[inline] def curveBuy (t : Trade) (gross minOut extraBps : UInt64) : SolanaM UInt64 := do
  let d := AccountView.dataPtr t.pool
  SolanaM.require ((← loadU8 d offPhase) == phaseCurve) (Err.custom 4)
  let resA ← loadU64 d offResA
  let resB ← loadU64 d offResB
  let x ← checkedAdd64 resB (← loadU64 d offVirtB)
  let y ← checkedAdd64 resA (← loadU64 d offVirtA)
  let feeBps := (← loadU16 d offCurveFee).toUInt64 + extraBps
  let creatorBps := (← loadU16 d offCurveCreator).toUInt64
  let (out, net, solLeg) ← curveBuyStep x y resA gross feeBps creatorBps minOut
  let (fee, creator, buyback, treasury) ← feeSplit solLeg feeBps creatorBps
  let paid ← checkedAdd64 net fee
  let bump ← loadU8 d offBump
  tokenTransferChecked t.tokenProg t.userB t.wsolMint t.vaultB t.user paid wsolDecimals
  tokenTransferCheckedSigned t.tok22 t.vaultA t.mint t.userA t.auth out launchDecimals tagAuth (AccountView.keyPtr t.pool) bump
  storeU64 d offResA (resA - out)
  storeU64 d offResB (← checkedAdd64 resB net)
  addLedgers d fee creator buyback treasury
  addStat d offVolume paid
  if out == resA then
    storeU8 d offPhase phaseComplete
  log64 2 1 paid out fee
  return out

@[noinline] def tradeAccounts (a0 : AccountView) (progId : Ptr) : SolanaM Trade := do
  let user := a0
  AccountView.requireNonDup user
  let pool ← nextDistinct user
  let auth ← nextDistinct pool
  let mint ← nextDistinct auth
  let wsolMint ← nextDistinct mint
  let vaultA ← nextDistinct wsolMint
  let vaultB ← nextDistinct vaultA
  let userA ← nextDistinct vaultB
  let userB ← nextDistinct userA
  let tok22 ← nextDistinct userB
  let tokenProg ← nextDistinct tok22
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkPool pool progId
  checkToken2022 tok22
  checkTokenProg tokenProg
  requireRecorded pool auth offAuth
  requireRecorded pool mint offMintA
  requireRecorded pool wsolMint offMintB
  requireRecorded pool vaultA offVaultA
  requireRecorded pool vaultB offVaultB
  return ⟨user, pool, auth, mint, wsolMint, vaultA, vaultB, userA, userB, tok22, tokenProg⟩

@[noinline] def launch (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 21) Err.invalidInstructionData
  let creator := a0
  AccountView.requireNonDup creator
  let mint ← nextDistinct creator
  let pool ← nextDistinct mint
  let auth ← nextDistinct pool
  let vaultA ← nextDistinct auth
  let vaultB ← nextDistinct vaultA
  let lpMint ← nextDistinct vaultB
  let cfg ← nextDistinct lpMint
  let wsolMint ← nextDistinct cfg
  let sysProg ← nextDistinct wsolMint
  let tokenProg ← nextDistinct sysProg
  let tok22 ← nextDistinct tokenProg
  let creatorA ← nextDistinct tok22
  let creatorB ← nextDistinct creatorA
  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isSigner pool) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pool) == poolSize) Err.invalidAccountData
  SolanaM.require ((← loadU64 (AccountView.dataPtr pool) offMagic) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkConfig cfg progId
  checkSystemProg sysProg
  checkTokenProg tokenProg
  checkToken2022 tok22
  checkWsolMint wsolMint
  -- the strings
  let nameLen := (← loadU8 ixPtr 18).toUInt64
  let symbolLen := (← loadU8 ixPtr 19).toUInt64
  let uriLen := (← loadU8 ixPtr 20).toUInt64
  SolanaM.require (nameLen > 0 && nameLen <= 32 && symbolLen > 0 && symbolLen <= 10 && uriLen <= 200) (Err.custom 15)
  SolanaM.require (ixLen >= 21 + nameLen + symbolLen + uriLen) Err.invalidInstructionData
  -- the authority is the pool's (as in lean-amm's OpenPool)
  let bump ← loadU8 ixPtr 1
  SolanaM.require (!(← AccountView.isSigner auth)) Err.invalidArgument
  systemAllocateSigned sysProg auth 0 tagAuth (AccountView.keyPtr pool) bump
  checkLaunchMint mint auth
  checkVault vaultA mint tok22 auth
  checkVault vaultB wsolMint tokenProg auth
  checkLpMint lpMint tokenProg auth
  -- the metadata, then no one may change it; the supply, then no one may add to it
  let poolKey := AccountView.keyPtr pool
  metadataInit tok22 mint auth poolKey bump (ixPtr + 21) nameLen (ixPtr + 21 + nameLen) symbolLen
    (ixPtr + 21 + nameLen + symbolLen) uriLen
  metadataFreeze tok22 mint auth poolKey bump
  tokenMintToSigned tok22 mint vaultA auth supply tagAuth poolKey bump
  revokeMint tok22 mint auth poolKey bump
  let slot ← currentSlot
  let c := AccountView.dataPtr cfg
  let d := AccountView.dataPtr pool
  writeLaunchPool d c bump mint wsolMint vaultA vaultB lpMint auth creator cfg slot
  addStat c cLaunches 1
  -- the creator's buy: no surcharge, at most the cap
  let devBuy ← loadU64 ixPtr 2
  let devMin ← loadU64 ixPtr 10
  let cap := supply / 10000 * (← loadU16 c cDevBuyCap).toUInt64
  let bought ← if devBuy > 0 then do
      -- the tokens go to a token account of the creator's own
      SolanaM.require ((← AccountView.dataLen creatorA) >= 165) Err.invalidAccountData
      SolanaM.require (← pubkeyEq (AccountView.dataPtr creatorA + 32) (AccountView.keyPtr creator)) (Err.custom 7)
      curveBuy ⟨creator, pool, auth, mint, wsolMint, vaultA, vaultB, creatorA, creatorB, tok22, tokenProg⟩ devBuy devMin 0
    else pure 0
  SolanaM.require (bought <= cap) (Err.custom 12)
  log64 1 slot bought 0 0

/-! ## The curve -/

/-- The surcharge now, for a pool launched at its launch slot. -/
@[noinline] def surchargeNow (d : Ptr) : SolanaM UInt64 := do
  let slot ← currentSlot
  let launched ← loadU64 d offLaunchSlot
  let elapsed := if slot >= launched then slot - launched else 0
  return surcharge (← loadU16 d offSnipeStart).toUInt64 (← loadU16 d offSnipeSlots).toUInt64 elapsed

@[noinline] def buy (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 17) Err.invalidInstructionData
  let t ← tradeAccounts a0 progId
  let gross ← loadU64 ixPtr 1
  let minOut ← loadU64 ixPtr 9
  SolanaM.require (gross > 0) Err.invalidArgument
  let extra ← surchargeNow (AccountView.dataPtr t.pool)
  let _ ← curveBuy t gross minOut extra

@[noinline] def sell (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 17) Err.invalidInstructionData
  let t ← tradeAccounts a0 progId
  let tokens ← loadU64 ixPtr 1
  let minSol ← loadU64 ixPtr 9
  let d := AccountView.dataPtr t.pool
  SolanaM.require ((← loadU8 d offPhase) == phaseCurve) (Err.custom 4)
  let resA ← loadU64 d offResA
  let resB ← loadU64 d offResB
  let x ← checkedAdd64 resB (← loadU64 d offVirtB)
  let y ← checkedAdd64 resA (← loadU64 d offVirtA)
  let gross ← curveSellStep x y resB tokens
  let extra ← surchargeNow d
  let feeBps := (← loadU16 d offCurveFee).toUInt64 + extra
  let (fee, creator, buyback, treasury) ← feeSplit gross feeBps (← loadU16 d offCurveCreator).toUInt64
  SolanaM.require (fee < gross) (Err.custom 5)
  let got := gross - fee
  SolanaM.require (got >= minSol) (Err.custom 5)
  let bump ← loadU8 d offBump
  tokenTransferChecked t.tok22 t.userA t.mint t.vaultA t.user tokens launchDecimals
  tokenTransferCheckedSigned t.tokenProg t.vaultB t.wsolMint t.userB t.auth got wsolDecimals tagAuth (AccountView.keyPtr t.pool) bump
  storeU64 d offResA (← checkedAdd64 resA tokens)
  storeU64 d offResB (resB - gross)
  addLedgers d fee creator buyback treasury
  addStat d offVolume gross
  log64 2 0 gross tokens fee

/-- A completed curve becomes an AMM pool: no tokens or SOL move. Its reserves are the SOL the curve
took in and the 20% kept back; its first shares, `⌊√(A·B)⌋`, are locked for ever, minted to no one. -/
@[noinline] def graduate (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let pool := a0
  AccountView.requireNonDup pool
  let cfg ← nextDistinct pool
  checkPool pool progId
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkConfig cfg progId
  requireConfigOf pool cfg
  let d := AccountView.dataPtr pool
  SolanaM.require ((← loadU8 d offPhase) == phaseComplete) (Err.custom 4)
  let resB ← loadU64 d offResB
  SolanaM.require (resB > 0) (Err.custom 4)
  let shares ← sqrtProduct ammTokens resB
  SolanaM.require (shares > locked) (Err.custom 4)
  storeU64 d offResA ammTokens
  storeU64 d offVirtA 0
  storeU64 d offVirtB 0
  storeU16 d offFee (← loadU16 d offAmmLp)
  storeU64 d offShares shares
  storeU64 d offLocked shares
  storeU8 d offPhase phaseAmm
  addStat (AccountView.dataPtr cfg) cGraduations 1
  log64 3 ammTokens resB shares 0

/-! ## The AMM -/

/-- Opens an AMM pool of any token (with no freeze authority) against wSOL. No creator, no surcharge. -/
@[noinline] def openPool (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 2) Err.invalidInstructionData
  let pool := a0
  AccountView.requireNonDup pool
  let auth ← nextDistinct pool
  let mintA ← nextDistinct auth
  let mintB ← nextDistinct mintA
  let vaultA ← nextDistinct mintB
  let vaultB ← nextDistinct vaultA
  let lpMint ← nextDistinct vaultB
  let sysProg ← nextDistinct lpMint
  let tokenProg ← nextDistinct sysProg
  let progA0 ← AccountView.nextCursor tokenProg
  let progA ← tokenProgramAt progA0 8 tokenProg 8 tokenProg
  let cfg ← nextDistinct progA0
  SolanaM.require (← AccountView.isSigner pool) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pool) == poolSize) Err.invalidAccountData
  SolanaM.require ((← loadU64 (AccountView.dataPtr pool) offMagic) == 0) Err.accountAlreadyInitialized
  checkSystemProg sysProg
  checkTokenProg tokenProg
  checkConfig cfg progId
  checkWsolMint mintB
  SolanaM.require (!(← isWsol (AccountView.keyPtr mintA))) (Err.custom 10)
  let bump ← loadU8 ixPtr 1
  SolanaM.require (!(← AccountView.isSigner auth)) Err.invalidArgument
  systemAllocateSigned sysProg auth 0 tagAuth (AccountView.keyPtr pool) bump
  let decA ← checkMint mintA progA
  -- no freeze authority: its holder could freeze the pool's vault
  SolanaM.require ((← AccountView.readDataU32 mintA 46) == 0) (Err.custom 11)
  let decB ← checkMint mintB tokenProg
  checkVault vaultA mintA progA auth
  checkVault vaultB mintB tokenProg auth
  checkLpMint lpMint tokenProg auth
  let d := AccountView.dataPtr pool
  let c := AccountView.dataPtr cfg
  memset d 0 poolSize
  storeU64 d offMagic poolMagic
  storeU8 d offBump bump
  storeU8 d offDecA decA
  storeU8 d offDecB decB
  let lp ← loadU16 c cAmmLp
  storeU16 d offFee lp
  pubkeyCopy (d + offMintA) (AccountView.keyPtr mintA)
  pubkeyCopy (d + offMintB) (AccountView.keyPtr mintB)
  pubkeyCopy (d + offVaultA) (AccountView.keyPtr vaultA)
  pubkeyCopy (d + offVaultB) (AccountView.keyPtr vaultB)
  pubkeyCopy (d + offLpMint) (AccountView.keyPtr lpMint)
  pubkeyCopy (d + offAuth) (AccountView.keyPtr auth)
  storeU8 d offVersion layoutVersion
  storeU8 d offPhase phaseAmm
  storeU8 d offKind kindOpen
  storeU16 d offAmmLp lp
  storeU16 d offAmmProtocol (← loadU16 c cAmmProtocol)
  storeU16 d offAmmCreator 0
  storeU64 d offLocked locked
  pubkeyCopy (d + offConfig) (AccountView.keyPtr cfg)

@[noinline] def liquidityAccounts (a0 : AccountView) (progId : Ptr) : SolanaM LeanAmm.Liquidity := do
  let user := a0
  AccountView.requireNonDup user
  let pool ← nextDistinct user
  let auth ← nextDistinct pool
  let mintA ← nextDistinct auth
  let mintB ← nextDistinct mintA
  let vaultA ← nextDistinct mintB
  let vaultB ← nextDistinct vaultA
  let userA ← nextDistinct vaultB
  let userB ← nextDistinct userA
  let lpMint ← nextDistinct userB
  let userLp ← nextDistinct lpMint
  let tokenProg ← nextDistinct userLp
  let progA0 ← AccountView.nextCursor tokenProg
  let progA ← tokenProgramAt progA0 11 tokenProg 11 tokenProg
  let progB0 ← AccountView.nextCursor progA0
  let progB ← tokenProgramAt progB0 11 tokenProg 12 progA
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkPool pool progId
  checkTokenProg tokenProg
  requireRecorded pool auth offAuth
  requireRecorded pool mintA offMintA
  requireRecorded pool mintB offMintB
  requireRecorded pool vaultA offVaultA
  requireRecorded pool vaultB offVaultB
  requireRecorded pool lpMint offLpMint
  SolanaM.require ((← loadU8 (AccountView.dataPtr pool) offPhase) == phaseAmm) (Err.custom 4)
  return ⟨user, pool, auth, mintA, mintB, vaultA, vaultB, userA, userB, lpMint, userLp, tokenProg, progA, progB⟩

/-- lean-amm's Deposit, on the launchpad's pools. -/
@[noinline] def deposit (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 25) Err.invalidInstructionData
  let l ← liquidityAccounts a0 progId
  let maxA ← loadU64 ixPtr 1
  let maxB ← loadU64 ixPtr 9
  let minShares ← loadU64 ixPtr 17
  SolanaM.require (maxA > 0 && maxB > 0) Err.invalidArgument
  let d := AccountView.dataPtr l.pool
  let resA ← loadU64 d offResA
  let resB ← loadU64 d offResB
  let shares0 ← loadU64 d offShares
  let bump ← loadU8 d offBump
  let decA ← loadU8 d offDecA
  let decB ← loadU8 d offDecB
  if shares0 == 0 then
    SolanaM.require ((← checkMint l.mintA l.progA) == decA && (← checkMint l.mintB l.progB) == decB) Err.invalidAccountData
    SolanaM.require ((← AccountView.readDataU32 l.mintA 46) == 0) (Err.custom 11)
    let shares ← sqrtProduct maxA maxB
    SolanaM.require (shares > locked) Err.invalidArgument
    SolanaM.require (shares - locked >= minShares) Err.invalidArgument
    tokenTransferChecked l.progA l.userA l.mintA l.vaultA l.user maxA decA
    tokenTransferChecked l.progB l.userB l.mintB l.vaultB l.user maxB decB
    tokenMintToSigned l.tokenProg l.lpMint l.userLp l.auth (shares - locked) tagAuth (AccountView.keyPtr l.pool) bump
    storeU64 d offResA maxA
    storeU64 d offResB maxB
    storeU64 d offShares shares
  else
    let (shares, payA, payB, newA, newB, newSupply) ← depositStep maxA maxB resA resB shares0 minShares
    tokenTransferChecked l.progA l.userA l.mintA l.vaultA l.user payA decA
    tokenTransferChecked l.progB l.userB l.mintB l.vaultB l.user payB decB
    tokenMintToSigned l.tokenProg l.lpMint l.userLp l.auth shares tagAuth (AccountView.keyPtr l.pool) bump
    storeU64 d offResA newA
    storeU64 d offResB newB
    storeU64 d offShares newSupply

/-- lean-amm's Withdraw; a graduated pool's locked shares (all its first liquidity) never come out. -/
@[noinline] def withdraw (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 25) Err.invalidInstructionData
  let l ← liquidityAccounts a0 progId
  -- the LP account is the signer's own: the token programs let anyone burn from an account the System
  -- program or the incinerator owns, so without this anyone could redeem shares sent there to be burnt
  SolanaM.require (← pubkeyEq (AccountView.dataPtr l.userLp + 32) (AccountView.keyPtr l.user)) Err.illegalOwner
  let shares ← loadU64 ixPtr 1
  let minA ← loadU64 ixPtr 9
  let minB ← loadU64 ixPtr 17
  let d := AccountView.dataPtr l.pool
  let resA ← loadU64 d offResA
  let resB ← loadU64 d offResB
  let supply ← loadU64 d offShares
  let lockedShares ← loadU64 d offLocked
  SolanaM.require (supply >= lockedShares && shares <= supply - lockedShares) Err.invalidArgument
  let (outA, outB, newA, newB, newSupply) ← withdrawStep shares resA resB supply minA minB
  let bump ← loadU8 d offBump
  let decA ← loadU8 d offDecA
  let decB ← loadU8 d offDecB
  tokenBurn l.tokenProg l.userLp l.lpMint l.user shares
  tokenTransferCheckedSigned l.progA l.vaultA l.mintA l.userA l.auth outA decA tagAuth (AccountView.keyPtr l.pool) bump
  tokenTransferCheckedSigned l.progB l.vaultB l.mintB l.userB l.auth outB decB tagAuth (AccountView.keyPtr l.pool) bump
  storeU64 d offResA newA
  storeU64 d offResB newB
  storeU64 d offShares newSupply

/-- A swap on an AMM pool. The LP fee stays in the reserves (lean-amm's `swapStep`); the protocol and
creator fees are taken from the SOL leg, before it goes in (a buy) or after it comes out (a sale). -/
@[noinline] def swap (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 18) Err.invalidInstructionData
  let user := a0
  AccountView.requireNonDup user
  let pool ← nextDistinct user
  let auth ← nextDistinct pool
  let mintA ← nextDistinct auth
  let mintB ← nextDistinct mintA
  let vaultA ← nextDistinct mintB
  let vaultB ← nextDistinct vaultA
  let userA ← nextDistinct vaultB
  let userB ← nextDistinct userA
  let progA ← nextDistinct userB
  let progB0 ← AccountView.nextCursor progA
  let progB ← tokenProgramAt progB0 9 progA 9 progA
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkTokenOr2022Prog progA
  checkTokenProg progB
  checkPool pool progId
  requireRecorded pool auth offAuth
  requireRecorded pool mintA offMintA
  requireRecorded pool mintB offMintB
  requireRecorded pool vaultA offVaultA
  requireRecorded pool vaultB offVaultB
  let d := AccountView.dataPtr pool
  SolanaM.require ((← loadU8 d offPhase) == phaseAmm) (Err.custom 4)
  let dir ← loadU8 ixPtr 1
  let amountIn ← loadU64 ixPtr 2
  let minOut ← loadU64 ixPtr 10
  SolanaM.require (amountIn > 0 && dir <= 1) Err.invalidArgument
  let resA ← loadU64 d offResA
  let resB ← loadU64 d offResB
  let decA ← loadU8 d offDecA
  let lp ← loadU16 d offFee
  let creatorBps := (← loadU16 d offAmmCreator).toUInt64
  let feeBps := (← loadU16 d offAmmProtocol).toUInt64 + creatorBps
  let bump ← loadU8 d offBump
  let poolKey := AccountView.keyPtr pool
  if dir == 1 then
    -- SOL in: the fee first, the rest swapped
    let (fee, creator, buyback, treasury) ← feeSplit amountIn feeBps creatorBps
    SolanaM.require (fee < amountIn) Err.invalidArgument
    let (out, newB, newA) ← swapStep resB resA (amountIn - fee) minOut lp
    tokenTransferChecked progB userB mintB vaultB user amountIn wsolDecimals
    tokenTransferCheckedSigned progA vaultA mintA userA auth out decA tagAuth poolKey bump
    storeU64 d offResA newA
    storeU64 d offResB newB
    addLedgers d fee creator buyback treasury
    addStat d offVolume amountIn
    log64 2 1 amountIn out fee
  else
    -- SOL out: swapped, then the fee from what comes out
    let (gross, newA, newB) ← swapStep resA resB amountIn 0 lp
    let (fee, creator, buyback, treasury) ← feeSplit gross feeBps creatorBps
    SolanaM.require (fee < gross) Err.invalidArgument
    let got := gross - fee
    SolanaM.require (got >= minOut) (Err.custom 5)
    tokenTransferChecked progA userA mintA vaultA user amountIn decA
    tokenTransferCheckedSigned progB vaultB mintB userB auth got wsolDecimals tagAuth poolKey bump
    storeU64 d offResA newA
    storeU64 d offResB newB
    addLedgers d fee creator buyback treasury
    addStat d offVolume gross
    log64 2 0 gross amountIn fee

/-! ## Where fees go -/

/-- A pool's buyback and treasury ledgers to the buyback vault and the treasury Config records. Anyone
may call it; it can send them nowhere else. -/
@[noinline] def sweep (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let pool := a0
  AccountView.requireNonDup pool
  let auth ← nextDistinct pool
  let wsolMint ← nextDistinct auth
  let vaultB ← nextDistinct wsolMint
  let cfg ← nextDistinct vaultB
  let buybackVault ← nextDistinct cfg
  let treasury ← nextDistinct buybackVault
  let tokenProg ← nextDistinct treasury
  checkPool pool progId
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkConfig cfg progId
  checkTokenProg tokenProg
  requireRecorded pool auth offAuth
  requireRecorded pool wsolMint offMintB
  requireRecorded pool vaultB offVaultB
  requireConfigOf pool cfg
  requireInConfig cfg buybackVault cBuybackVault
  requireInConfig cfg treasury cTreasury
  let d := AccountView.dataPtr pool
  let c := AccountView.dataPtr cfg
  let toBuyback ← loadU64 d offBuybackOwed
  let toTreasury ← loadU64 d offTreasuryOwed
  SolanaM.require (toBuyback > 0 || toTreasury > 0) (Err.custom 14)
  let bump ← loadU8 d offBump
  let poolKey := AccountView.keyPtr pool
  if toBuyback > 0 then
    tokenTransferCheckedSigned tokenProg vaultB wsolMint buybackVault auth toBuyback wsolDecimals tagAuth poolKey bump
  if toTreasury > 0 then
    tokenTransferCheckedSigned tokenProg vaultB wsolMint treasury auth toTreasury wsolDecimals tagAuth poolKey bump
  storeU64 d offBuybackOwed 0
  storeU64 d offTreasuryOwed 0
  addStat d offToBuyback toBuyback
  addStat d offToTreasury toTreasury
  addStat c cBuybackSwept toBuyback
  addStat c cTreasurySwept toTreasury
  log64 4 toBuyback toTreasury 0 0

/-- Everything a pool owes its creator, to a wSOL account of the creator's, signed by the creator. -/
@[noinline] def claim (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let creator := a0
  AccountView.requireNonDup creator
  let pool ← nextDistinct creator
  let auth ← nextDistinct pool
  let wsolMint ← nextDistinct auth
  let vaultB ← nextDistinct wsolMint
  let dest ← nextDistinct vaultB
  let tokenProg ← nextDistinct dest
  let cfg ← nextDistinct tokenProg
  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature
  checkPool pool progId
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkConfig cfg progId
  checkTokenProg tokenProg
  requireRecorded pool auth offAuth
  requireRecorded pool wsolMint offMintB
  requireRecorded pool vaultB offVaultB
  requireRecorded pool creator offCreator
  requireConfigOf pool cfg
  checkWsolAccount dest
  -- the destination is the creator's own
  SolanaM.require (← pubkeyEq (AccountView.dataPtr dest + 32) (AccountView.keyPtr creator)) (Err.custom 7)
  let d := AccountView.dataPtr pool
  let owed ← loadU64 d offCreatorOwed
  SolanaM.require (owed > 0) (Err.custom 14)
  tokenTransferCheckedSigned tokenProg vaultB wsolMint dest auth owed wsolDecimals tagAuth (AccountView.keyPtr pool) (← loadU8 d offBump)
  storeU64 d offCreatorOwed 0
  addStat d offCreatorPaid owed
  addStat (AccountView.dataPtr cfg) cCreatorPaid owed
  log64 5 owed 0 0 0

/-- Buys LEAN with the buyback vault's SOL in the LEAN pool (paying only its LP fee) and burns all of
it. Only the keeper may; it chooses when, how much (up to the cap) and the least LEAN it accepts. -/
@[noinline] def buybackAndBurn (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 17) Err.invalidInstructionData
  let keeper := a0
  AccountView.requireNonDup keeper
  let cfg ← nextDistinct keeper
  let gauth ← nextDistinct cfg
  let buybackVault ← nextDistinct gauth
  let pool ← nextDistinct buybackVault
  let pauth ← nextDistinct pool
  let leanVault ← nextDistinct pauth
  let solVault ← nextDistinct leanVault
  let leanMint ← nextDistinct solVault
  let wsolMint ← nextDistinct leanMint
  let burn ← nextDistinct wsolMint
  let tokenProg ← nextDistinct burn
  let tok22 ← nextDistinct tokenProg
  SolanaM.require (← AccountView.isSigner keeper) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkConfig cfg progId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr cfg + cKeeper) (AccountView.keyPtr keeper)) (Err.custom 6)
  checkTokenProg tokenProg
  checkToken2022 tok22
  requireInConfig cfg gauth cAuth
  requireInConfig cfg buybackVault cBuybackVault
  requireInConfig cfg pool cLeanPool
  requireInConfig cfg leanMint cLeanMint
  requireInConfig cfg burn cBurn
  checkPool pool progId
  requireRecorded pool pauth offAuth
  requireRecorded pool leanVault offVaultA
  requireRecorded pool solVault offVaultB
  requireRecorded pool leanMint offMintA
  requireRecorded pool wsolMint offMintB
  checkWsolMint wsolMint
  SolanaM.require ((← loadU8 (AccountView.dataPtr pool) offPhase) == phaseAmm) (Err.custom 4)
  let maxIn ← loadU64 ixPtr 1
  let minLean ← loadU64 ixPtr 9
  let c := AccountView.dataPtr cfg
  let d := AccountView.dataPtr pool
  let held ← tokenAmount buybackVault
  let cap ← loadU64 c cMaxBuyback
  let solIn0 := if maxIn <= held then maxIn else held
  let solIn := if solIn0 <= cap then solIn0 else cap
  SolanaM.require (solIn > 0) (Err.custom 14)
  let resA ← loadU64 d offResA
  let resB ← loadU64 d offResB
  let (leanOut, newB, newA) ← swapStep resB resA solIn minLean (← loadU16 d offFee)
  let leanDec ← loadU8 d offDecA
  let authBump ← loadU8 c cAuthBump
  let cfgKey := AccountView.keyPtr cfg
  tokenTransferCheckedSigned tokenProg buybackVault wsolMint solVault gauth solIn wsolDecimals tagAuth cfgKey authBump
  tokenTransferCheckedSigned tok22 leanVault leanMint burn pauth leanOut leanDec tagAuth (AccountView.keyPtr pool) (← loadU8 d offBump)
  burnSigned tok22 burn leanMint gauth leanOut leanDec cfgKey authBump
  storeU64 d offResA newA
  storeU64 d offResB newB
  addStat d offVolume solIn
  addStat c cSolSpent solIn
  addStat c cLeanBurnt leanOut
  addStat c cBuybacks 1
  let now ← currentTime
  -- at least the admin's interval since the last buyback (none yet: any time)
  let last ← loadU64 c cLastBuyback
  SolanaM.require (last == 0 || (now >= last && now - last >= (← loadU64 c cBuybackInterval))) (Err.custom 17)
  storeU64 c cLastBuyback now
  log64 6 solIn leanOut now 0

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n == 14) Err.notEnoughAccountKeys
    initConfig a0 progId ix.ptr ix.len
  else if op == 1 then
    SolanaM.require (n == 2) Err.notEnoughAccountKeys
    updateParams a0 progId ix.ptr ix.len
  else if op == 2 then
    SolanaM.require (n == 3) Err.notEnoughAccountKeys
    setRole a0 progId ix.ptr ix.len
  else if op == 3 then
    SolanaM.require (n == 3) Err.notEnoughAccountKeys
    setLeanPool a0 progId
  else if op == 4 then
    SolanaM.require (n == 14) Err.notEnoughAccountKeys
    launch a0 progId ix.ptr ix.len
  else if op == 5 then
    SolanaM.require (n == 11) Err.notEnoughAccountKeys
    buy a0 progId ix.ptr ix.len
  else if op == 6 then
    SolanaM.require (n == 11) Err.notEnoughAccountKeys
    sell a0 progId ix.ptr ix.len
  else if op == 7 then
    SolanaM.require (n == 2) Err.notEnoughAccountKeys
    graduate a0 progId
  else if op == 8 then
    SolanaM.require (n == 11) Err.notEnoughAccountKeys
    openPool a0 progId ix.ptr ix.len
  else if op == 9 then
    SolanaM.require (n == 14) Err.notEnoughAccountKeys
    deposit a0 progId ix.ptr ix.len
  else if op == 10 then
    SolanaM.require (n == 14) Err.notEnoughAccountKeys
    withdraw a0 progId ix.ptr ix.len
  else if op == 11 then
    SolanaM.require (n == 11) Err.notEnoughAccountKeys
    swap a0 progId ix.ptr ix.len
  else if op == 12 then
    SolanaM.require (n == 8) Err.notEnoughAccountKeys
    sweep a0 progId
  else if op == 13 then
    SolanaM.require (n == 8) Err.notEnoughAccountKeys
    claim a0 progId
  else if op == 14 then
    SolanaM.require (n == 13) Err.notEnoughAccountKeys
    buybackAndBurn a0 progId ix.ptr ix.len
  else
    SolanaM.fail Err.invalidInstructionData

end Launchpad
