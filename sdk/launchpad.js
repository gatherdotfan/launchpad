// The launchpad program, as a client sees it: its accounts, the exact arithmetic it does (BigInt, rounded
// as the program rounds), and every instruction. Used by the site (web/), the backend (server/), the keeper
// (keeper/) and the local bootstrap (local/). Nothing here holds a key: transactions are built and handed
// to whoever signs them.
//
// The program's own description of each instruction and account is the source of truth:
// program/Launchpad/Program.lean.

import {
  ComputeBudgetProgram, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction,
} from "@solana/web3.js";
import { Buffer } from "buffer";

export const TOKEN = new PublicKey("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
export const TOKEN_2022 = new PublicKey("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
export const ATA = new PublicKey("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
export const WSOL = new PublicKey("So11111111111111111111111111111111111111112");
export const LOADER3 = new PublicKey("BPFLoaderUpgradeab1e11111111111111111111111");
export const SYSTEM = SystemProgram.programId;

export const SUPPLY = 1_000_000_000_000_000n;
export const CURVE_TOKENS = 800_000_000_000_000n;
export const AMM_TOKENS = 200_000_000_000_000n;
export const VIRT_TOKENS = 266_666_666_666_666n;
export const DECIMALS = 6;
export const POOL_SIZE = 512;
export const CONFIG_SIZE = 384;
export const MINT_SIZE = 234; // a mint with a metadata pointer (before its metadata)
export const PHASE = ["curve", "complete", "amm"];
export const KIND = ["launch", "open"];

/** The program's own errors (custom program error n). */
export const ERRORS = {
  1: "the config is not this program's", 2: "only the admin may", 3: "above its cap", 4: "not in this phase",
  5: "the price moved past your slippage limit", 6: "only the keeper may", 7: "not the creator's account",
  8: "only the upgrade authority may", 9: "the mint is not fit for a launch", 10: "only pairs against SOL",
  11: "the mint has a freeze authority", 12: "over the creator-buy cap", 13: "the LEAN pool is already set (no longer raised)",
  14: "nothing to do", 15: "name, symbol or URI too long", 16: "not the account Config records",
  17: "too soon after the last buyback", 18: "not the pool's own Config",
};

// ------------------------------------------------------------------ addresses

export const configAddress = (program) => PublicKey.findProgramAddressSync([Buffer.from("config")], program);
export const authorityOf = (program, key) => PublicKey.findProgramAddressSync([Buffer.from("auth"), key.toBuffer()], program);
export const ataOf = (owner, mint, tokenProgram = TOKEN) =>
  PublicKey.findProgramAddressSync([owner.toBuffer(), tokenProgram.toBuffer(), mint.toBuffer()], ATA)[0];
export const programDataOf = (program) => PublicKey.findProgramAddressSync([program.toBuffer()], LOADER3)[0];

// ------------------------------------------------------------------ bytes

const u16 = (b, o) => BigInt(b.readUInt16LE(o));
const u64 = (b, o) => b.readBigUInt64LE(o);
const key = (b, o) => new PublicKey(b.subarray(o, o + 32));
const le64 = (v) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(v)); return b; };
const le16 = (v) => { const b = Buffer.alloc(2); b.writeUInt16LE(Number(v)); return b; };
const meta = (pubkey, isWritable = false, isSigner = false) => ({ pubkey, isWritable, isSigner });
const ZERO = PublicKey.default;

export function parseConfig(address, data) {
  const b = Buffer.from(data);
  if (b.length !== CONFIG_SIZE || u64(b, 0) !== 0x4749464e4f43504cn) return null;
  return {
    address, bump: b[9], authBump: b[10],
    admin: key(b, 16), keeper: key(b, 48), treasury: key(b, 80), leanMint: key(b, 112), leanPool: key(b, 144),
    buybackVault: key(b, 176), burn: key(b, 208), authority: key(b, 240),
    curveFeeBps: u16(b, 272), curveCreatorBps: u16(b, 274), snipeStartBps: u16(b, 276), snipeSlots: u16(b, 278),
    devBuyCapBps: u16(b, 280), ammLpBps: u16(b, 282), ammProtocolBps: u16(b, 284), ammCreatorBps: u16(b, 286),
    graduationSol: u64(b, 288), maxBuybackSol: u64(b, 296), lastBuyback: u64(b, 304),
    solSpent: u64(b, 312), leanBurnt: u64(b, 320), buybacks: u64(b, 328), treasurySwept: u64(b, 336),
    creatorPaid: u64(b, 344), launches: u64(b, 352), graduations: u64(b, 360), buybackSwept: u64(b, 368),
    buybackInterval: u64(b, 376),
  };
}

export function parsePool(address, data) {
  const b = Buffer.from(data);
  if (b.length !== POOL_SIZE || u64(b, 0) !== 0x31304c4f4f50504cn) return null;
  return {
    address, bump: b[8], decA: b[9], decB: b[10], lpFeeBps: u16(b, 12),
    mintA: key(b, 16), mintB: key(b, 48), vaultA: key(b, 80), vaultB: key(b, 112), lpMint: key(b, 144), auth: key(b, 176),
    resA: u64(b, 208), resB: u64(b, 216), shares: u64(b, 224), virtA: u64(b, 232), virtB: u64(b, 240),
    version: b[256], phase: PHASE[b[257]], kind: KIND[b[258]],
    curveFeeBps: u16(b, 260), curveCreatorBps: u16(b, 262), snipeStartBps: u16(b, 264), snipeSlots: u16(b, 266),
    ammLpBps: u16(b, 268), ammProtocolBps: u16(b, 270), ammCreatorBps: u16(b, 272),
    creator: key(b, 280), launchSlot: u64(b, 312), graduationSol: u64(b, 320), lockedShares: u64(b, 328),
    creatorOwed: u64(b, 336), buybackOwed: u64(b, 344), treasuryOwed: u64(b, 352),
    volume: u64(b, 360), fees: u64(b, 368), creatorPaid: u64(b, 376), toBuyback: u64(b, 384), toTreasury: u64(b, 392),
    config: key(b, 400),
  };
}

/** Every pool of the program. */
export async function fetchPools(connection, program) {
  const list = await connection.getProgramAccounts(program, { filters: [{ dataSize: POOL_SIZE }] });
  return list.map((a) => parsePool(a.pubkey, a.account.data)).filter(Boolean);
}
export async function fetchConfig(connection, program) {
  const [address] = configAddress(program);
  const acc = await connection.getAccountInfo(address);
  return acc ? parseConfig(address, acc.data) : null;
}
export async function fetchPool(connection, address) {
  const acc = await connection.getAccountInfo(address);
  return acc ? parsePool(address, acc.data) : null;
}

// ------------------------------------------------------------------ the arithmetic (as the program does it)

export const mulDiv = (a, b, d) => (a * b) / d;
export const mulDivCeil = (a, b, d) => (a * b + d - 1n) / d;

/** The fee on a SOL leg, rounded up, and its split: creator, then 50/50 buyback/treasury (odd lamport to
 * the treasury). */
export function feeSplit(leg, feeBps, creatorBps) {
  const fee = mulDivCeil(leg, feeBps, 10000n);
  let creator = mulDiv(leg, creatorBps, 10000n);
  if (creator > fee) creator = fee;
  const protocol = fee - creator;
  const buyback = protocol / 2n;
  return { fee, creator, buyback, treasury: protocol - buyback };
}
export function surcharge(startBps, slots, elapsed) {
  return elapsed >= slots ? 0n : (startBps * (slots - elapsed)) / slots;
}
export const surchargeAt = (pool, slot) =>
  surcharge(pool.snipeStartBps, pool.snipeSlots, BigInt(slot) >= pool.launchSlot ? BigInt(slot) - pool.launchSlot : 0n);

/** A buy on a curve with `gross` lamports at most. `null` when the program would refuse it. */
export function curveBuyQuote(pool, gross, extraBps = 0n) {
  gross = BigInt(gross);
  const feeBps = pool.curveFeeBps + extraBps, creatorBps = pool.curveCreatorBps;
  const x = pool.resB + pool.virtB, y = pool.resA + pool.virtA, real = pool.resA;
  if (pool.phase !== "curve" || real === 0n || gross === 0n) return null;
  const f = feeSplit(gross, feeBps, creatorBps);
  if (f.fee >= gross) return null;
  const net = gross - f.fee;
  const out = mulDiv(y, net, x + net);
  if (out >= real) {
    const need = mulDivCeil(x, real, y - real);
    const f2 = feeSplit(need, feeBps, creatorBps);
    return { out: real, net: need, ...f2, paid: need + f2.fee, complete: true, feeBps };
  }
  if (out === 0n) return null;
  return { out, net, ...f, paid: gross, complete: false, feeBps };
}
/** A launch's pool as `Launch` makes it, before the creator's buy: for quoting that buy. */
export function freshPool(config) {
  return {
    phase: "curve", kind: "launch", resA: CURVE_TOKENS, resB: 0n, virtA: VIRT_TOKENS, virtB: config.graduationSol / 3n,
    curveFeeBps: config.curveFeeBps, curveCreatorBps: config.curveCreatorBps, snipeStartBps: config.snipeStartBps,
    snipeSlots: config.snipeSlots, graduationSol: config.graduationSol, decA: DECIMALS, creatorOwed: 0n, buybackOwed: 0n, treasuryOwed: 0n,
  };
}
/** The most tokens a creator's buy may take (the cap is a share of the supply). */
export const devBuyCapTokens = (config) => (SUPPLY / 10000n) * config.devBuyCapBps;
/** The creator's buy of `lamports` at launch (no surcharge), and whether the cap allows it. */
export function devBuyQuote(config, lamports) {
  const q = curveBuyQuote(freshPool(config), lamports);
  return q && { ...q, allowed: q.out <= devBuyCapTokens(config) };
}
/** The largest creator's buy, in lamports, that the cap allows. */
export function maxDevBuy(config) {
  let lo = 0n, hi = config.graduationSol * 2n;
  while (lo < hi) {
    const mid = (lo + hi + 1n) / 2n;
    const q = devBuyQuote(config, mid);
    if (q && q.allowed && !q.complete) lo = mid; else hi = mid - 1n;
  }
  return lo;
}

/** A sale of `tokens` on a curve: what the reserve pays (`gross`), the fee and what the seller gets. */
export function curveSellQuote(pool, tokens, extraBps = 0n) {
  tokens = BigInt(tokens);
  if (pool.phase !== "curve" || tokens === 0n) return null;
  const x = pool.resB + pool.virtB, y = pool.resA + pool.virtA;
  const gross = mulDiv(x, tokens, y + tokens);
  if (gross === 0n || gross > pool.resB) return null;
  const feeBps = pool.curveFeeBps + extraBps;
  const f = feeSplit(gross, feeBps, pool.curveCreatorBps);
  if (f.fee >= gross) return null;
  return { gross, ...f, got: gross - f.fee, feeBps };
}
/** lean-amm's swap: the LP fee stays in, `out` from the other side. */
export function swapOut(resIn, resOut, amountIn, lpBps) {
  const after = (amountIn * (10000n - lpBps)) / 10000n;
  return (after * resOut) / (resIn + after);
}
/** A swap on an AMM pool: SOL in (`solIn` true) or tokens in. */
export function ammQuote(pool, solIn, amount) {
  amount = BigInt(amount);
  if (pool.phase !== "amm" || amount === 0n || pool.resA === 0n || pool.resB === 0n) return null;
  const feeBps = pool.ammProtocolBps + pool.ammCreatorBps;
  if (solIn) {
    const f = feeSplit(amount, feeBps, pool.ammCreatorBps);
    const out = swapOut(pool.resB, pool.resA, amount - f.fee, pool.lpFeeBps);
    if (out === 0n || out >= pool.resA) return null;
    return { out, ...f, paid: amount };
  }
  const gross = swapOut(pool.resA, pool.resB, amount, pool.lpFeeBps);
  if (gross === 0n || gross >= pool.resB) return null;
  const f = feeSplit(gross, feeBps, pool.ammCreatorBps);
  return { gross, ...f, got: gross - f.fee, out: gross - f.fee };
}
export const atLeast = (amount, slipBps) => (BigInt(amount) * (10000n - BigInt(slipBps))) / 10000n;

/** SOL per whole token, from the effective reserves. */
export function priceSol(pool) {
  const x = Number(pool.resB + pool.virtB) / 1e9, y = Number(pool.resA + pool.virtA) / 10 ** pool.decA;
  return y > 0 ? x / y : 0;
}
/** Market cap in SOL: the price times the whole supply (launches). */
export const mcapSol = (pool) => priceSol(pool) * Number(SUPPLY) / 10 ** DECIMALS;
/** How far a curve is towards graduation, 0 to 1. */
export const progress = (pool) => pool.phase === "curve" ? Math.min(1, Number(pool.resB) / Number(pool.graduationSol || 1n)) : 1;

// ------------------------------------------------------------------ instructions

const ix = (program, keys, data) => new TransactionInstruction({ programId: program, keys, data: Buffer.from(data) });

export function initConfigIx(program, { authority, keeper, treasury, leanMint }) {
  const [config, bump] = configAddress(program);
  const [gauth, authBump] = authorityOf(program, config);
  return ix(program, [
    meta(authority, true, true), meta(config, true), meta(program), meta(programDataOf(program)),
    meta(gauth, true), meta(WSOL), meta(ataOf(gauth, WSOL)), meta(leanMint), meta(ataOf(gauth, leanMint, TOKEN_2022)),
    meta(treasury), meta(keeper), meta(SYSTEM), meta(TOKEN), meta(TOKEN_2022),
  ], [0, bump, authBump]);
}
/** `params`: the eight bps values (as Config's), graduation and max buyback in lamports, and the least time
 * between buybacks in seconds (`buybackInterval`, at most 7 days; required, since 0 removes the limit). */
export function updateParamsIx(program, admin, p) {
  const [config] = configAddress(program);
  if (p.buybackInterval === undefined) throw new Error("buybackInterval is required (seconds; 0 removes the limit)");
  const bps = [p.curveFeeBps, p.curveCreatorBps, p.snipeStartBps, p.snipeSlots, p.devBuyCapBps, p.ammLpBps, p.ammProtocolBps, p.ammCreatorBps];
  return ix(program, [meta(admin, false, true), meta(config, true)],
    Buffer.concat([Buffer.from([1]), ...bps.map(le16), le64(p.graduationSol), le64(p.maxBuybackSol), le64(p.buybackInterval)]));
}
/** A new keeper, admin or treasury. A new admin must sign the transaction too. */
export function setRoleIx(program, admin, what, target) {
  const [config] = configAddress(program);
  const code = { keeper: 0, admin: 1, treasury: 2 }[what];
  return ix(program, [meta(admin, false, true), meta(config, true), meta(target, false, what === "admin")], [2, code]);
}
export function setLeanPoolIx(program, admin, pool) {
  const [config] = configAddress(program);
  return ix(program, [meta(admin, false, true), meta(config, true), meta(pool)], [3]);
}

/** The accounts of a launch's pool, from its key and mint. */
export function launchAccounts(program, poolKey, mint, lpMint) {
  const [auth, bump] = authorityOf(program, poolKey);
  return { pool: poolKey, auth, bump, mint, lpMint, vaultA: ataOf(auth, mint, TOKEN_2022), vaultB: ataOf(auth, WSOL) };
}

export function launchIx(program, creator, a, { name, symbol, uri, devBuy = 0n, devMinOut = 0n }) {
  const [config] = configAddress(program);
  const n = Buffer.from(name, "utf8"), s = Buffer.from(symbol, "utf8"), u = Buffer.from(uri, "utf8");
  if (n.length < 1 || n.length > 32 || s.length < 1 || s.length > 10 || u.length > 200) throw new Error("name ≤ 32 bytes, symbol ≤ 10, URI ≤ 200");
  return ix(program, [
    meta(creator, true, true), meta(a.mint, true), meta(a.pool, true, true), meta(a.auth, true), meta(a.vaultA, true),
    meta(a.vaultB, true), meta(a.lpMint), meta(config, true), meta(WSOL), meta(SYSTEM), meta(TOKEN), meta(TOKEN_2022),
    meta(ataOf(creator, a.mint, TOKEN_2022), true), meta(ataOf(creator, WSOL), true),
  ], Buffer.concat([Buffer.from([4, a.bump]), le64(devBuy), le64(devMinOut), Buffer.from([n.length, s.length, u.length]), n, s, u]));
}

const tradeKeys = (pool, user) => [
  meta(user, false, true), meta(pool.address, true), meta(pool.auth), meta(pool.mintA), meta(WSOL),
  meta(pool.vaultA, true), meta(pool.vaultB, true), meta(ataOf(user, pool.mintA, TOKEN_2022), true), meta(ataOf(user, WSOL), true),
  meta(TOKEN_2022), meta(TOKEN),
];
export const curveBuyIx = (program, pool, user, solIn, minOut) => ix(program, tradeKeys(pool, user), Buffer.concat([Buffer.from([5]), le64(solIn), le64(minOut)]));
export const curveSellIx = (program, pool, user, tokens, minSol) => ix(program, tradeKeys(pool, user), Buffer.concat([Buffer.from([6]), le64(tokens), le64(minSol)]));
export const graduateIx = (program, pool) => ix(program, [meta(pool, true), meta(configAddress(program)[0], true)], [7]);

export function openPoolIx(program, a, tokenProgramA) {
  const [config] = configAddress(program);
  return ix(program, [
    meta(a.pool, true, true), meta(a.auth, true), meta(a.mint), meta(WSOL), meta(a.vaultA), meta(a.vaultB), meta(a.lpMint),
    meta(SYSTEM), meta(TOKEN), meta(tokenProgramA), meta(config),
  ], [8, a.bump]);
}
const liquidityKeys = (pool, user, progA) => [
  meta(user, false, true), meta(pool.address, true), meta(pool.auth), meta(pool.mintA), meta(WSOL),
  meta(pool.vaultA, true), meta(pool.vaultB, true), meta(ataOf(user, pool.mintA, progA), true), meta(ataOf(user, WSOL), true),
  meta(pool.lpMint, true), meta(ataOf(user, pool.lpMint), true), meta(TOKEN), meta(progA), meta(TOKEN),
];
export const depositIx = (program, pool, user, progA, maxA, maxB, minShares) =>
  ix(program, liquidityKeys(pool, user, progA), Buffer.concat([Buffer.from([9]), le64(maxA), le64(maxB), le64(minShares)]));
export const withdrawIx = (program, pool, user, progA, shares, minA, minB) =>
  ix(program, liquidityKeys(pool, user, progA), Buffer.concat([Buffer.from([10]), le64(shares), le64(minA), le64(minB)]));
export function swapIx(program, pool, user, progA, solIn, amount, minOut) {
  return ix(program, [
    meta(user, false, true), meta(pool.address, true), meta(pool.auth), meta(pool.mintA), meta(WSOL),
    meta(pool.vaultA, true), meta(pool.vaultB, true), meta(ataOf(user, pool.mintA, progA), true), meta(ataOf(user, WSOL), true),
    meta(progA), meta(TOKEN),
  ], Buffer.concat([Buffer.from([11, solIn ? 1 : 0]), le64(amount), le64(minOut)]));
}
export function sweepIx(program, pool, config) {
  return ix(program, [
    meta(pool.address, true), meta(pool.auth), meta(WSOL), meta(pool.vaultB, true), meta(config.address, true),
    meta(config.buybackVault, true), meta(config.treasury, true), meta(TOKEN),
  ], [12]);
}
export function claimIx(program, pool, creator) {
  return ix(program, [
    meta(creator, false, true), meta(pool.address, true), meta(pool.auth), meta(WSOL), meta(pool.vaultB, true),
    meta(ataOf(creator, WSOL), true), meta(TOKEN), meta(configAddress(program)[0], true),
  ], [13]);
}
export function buybackIx(program, config, leanPool, keeper, maxSolIn, minLeanOut) {
  return ix(program, [
    meta(keeper, false, true), meta(config.address, true), meta(config.authority), meta(config.buybackVault, true),
    meta(leanPool.address, true), meta(leanPool.auth), meta(leanPool.vaultA, true), meta(leanPool.vaultB, true),
    meta(config.leanMint, true), meta(WSOL), meta(config.burn, true), meta(TOKEN), meta(TOKEN_2022),
  ], Buffer.concat([Buffer.from([14]), le64(maxSolIn), le64(minLeanOut)]));
}

// ------------------------------------------------------------------ token programs and wrapped SOL

export function createAtaIx(payer, owner, mint, tokenProgram = TOKEN) {
  return new TransactionInstruction({
    programId: ATA, data: Buffer.from([1]), // idempotent
    keys: [meta(payer, true, true), meta(ataOf(owner, mint, tokenProgram), true), meta(owner), meta(mint), meta(SYSTEM), meta(tokenProgram)],
  });
}
/** `lamports` of SOL into the user's wSOL account (made if missing). */
export const wrapIxs = (user, lamports) => [
  createAtaIx(user, user, WSOL),
  SystemProgram.transfer({ fromPubkey: user, toPubkey: ataOf(user, WSOL), lamports: BigInt(lamports) }),
  new TransactionInstruction({ programId: TOKEN, keys: [meta(ataOf(user, WSOL), true)], data: Buffer.from([17]) }),
];
/** Closes the user's wSOL account: all of it back as SOL. */
export const unwrapIx = (user) => new TransactionInstruction({
  programId: TOKEN, keys: [meta(ataOf(user, WSOL), true), meta(user, true), meta(user, false, true)], data: Buffer.from([9]),
});
export function initMint2Ix(tokenProgram, mint, decimals, authority) {
  return new TransactionInstruction({
    programId: tokenProgram, keys: [meta(mint, true)],
    data: Buffer.concat([Buffer.from([20, decimals]), authority.toBuffer(), Buffer.from([0])]),
  });
}
/** Token-2022 `InitializeMetadataPointer`: no authority, the metadata in the mint itself. */
export const metadataPointerIx = (mint) => new TransactionInstruction({
  programId: TOKEN_2022, keys: [meta(mint, true)], data: Buffer.concat([Buffer.from([39, 0]), ZERO.toBuffer(), mint.toBuffer()]),
});
export const budget = (units, microLamports = 0) => [
  ComputeBudgetProgram.setComputeUnitLimit({ units }),
  ...(microLamports ? [ComputeBudgetProgram.setComputeUnitPrice({ microLamports })] : []),
];

// ------------------------------------------------------------------ whole operations

/** A launch, as two transactions: the accounts it needs (signed by the creator, the mint, the pool and the
 * LP mint), then `Launch` itself with the optional creator buy (signed by the creator and the pool). */
export async function launchTxs(connection, program, creator, { name, symbol, uri, devBuy = 0n, devMinOut = 0n, mint = Keypair.generate(), priority = 0 }) {
  const pool = Keypair.generate(), lp = Keypair.generate();
  const a = launchAccounts(program, pool.publicKey, mint.publicKey, lp.publicKey);
  const metaLen = 4 + 32 + 32 + 4 + Buffer.byteLength(name) + 4 + Buffer.byteLength(symbol) + 4 + Buffer.byteLength(uri) + 4;
  const [mintRent, poolRent, lpRent] = await Promise.all([
    connection.getMinimumBalanceForRentExemption(MINT_SIZE + metaLen),
    connection.getMinimumBalanceForRentExemption(POOL_SIZE),
    connection.getMinimumBalanceForRentExemption(82),
  ]);
  const setup = new Transaction().add(...budget(200_000, priority),
    SystemProgram.createAccount({ fromPubkey: creator, newAccountPubkey: a.mint, lamports: mintRent, space: MINT_SIZE, programId: TOKEN_2022 }),
    metadataPointerIx(a.mint),
    initMint2Ix(TOKEN_2022, a.mint, DECIMALS, a.auth),
    SystemProgram.createAccount({ fromPubkey: creator, newAccountPubkey: a.pool, lamports: poolRent, space: POOL_SIZE, programId: program }),
    SystemProgram.createAccount({ fromPubkey: creator, newAccountPubkey: a.lpMint, lamports: lpRent, space: 82, programId: TOKEN }),
    initMint2Ix(TOKEN, a.lpMint, DECIMALS, a.auth),
    createAtaIx(creator, a.auth, a.mint, TOKEN_2022),
    createAtaIx(creator, a.auth, WSOL));
  const launch = launchTx(program, creator, a, { name, symbol, uri, devBuy, devMinOut, priority });
  return { accounts: a, mint: a.mint, pool: a.pool, keys: { pool, mint: a.mint, lpMint: a.lpMint },
    setup: { tx: setup, signers: [mint, pool, lp] }, launch: { tx: launch, signers: [pool] } };
}
/** A launch's second transaction, on the accounts its first created (`a`, from `launchAccounts`): also how a
 * launch whose second transaction was refused or never signed is finished later, on the same accounts. */
export function launchTx(program, creator, a, { name, symbol, uri, devBuy = 0n, devMinOut = 0n, priority = 0 }) {
  const launch = new Transaction().add(...budget(400_000, priority));
  launch.add(createAtaIx(creator, creator, a.mint, TOKEN_2022));
  if (devBuy > 0n) launch.add(...wrapIxs(creator, devBuy)); else launch.add(createAtaIx(creator, creator, WSOL));
  return launch.add(launchIx(program, creator, a, { name, symbol, uri, devBuy, devMinOut }), unwrapIx(creator));
}

/** A buy on a curve with SOL, graduating the pool in the same transaction when it completes it. */
export function curveBuyTx(program, pool, user, gross, minOut, complete, priority = 0) {
  const tx = new Transaction().add(...budget(complete ? 300_000 : 200_000, priority),
    createAtaIx(user, user, pool.mintA, TOKEN_2022), ...wrapIxs(user, gross),
    curveBuyIx(program, pool, user, gross, minOut));
  if (complete) tx.add(graduateIx(program, pool.address));
  return tx.add(unwrapIx(user));
}
export function curveSellTx(program, pool, user, tokens, minSol, priority = 0) {
  return new Transaction().add(...budget(200_000, priority), createAtaIx(user, user, WSOL),
    curveSellIx(program, pool, user, tokens, minSol), unwrapIx(user));
}
export function swapTx(program, pool, user, progA, solIn, amount, minOut, priority = 0) {
  const tx = new Transaction().add(...budget(200_000, priority), createAtaIx(user, user, pool.mintA, progA));
  tx.add(...(solIn ? wrapIxs(user, amount) : [createAtaIx(user, user, WSOL)]));
  return tx.add(swapIx(program, pool, user, progA, solIn, amount, minOut), unwrapIx(user));
}
export function depositTx(program, pool, user, progA, maxA, maxB, minShares, priority = 0) {
  return new Transaction().add(...budget(200_000, priority), createAtaIx(user, user, pool.lpMint), ...wrapIxs(user, maxB),
    depositIx(program, pool, user, progA, maxA, maxB, minShares), unwrapIx(user));
}
export function withdrawTx(program, pool, user, progA, shares, minA, minB, priority = 0) {
  return new Transaction().add(...budget(200_000, priority), createAtaIx(user, user, pool.mintA, progA), createAtaIx(user, user, WSOL),
    withdrawIx(program, pool, user, progA, shares, minA, minB), unwrapIx(user));
}
export function claimTx(program, pool, creator, priority = 0) {
  return new Transaction().add(...budget(100_000, priority), createAtaIx(creator, creator, WSOL), claimIx(program, pool, creator), unwrapIx(creator));
}

/** An AMM pool of `mint` against SOL, as two transactions (accounts, then OpenPool and the first deposit). */
export async function openPoolTxs(connection, program, opener, mint, tokenProgramA, maxA, maxB, priority = 0) {
  const pool = Keypair.generate(), lp = Keypair.generate();
  const [auth, bump] = authorityOf(program, pool.publicKey);
  const a = { pool: pool.publicKey, auth, bump, mint, lpMint: lp.publicKey, vaultA: ataOf(auth, mint, tokenProgramA), vaultB: ataOf(auth, WSOL) };
  const [poolRent, lpRent] = await Promise.all([connection.getMinimumBalanceForRentExemption(POOL_SIZE), connection.getMinimumBalanceForRentExemption(82)]);
  const setup = new Transaction().add(...budget(200_000, priority),
    SystemProgram.createAccount({ fromPubkey: opener, newAccountPubkey: a.pool, lamports: poolRent, space: POOL_SIZE, programId: program }),
    SystemProgram.createAccount({ fromPubkey: opener, newAccountPubkey: a.lpMint, lamports: lpRent, space: 82, programId: TOKEN }),
    initMint2Ix(TOKEN, a.lpMint, DECIMALS, a.auth),
    createAtaIx(opener, a.auth, mint, tokenProgramA), createAtaIx(opener, a.auth, WSOL));
  const poolView = { address: a.pool, auth, mintA: mint, vaultA: a.vaultA, vaultB: a.vaultB, lpMint: a.lpMint };
  const open = new Transaction().add(...budget(300_000, priority), openPoolIx(program, a, tokenProgramA),
    createAtaIx(opener, opener, a.lpMint), ...wrapIxs(opener, maxB),
    depositIx(program, poolView, opener, tokenProgramA, maxA, maxB, 0n), unwrapIx(opener));
  return { accounts: a, pool: a.pool, setup: { tx: setup, signers: [pool, lp] }, open: { tx: open, signers: [pool] } };
}

/** Sends a transaction: `sign(tx)` signs and sends it (the wallet), after the extra signers; then waits for
 * it by asking for its status (no websocket, so it works through a plain HTTP relay). */
export async function send(connection, payer, tx, signers, sign, onSent) {
  const { blockhash, lastValidBlockHeight } = await connection.getLatestBlockhash("confirmed");
  tx.recentBlockhash = blockhash;
  tx.feePayer = payer;
  if (signers?.length) tx.partialSign(...signers);
  const sig = await sign(tx);
  onSent?.(sig);
  await confirm(connection, sig, lastValidBlockHeight);
  return sig;
}
/** Waits for `sig`: returns once confirmed; throws its error in words if it failed, or that it expired. An RPC
 * error on the way (a busy node, a rate limit) is not the transaction's: it asks again, and if the network has
 * not answered for 90 s it throws an error marked `unknown` (the transaction may still land). `ours(i)`: is
 * top-level instruction `i` this program's (for `explain`). */
export async function confirm(connection, sig, lastValidBlockHeight, ours) {
  let quietSince = Date.now();
  for (let i = 0; ; i++) {
    let s;
    try {
      ({ value: [s] } = await connection.getSignatureStatuses([sig]));
      quietSince = Date.now();
    } catch {
      if (Date.now() - quietSince > 90_000) throw Object.assign(new Error("the network didn't answer: check the transaction before trying again"), { unknown: true });
      await new Promise((r) => setTimeout(r, 1500));
      continue;
    }
    if (s?.err) throw new Error(explain(s.err, ours));
    if (s && (s.confirmationStatus === "confirmed" || s.confirmationStatus === "finalized")) return;
    if (i % 10 === 9 && lastValidBlockHeight) {
      const h = await connection.getBlockHeight("confirmed").catch(() => 0);
      if (h > lastValidBlockHeight) throw new Error("the transaction expired before it landed: try again");
    }
    await new Promise((r) => setTimeout(r, 400));
  }
}

/** A program error, in words. `ours(i)`, when given: is top-level instruction `i` this program's? A custom
 * error code is read as this program's only then (the System and Token programs number theirs too: their 1 is
 * "not enough"), or when the failing instruction is not known. */
export function explain(e, ours) {
  const s = typeof e === "string" ? e : JSON.stringify(e?.message ?? e);
  const m = /"Custom":(\d+)/.exec(s) || /custom program error: 0x([0-9a-f]+)/i.exec(s);
  if (m) {
    const n = m[0].includes("0x") ? parseInt(m[1], 16) : Number(m[1]);
    const at = /"InstructionError":\[(\d+)/.exec(s) || /Error processing Instruction (\d+)/i.exec(s);
    const mine = !ours || !at || ours(Number(at[1]));
    if (mine && ERRORS[n]) return ERRORS[n];
    if (!mine && n === 1) return "not enough SOL or tokens for this";
  }
  if (/insufficient (funds|lamports)/i.test(s)) return "not enough SOL";
  return s.length > 240 ? s.slice(0, 240) + "…" : s;
}

// ------------------------------------------------------------------ events (sol_log_64, first value the event)

export const EVENTS = { 1: "launch", 2: "trade", 3: "graduate", 4: "sweep", 5: "claim", 6: "buyback" };

/** The program's events in a confirmed transaction's logs, each with the top-level instruction it came
 * from (its accounts), in order. */
export function eventsOf(program, message, logs) {
  const id = program.toBase58();
  const keys = message.staticAccountKeys ?? message.accountKeys;
  const ixs = message.compiledInstructions.map((i) => ({
    program: keys[i.programIdIndex].toBase58(), accounts: i.accountKeyIndexes.map((k) => keys[k]?.toBase58()), op: i.data[0],
  }));
  const ours = ixs.filter((i) => i.program === id);
  const out = [];
  let n = -1, depth = 0, inOurs = false;
  for (const line of logs || []) {
    const inv = /^Program (\S+) invoke \[(\d+)\]$/.exec(line);
    if (inv) { depth = Number(inv[2]); if (depth === 1) { inOurs = inv[1] === id; if (inOurs) n++; } continue; }
    const m = /^Program log: 0x([0-9a-f]+), 0x([0-9a-f]+), 0x([0-9a-f]+), 0x([0-9a-f]+), 0x([0-9a-f]+)$/.exec(line);
    if (m && inOurs && ours[n]) {
      const v = m.slice(1).map((h) => BigInt("0x" + h));
      const kind = EVENTS[Number(v[0])];
      if (kind) out.push({ kind, values: v.slice(1), accounts: ours[n].accounts, op: ours[n].op, ix: n });
    }
  }
  return out;
}

/** A Token-2022 mint's own metadata (the token-metadata extension), or null. */
export function mintMetadata(data) {
  const b = Buffer.from(data);
  let o = 166;
  while (o + 4 <= b.length) {
    const type = b.readUInt16LE(o), len = b.readUInt16LE(o + 2);
    if (type === 0) break;
    if (type === 19) {
      let p = o + 4 + 64;
      const str = () => { const n = b.readUInt32LE(p); const s = b.subarray(p + 4, p + 4 + n).toString("utf8"); p += 4 + n; return s; };
      const updateAuthority = new PublicKey(b.subarray(o + 4, o + 36));
      return { updateAuthority, name: str(), symbol: str(), uri: str() };
    }
    o += 4 + len;
  }
  return null;
}
