// The whole life of a launch on the local validator, through the SDK, as the site does it: launch with a
// creator buy, buys and sells (each checked against the SDK's quote to the token), the final buy with
// Graduate, AMM swaps both ways, a deposit and withdrawal, the sweep, the creator's claim and the keeper's
// buyback and burn. Run after local/start.sh: `npm run smoke`. On devnet (NETWORK=devnet, with RPC_URL,
// LAUNCHPAD_STATE and ADMIN_KEYPAIR as for bootstrap.mjs) the admin funds the two test wallets, and the
// amounts scale with Config's graduation; stop the keeper first, or it may sweep or buy back in between.
import { PublicKey, SystemProgram, Transaction } from "@solana/web3.js";
import * as lp from "@launchpad/sdk";
import { SOL, connect, keyOf, readState, sendWith, sleep } from "./lib.mjs";

const st = readState();
const connection = connect();
const program = new PublicKey(st.program);
const creator = keyOf("alice"), trader = keyOf("bob"), keeper = keyOf("keeper");
const DEVNET = process.env.NETWORK === "devnet";
let passed = 0, failed = 0;
const check = (what, ok, detail = "") => { ok ? passed++ : failed++; console.log(`${ok ? "  ok " : "  FAIL"} ${what}${!ok && detail !== "" ? "  — " + detail : ""}`); };
const tokenBal = async (owner, mint, prog = lp.TOKEN_2022) => {
  const a = await connection.getAccountInfo(lp.ataOf(owner, mint, prog));
  return a ? a.data.readBigUInt64LE(64) : 0n;
};
const solBal = async (k) => BigInt(await connection.getBalance(k));
const pool = async (k) => lp.fetchPool(connection, k);
const vaultOk = async (p) => {
  const v = (await connection.getAccountInfo(p.vaultB)).data.readBigUInt64LE(64);
  return v === p.resB + p.creatorOwed + p.buybackOwed + p.treasuryOwed;
};

console.log("Launch");
const cfg = await lp.fetchConfig(connection, program);
// a trade's size: a fifth of what graduates a curve (1 SOL on the local validator's 5 SOL)
const UNIT = cfg.graduationSol / 5n;
if (DEVNET) {
  // the admin tops the test wallets up to what this run spends: the creator's buy and rent; the trader's
  // buys to graduation, the swaps and the deposit
  const admin = keyOf("admin");
  const want = [[creator, cfg.graduationSol / 2n + SOL / 20n], [trader, cfg.graduationSol * 2n + SOL / 10n]];
  const tx = new Transaction();
  for (const [k, lamports] of want) {
    const has = BigInt(await connection.getBalance(k.publicKey));
    if (has < lamports) tx.add(SystemProgram.transfer({ fromPubkey: admin.publicKey, toPubkey: k.publicKey, lamports: lamports - has }));
  }
  if (tx.instructions.length) await sendWith(connection, admin, tx);
}
const maxDev = lp.maxDevBuy(cfg);
check("the SDK finds the largest creator buy the cap allows", lp.devBuyQuote(cfg, maxDev).allowed && !lp.devBuyQuote(cfg, maxDev + 1n).allowed, String(maxDev));
const devBuy = maxDev / 2n;
const dq = lp.devBuyQuote(cfg, devBuy);
const l = await lp.launchTxs(connection, program, creator.publicKey, { name: "Smoke Test", symbol: "SMOKE", uri: "http://localhost:8787/m/test.json", devBuy, devMinOut: dq.out });
await sendWith(connection, creator, l.setup.tx, l.setup.signers);
const sig = await sendWith(connection, creator, l.launch.tx, l.launch.signers);
let p = await pool(l.pool);
check("the pool is a launch on its curve", p.phase === "curve" && p.kind === "launch" && p.creator.equals(creator.publicKey));
check("the creator's buy got exactly the SDK's quote", (await tokenBal(creator.publicKey, l.mint)) === dq.out && lp.CURVE_TOKENS - p.resA === dq.out);
check("the SOL vault holds the reserve and the ledgers", await vaultOk(p));
const supply = (await connection.getTokenSupply(l.mint)).value;
check("1,000,000,000 tokens, no mint authority", supply.amount === lp.SUPPLY.toString() && (await connection.getAccountInfo(l.mint)).data.readUInt32LE(0) === 0);
{
  const tx = await connection.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 });
  const ev = lp.eventsOf(program, tx.transaction.message, tx.meta.logMessages);
  check("the launch's events are in its logs", ev.some((e) => e.kind === "launch") && ev.some((e) => e.kind === "trade"), JSON.stringify(ev.map((e) => e.kind)));
}

console.log("The curve");
// wait out the anti-snipe window so the quotes are at the base fee
const slot0 = BigInt(await connection.getSlot());
while (BigInt(await connection.getSlot()) < p.launchSlot + p.snipeSlots) await sleep(400);
check("the surcharge is over", lp.surchargeAt(p, await connection.getSlot()) === 0n, String(slot0));
{
  p = await pool(l.pool);
  const q = lp.curveBuyQuote(p, UNIT);
  const before = await tokenBal(trader.publicKey, l.mint);
  await sendWith(connection, trader, lp.curveBuyTx(program, p, trader.publicKey, UNIT, lp.atLeast(q.out, 50), false));
  const got = (await tokenBal(trader.publicKey, l.mint)) - before;
  check("a buy gets exactly the SDK's quote", got === q.out, `${got} vs ${q.out}`);
  const p2 = await pool(l.pool);
  check("the ledgers grew by the quote's split", p2.creatorOwed - p.creatorOwed === q.creator && p2.buybackOwed - p.buybackOwed === q.buyback && p2.treasuryOwed - p.treasuryOwed === q.treasury);
  check("the reserve grew by the net", p2.resB - p.resB === q.net);
  p = p2;
}
{
  const tokens = (await tokenBal(trader.publicKey, l.mint)) / 2n;
  const q = lp.curveSellQuote(p, tokens);
  const before = await solBal(trader.publicKey);
  await sendWith(connection, trader, lp.curveSellTx(program, p, trader.publicKey, tokens, lp.atLeast(q.got, 50)));
  const after = await solBal(trader.publicKey);
  const p2 = await pool(l.pool);
  check("a sale pays the reserve's share", p.resB - p2.resB === q.gross && p2.resA - p.resA === tokens);
  check("the seller got the quote less the network fee", after - before <= q.got && q.got - (after - before) < 20_000n, `${after - before} vs ${q.got}`);
  check("the vault still balances", await vaultOk(p2));
  p = p2;
}
{
  // the final buy: more than enough, so the program charges only what completes the curve
  const left = p.graduationSol - p.resB;
  const q = lp.curveBuyQuote(p, left * 2n);
  check("the SDK sees the buy completes the curve", q.complete === true && q.out === p.resA);
  const before = await solBal(trader.publicKey);
  await sendWith(connection, trader, lp.curveBuyTx(program, p, trader.publicKey, left * 2n, lp.atLeast(q.out, 50), true));
  const spent = before - (await solBal(trader.publicKey));
  p = await pool(l.pool);
  check("the final buy graduates the pool in the same transaction", p.phase === "amm");
  check("the buyer paid what the quote said (and the network fee), the rest came back", spent >= q.paid && spent - q.paid < 50_000n, `${spent} vs ${q.paid}`);
  // selling the curve out raises 3 × (graduation / 3, rounded down): up to 2 lamports under graduation,
  // and the rounding of every trade before only adds to it
  check("the AMM holds the 200M tokens and the SOL raised", p.resA === lp.AMM_TOKENS &&
    p.resB >= p.graduationSol - p.graduationSol % 3n && p.virtA === 0n && p.virtB === 0n, `${p.resA} ${p.resB}`);
  check("the vault balances after graduation", await vaultOk(p));
}

console.log("The AMM");
{
  const q = lp.ammQuote(p, true, UNIT / 2n);
  const before = await tokenBal(trader.publicKey, l.mint);
  await sendWith(connection, trader, lp.swapTx(program, p, trader.publicKey, lp.TOKEN_2022, true, UNIT / 2n, lp.atLeast(q.out, 50)));
  check("a swap of SOL in gets exactly the quote", (await tokenBal(trader.publicKey, l.mint)) - before === q.out);
  p = await pool(l.pool);
  const tokens = (await tokenBal(trader.publicKey, l.mint)) / 3n;
  const q2 = lp.ammQuote(p, false, tokens);
  const r0 = p.resB;
  await sendWith(connection, trader, lp.swapTx(program, p, trader.publicKey, lp.TOKEN_2022, false, tokens, lp.atLeast(q2.out, 50)));
  p = await pool(l.pool);
  check("a swap of tokens in takes the quote's gross from the reserve", r0 - p.resB === q2.gross);
  check("the vault balances after swaps", await vaultOk(p));
}
{
  const lpMintKey = p.lpMint;
  const maxA = (await tokenBal(trader.publicKey, l.mint)) / 2n;
  const maxB = (maxA * p.resB) / p.resA + 1n;
  await sendWith(connection, trader, lp.depositTx(program, p, trader.publicKey, lp.TOKEN_2022, maxA, maxB, 1n));
  const shares = await tokenBal(trader.publicKey, lpMintKey, lp.TOKEN);
  check("a deposit mints LP shares", shares > 0n);
  p = await pool(l.pool);
  await sendWith(connection, trader, lp.withdrawTx(program, p, trader.publicKey, lp.TOKEN_2022, shares, 1n, 1n));
  check("and a withdrawal burns them", (await tokenBal(trader.publicKey, lpMintKey, lp.TOKEN)) === 0n);
  p = await pool(l.pool);
  check("the creator's launch shares stay locked", p.lockedShares > 0n);
}

console.log("Fees");
{
  const c0 = await lp.fetchConfig(connection, program);
  const bb = p.buybackOwed, tr = p.treasuryOwed;
  await sendWith(connection, keeper, new Transaction().add(lp.sweepIx(program, p, c0)));
  const c1 = await lp.fetchConfig(connection, program);
  p = await pool(l.pool);
  check("Sweep moves the buyback and treasury ledgers out", p.buybackOwed === 0n && p.treasuryOwed === 0n && c1.buybackSwept - c0.buybackSwept === bb && c1.treasurySwept - c0.treasurySwept === tr);
  const owed = p.creatorOwed;
  const before = await solBal(creator.publicKey);
  await sendWith(connection, creator, lp.claimTx(program, p, creator.publicKey));
  const gained = (await solBal(creator.publicKey)) - before;
  p = await pool(l.pool);
  check("the creator claims their fees", p.creatorOwed === 0n && gained > owed - 20_000n && gained <= owed, `${gained} vs ${owed}`);
  check("the vault balances after the sweep and claim", await vaultOk(p));

  // Config's least time between buybacks, on the cluster's clock (the program refuses one sooner); on devnet
  // (an hour) the buyback waits for the next run rather than this one waiting
  const clock = async () => BigInt((await connection.getBlockTime(await connection.getSlot())) ?? 0);
  if (DEVNET && c1.lastBuyback > 0n && (await clock()) < c1.lastBuyback + c1.buybackInterval) {
    console.log(`  (the buyback is skipped: the last was less than ${c1.buybackInterval} s ago)`);
    console.log(`\n${passed} passed, ${failed} failed`);
    process.exit(failed ? 1 : 0);
  }
  while (c1.lastBuyback > 0n && (await clock()) < c1.lastBuyback + c1.buybackInterval) await sleep(2000);
  const leanPool = await pool(c1.leanPool);
  const vault = (await connection.getAccountInfo(c1.buybackVault)).data.readBigUInt64LE(64);
  const spend = vault < c1.maxBuybackSol ? vault : c1.maxBuybackSol;
  const out = lp.swapOut(leanPool.resB, leanPool.resA, spend, leanPool.lpFeeBps);
  const supply0 = BigInt((await connection.getTokenSupply(c1.leanMint)).value.amount);
  await sendWith(connection, keeper, new Transaction().add(lp.buybackIx(program, c1, leanPool, keeper.publicKey, spend, lp.atLeast(out, 100))));
  const supply1 = BigInt((await connection.getTokenSupply(c1.leanMint)).value.amount);
  const c2 = await lp.fetchConfig(connection, program);
  check("the keeper's buyback burns exactly the LEAN it bought", supply0 - supply1 === out && c2.leanBurnt - c1.leanBurnt === out, `${supply0 - supply1} vs ${out}`);
  check("and Config counts the SOL it spent", c2.solSpent - c1.solSpent === spend && c2.buybacks === c1.buybacks + 1n);
}

console.log(`\n${passed} passed, ${failed} failed`);
process.exit(failed ? 1 : 0);
