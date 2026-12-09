// The keeper: the protocol's one automated signer, which can do nothing but what any user could, plus
// BuybackAndBurn (Config's keeper). On a loop it:
//   · graduates any pool whose curve is complete but was not graduated in the buy that completed it
//   · sweeps each pool's buyback and treasury ledgers out (anyone may) once they pass SWEEP_MIN_SOL
//   · every BUYBACK_EVERY seconds, spends at most Config's per-call cap of the buyback vault on LEAN in the
//     LEAN/SOL pool and burns it, refusing a price more than SLIPPAGE_BPS worse than it read a moment before
//
// Settings (env): KEEPER_KEYPAIR (a keypair file; local: local/.state/keys/keeper.json), RPC_URL, PROGRAM_ID,
// INTERVAL (s, 10), BUYBACK_EVERY (s, 60; local 20), SWEEP_MIN_SOL (0.01; local 0), SLIPPAGE_BPS (100).
// `--once` runs one round and exits.

import { Connection, Keypair, PublicKey, Transaction } from "@solana/web3.js";
import { existsSync, readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import * as lp from "@launchpad/sdk";

const ROOT = join(dirname(fileURLToPath(import.meta.url)), "..");
const localFile = join(ROOT, "local/.state/local.json");
const LOCAL = !process.env.PROGRAM_ID && existsSync(localFile);
const local = LOCAL ? JSON.parse(readFileSync(localFile, "utf8")) : {};
const RPC = process.env.RPC_URL || local.rpc || "http://127.0.0.1:8899";
const PROGRAM = new PublicKey(process.env.PROGRAM_ID || local.program);
const KEYFILE = process.env.KEEPER_KEYPAIR || (LOCAL ? join(ROOT, "local/.state/keys/keeper.json") : null);
if (!KEYFILE) { console.error("KEEPER_KEYPAIR is not set"); process.exit(1); }
const keeper = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(readFileSync(KEYFILE, "utf8"))));
const INTERVAL = Number(process.env.INTERVAL || 10) * 1000;
const BUYBACK_EVERY = Number(process.env.BUYBACK_EVERY || (LOCAL ? 20 : 60)) * 1000;
const SWEEP_MIN = BigInt(Math.round(Number(process.env.SWEEP_MIN_SOL ?? (LOCAL ? 0 : 0.01)) * 1e9));
const SLIPPAGE = BigInt(process.env.SLIPPAGE_BPS || 100);
const connection = new Connection(RPC, "confirmed");
const log = (...a) => console.log(new Date().toISOString().slice(11, 19), ...a);

async function sendTx(tx) {
  return lp.send(connection, keeper.publicKey, tx, [], async (t) => { t.sign(keeper); return connection.sendRawTransaction(t.serialize()); });
}

let lastBuyback = 0;
async function round() {
  const config = await lp.fetchConfig(connection, PROGRAM);
  if (!config) { log("no Config yet"); return; }
  if (!config.keeper.equals(keeper.publicKey)) log(`warning: Config's keeper is ${config.keeper.toBase58()}, not this key: buybacks will be refused`);
  const pools = await lp.fetchPools(connection, PROGRAM);

  for (const p of pools.filter((p) => p.phase === "complete")) {
    try { log("graduate", p.address.toBase58(), await sendTx(new Transaction().add(lp.graduateIx(PROGRAM, p.address)))); }
    catch (e) { log("graduate failed", p.address.toBase58(), e.message); }
  }
  for (const p of pools) {
    const owed = p.buybackOwed + p.treasuryOwed;
    if (owed === 0n || owed < SWEEP_MIN) continue;
    try {
      const sig = await sendTx(new Transaction().add(...lp.budget(60_000), lp.sweepIx(PROGRAM, p, config)));
      log(`sweep ${p.address.toBase58().slice(0, 8)}: ${fmt(p.buybackOwed)} SOL to buyback, ${fmt(p.treasuryOwed)} SOL to treasury`, sig);
    } catch (e) { log("sweep failed", p.address.toBase58(), e.message); }
  }

  if (Date.now() - lastBuyback < BUYBACK_EVERY) return;
  if (config.leanPool.equals(PublicKey.default)) { log("no LEAN pool in Config yet: no buyback"); return; }
  // Config's least time between buybacks (the program refuses one sooner), on the cluster's clock
  if (config.lastBuyback > 0n) {
    const now = BigInt((await connection.getBlockTime(await connection.getSlot())) ?? 0);
    if (now < config.lastBuyback + config.buybackInterval) return;
  }
  const vault = (await connection.getTokenAccountBalance(config.buybackVault)).value;
  const held = BigInt(vault.amount);
  if (held === 0n) return;
  const leanPool = await lp.fetchPool(connection, config.leanPool);
  const spend = held < config.maxBuybackSol ? held : config.maxBuybackSol;
  const out = lp.swapOut(leanPool.resB, leanPool.resA, spend, leanPool.lpFeeBps);
  const minOut = lp.atLeast(out, SLIPPAGE);
  if (minOut === 0n) { log("buyback too small to buy any LEAN"); return; }
  try {
    const sig = await sendTx(new Transaction().add(...lp.budget(120_000), lp.buybackIx(PROGRAM, config, leanPool, keeper.publicKey, spend, minOut)));
    lastBuyback = Date.now();
    log(`buyback: ${fmt(spend)} SOL for about ${fmt(out, 6)} LEAN, burnt`, sig);
  } catch (e) { log("buyback failed", e.message); }
}
const fmt = (v, d = 9) => (Number(v) / 10 ** d).toLocaleString("en-US", { maximumFractionDigits: 6 });

log(`keeper ${keeper.publicKey.toBase58()} on ${RPC}, program ${PROGRAM.toBase58()}`);
if (process.argv.includes("--once")) { await round(); process.exit(0); }
for (;;) {
  try { await round(); } catch (e) { log("round failed:", e.message); }
  await new Promise((r) => setTimeout(r, INTERVAL));
}
