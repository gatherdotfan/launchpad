// Sets the protocol up on a fresh local validator (started by local/start.sh): a LEAN stand-in (Token-2022,
// 6 decimals, a metadata pointer, no freeze authority, as LEAN is), Config, a seeded LEAN/SOL pool, the LEAN
// pool recorded in Config, a small graduation threshold, and SOL for the local wallets. Writes
// local/.state/local.json, which the server, keeper, smoke test and site read.
//
// On devnet (NETWORK=devnet, after program/scripts/deploy.sh): no airdrops, the admin (ADMIN_KEYPAIR, the upgrade
// authority) pays for everything and funds the keeper and team wallets; no test users; Config's buyback interval
// stays at its default (an hour). Settings: RPC_URL, PROGRAM_ID, LAUNCHPAD_STATE (e.g. local/.state-devnet),
// POOL_SOL (the LEAN/SOL pool's SOL, default 50, devnet 1; the buyback cap is 1/200 of it), POOL_LEAN (default 5M),
// GRADUATION_SOL (default 5, devnet 0.5).
import { Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction } from "@solana/web3.js";
import { writeFileSync } from "node:fs";
import * as lp from "@launchpad/sdk";
import { RPC, SOL, airdrop, connect, keyOf, sendWith, statePath } from "./lib.mjs";

const DEVNET = process.env.NETWORK === "devnet";
// the SOL a curve raises before it graduates (its virtual SOL is a third of it, so the curve scales with it): small
// locally and smaller on devnet, where the SOL that graduates stays locked in the AMM
const GRADUATION = BigInt(Math.round(Number(process.env.GRADUATION_SOL || (DEVNET ? 0.5 : 5)) * 1e9));
const POOL_SOL = BigInt(Math.round(Number(process.env.POOL_SOL || (DEVNET ? 1 : 50)) * 1e9));
const POOL_LEAN = BigInt(Math.round(Number(process.env.POOL_LEAN || 5_000_000))) * 1_000_000n;

const connection = connect();
const program = process.env.PROGRAM_ID ? new PublicKey(process.env.PROGRAM_ID) : keyOf("program").publicKey;
const admin = keyOf("admin"), keeper = keyOf("keeper"), treasuryOwner = keyOf("treasury"), team = keyOf("team");
const users = DEVNET ? [] : ["alice", "bob"].map(keyOf);

const step = (s) => console.log("·", s);
if (DEVNET) {
  // the admin pays: the keeper's fees, the team's pool seed and fees, the treasury owner's account
  const fund = [[keeper, 100_000_000n], [team, POOL_SOL + 100_000_000n], [treasuryOwner, 10_000_000n]];
  await sendWith(connection, admin, new Transaction().add(...fund.map(([k, lamports]) =>
    SystemProgram.transfer({ fromPubkey: admin.publicKey, toPubkey: k.publicKey, lamports }))));
  step(`funded the keeper (0.1 SOL), team (${Number(POOL_SOL) / 1e9 + 0.1} SOL) and treasury (0.01 SOL) from the admin`);
} else {
  for (const [k, sol] of [[admin, 1000], [keeper, 10], [team, 500], [treasuryOwner, 1], ...users.map((u) => [u, 200])]) await airdrop(connection, k.publicKey, sol);
  step("airdropped SOL to admin, keeper, team, treasury, alice and bob");
}

// ---- the LEAN stand-in
const leanKey = keyOf("lean-mint");
const lean = leanKey.publicKey;
{
  const rent = await connection.getMinimumBalanceForRentExemption(lp.MINT_SIZE);
  const tx = new Transaction().add(
    SystemProgram.createAccount({ fromPubkey: admin.publicKey, newAccountPubkey: lean, lamports: rent, space: lp.MINT_SIZE, programId: lp.TOKEN_2022 }),
    lp.metadataPointerIx(lean), lp.initMint2Ix(lp.TOKEN_2022, lean, lp.DECIMALS, admin.publicKey),
    lp.createAtaIx(admin.publicKey, team.publicKey, lean, lp.TOKEN_2022),
    new TransactionInstruction({ programId: lp.TOKEN_2022, data: Buffer.concat([Buffer.from([7]), le64(20_000_000n * 1_000_000n)]),
      keys: [{ pubkey: lean, isWritable: true, isSigner: false }, { pubkey: lp.ataOf(team.publicKey, lean, lp.TOKEN_2022), isWritable: true, isSigner: false }, { pubkey: admin.publicKey, isWritable: false, isSigner: true }] }));
  await sendWith(connection, admin, tx, [leanKey]);
}
step(`LEAN stand-in ${lean.toBase58()}: 20M to the team wallet`);

// ---- Config
const [config] = lp.configAddress(program);
const [gauth] = lp.authorityOf(program, config);
const treasury = lp.ataOf(treasuryOwner.publicKey, lp.WSOL);
{
  const rent = await connection.getMinimumBalanceForRentExemption(lp.CONFIG_SIZE);
  const tx = new Transaction().add(
    lp.createAtaIx(admin.publicKey, gauth, lp.WSOL), lp.createAtaIx(admin.publicKey, gauth, lean, lp.TOKEN_2022),
    lp.createAtaIx(admin.publicKey, treasuryOwner.publicKey, lp.WSOL),
    SystemProgram.transfer({ fromPubkey: admin.publicKey, toPubkey: config, lamports: rent }),
    lp.initConfigIx(program, { authority: admin.publicKey, keeper: keeper.publicKey, treasury, leanMint: lean }));
  await sendWith(connection, admin, tx);
  let c = await lp.fetchConfig(connection, program);
  // locally, buybacks as often as the keeper runs them (20 s); Config's default is an hour, kept on devnet. The
  // cap on one buyback is 1/200 of the pool's SOL (0.25 SOL for 50), so one buyback moves its price under 1%.
  const params = { ...c, graduationSol: GRADUATION, buybackInterval: DEVNET ? c.buybackInterval : 20n,
    maxBuybackSol: POOL_SOL / 200n };
  await sendWith(connection, admin, new Transaction().add(lp.updateParamsIx(program, admin.publicKey, params)));
}
step(`Config ${config.toBase58()}: graduation at ${Number(GRADUATION) / 1e9} SOL, buybacks of at most ${Number(POOL_SOL / 200n) / 1e9} SOL`);

// ---- the LEAN/SOL pool: by default 5M LEAN and 50 SOL (0.00001 SOL a LEAN)
let leanPool;
{
  const o = await lp.openPoolTxs(connection, program, team.publicKey, lean, lp.TOKEN_2022, POOL_LEAN, POOL_SOL);
  await sendWith(connection, team, o.setup.tx, o.setup.signers);
  await sendWith(connection, team, o.open.tx, o.open.signers);
  leanPool = o.pool;
  await sendWith(connection, admin, new Transaction().add(lp.setLeanPoolIx(program, admin.publicKey, leanPool)));
}
step(`LEAN/SOL pool ${leanPool.toBase58()} (${Number(POOL_LEAN) / 1e6} LEAN, ${Number(POOL_SOL) / 1e9} SOL), recorded in Config`);

const state = {
  rpc: RPC, program: program.toBase58(), config: config.toBase58(), leanMint: lean.toBase58(), leanPool: leanPool.toBase58(),
  admin: admin.publicKey.toBase58(), keeper: keeper.publicKey.toBase58(), treasury: treasury.toBase58(),
  wallets: Object.fromEntries([["team", team], ...users.map((u, i) => [["alice", "bob"][i], u])].map(([n, k]) => [n, k.publicKey.toBase58()])),
  graduationSol: Number(GRADUATION) / 1e9,
};
writeFileSync(statePath("local.json"), JSON.stringify(state, null, 2));
console.log(`\nThe launchpad is set up on ${RPC}.\n  program  ${state.program}\n  LEAN     ${state.leanMint}\n` +
  `Next: npm run serve (site and API on http://localhost:8787), npm run keeper, npm run smoke.`);

function le64(v) { const b = Buffer.alloc(8); b.writeBigUInt64LE(v); return b; }
