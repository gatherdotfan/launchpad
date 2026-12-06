// Sets the protocol up on a fresh local validator (started by local/start.sh): a LEAN stand-in (Token-2022,
// 6 decimals, a metadata pointer, no freeze authority, as LEAN is), Config, a seeded LEAN/SOL pool, the LEAN
// pool recorded in Config, a small graduation threshold, and SOL for the local wallets. Writes
// local/.state/local.json, which the server, keeper, smoke test and site read.
import { Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction } from "@solana/web3.js";
import { writeFileSync } from "node:fs";
import * as lp from "@launchpad/sdk";
import { RPC, SOL, airdrop, connect, keyOf, sendWith, statePath } from "./lib.mjs";

const GRADUATION = BigInt(Math.round(Number(process.env.GRADUATION_SOL || 5) * 1e9));
const connection = connect();
const program = keyOf("program").publicKey;
const admin = keyOf("admin"), keeper = keyOf("keeper"), treasuryOwner = keyOf("treasury"), team = keyOf("team");
const users = ["alice", "bob"].map(keyOf);

const step = (s) => console.log("·", s);
for (const [k, sol] of [[admin, 1000], [keeper, 10], [team, 500], [treasuryOwner, 1], ...users.map((u) => [u, 200])]) await airdrop(connection, k.publicKey, sol);
step("airdropped SOL to admin, keeper, team, treasury, alice and bob");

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
  const params = { ...c, graduationSol: GRADUATION };
  await sendWith(connection, admin, new Transaction().add(lp.updateParamsIx(program, admin.publicKey, params)));
}
step(`Config ${config.toBase58()}: graduation at ${Number(GRADUATION) / 1e9} SOL`);

// ---- the LEAN/SOL pool: 5M LEAN and 50 SOL (0.00001 SOL a LEAN)
let leanPool;
{
  const o = await lp.openPoolTxs(connection, program, team.publicKey, lean, lp.TOKEN_2022, 5_000_000n * 1_000_000n, 50n * SOL);
  await sendWith(connection, team, o.setup.tx, o.setup.signers);
  await sendWith(connection, team, o.open.tx, o.open.signers);
  leanPool = o.pool;
  await sendWith(connection, admin, new Transaction().add(lp.setLeanPoolIx(program, admin.publicKey, leanPool)));
}
step(`LEAN/SOL pool ${leanPool.toBase58()}, recorded in Config`);

const state = {
  rpc: RPC, program: program.toBase58(), config: config.toBase58(), leanMint: lean.toBase58(), leanPool: leanPool.toBase58(),
  admin: admin.publicKey.toBase58(), keeper: keeper.publicKey.toBase58(), treasury: treasury.toBase58(),
  wallets: Object.fromEntries([["team", team], ["alice", users[0]], ["bob", users[1]]].map(([n, k]) => [n, k.publicKey.toBase58()])),
  graduationSol: Number(GRADUATION) / 1e9,
};
writeFileSync(statePath("local.json"), JSON.stringify(state, null, 2));
console.log(`\nThe local launchpad is up (${RPC}).\n  program  ${state.program}\n  LEAN     ${state.leanMint}\n` +
  `Next: npm run serve (site and API on http://localhost:8787), npm run keeper, npm run smoke.`);

function le64(v) { const b = Buffer.alloc(8); b.writeBigUInt64LE(v); return b; }
