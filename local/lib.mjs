// Shared by the local scripts: the state folder (git-ignored), its keys, and a signer for Node.
import { Connection, Keypair, LAMPORTS_PER_SOL } from "@solana/web3.js";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import * as lp from "@launchpad/sdk";

export const ROOT = join(dirname(fileURLToPath(import.meta.url)), "..");
// LAUNCHPAD_STATE: another state folder (devnet: local/.state-devnet), also git-ignored
export const STATE = process.env.LAUNCHPAD_STATE ? resolve(ROOT, process.env.LAUNCHPAD_STATE) : join(ROOT, "local", ".state");
export const RPC = process.env.RPC_URL || "http://127.0.0.1:8899";

/** A keypair in the state folder, made the first time. Local test keys only: never used anywhere else. The admin
 * may instead be a keypair kept elsewhere (ADMIN_KEYPAIR: on devnet, the deployer, who is the upgrade authority). */
export function keyOf(name) {
  if (name === "admin" && process.env.ADMIN_KEYPAIR)
    return Keypair.fromSecretKey(Uint8Array.from(JSON.parse(readFileSync(process.env.ADMIN_KEYPAIR, "utf8"))));
  mkdirSync(join(STATE, "keys"), { recursive: true, mode: 0o700 });
  const f = join(STATE, "keys", name + ".json");
  if (!existsSync(f)) writeFileSync(f, JSON.stringify([...Keypair.generate().secretKey]), { mode: 0o600 });
  return Keypair.fromSecretKey(Uint8Array.from(JSON.parse(readFileSync(f, "utf8"))));
}
export const statePath = (f) => join(STATE, f);
export const readState = () => JSON.parse(readFileSync(statePath("local.json"), "utf8"));
export const connect = () => new Connection(RPC, "confirmed");

/** Sends `tx`, paid and signed by `payer`, after `signers`. */
export async function sendWith(connection, payer, tx, signers = []) {
  return lp.send(connection, payer.publicKey, tx, signers, async (t) => {
    t.partialSign(payer);
    return connection.sendRawTransaction(t.serialize(), { skipPreflight: false });
  });
}
export async function airdrop(connection, to, sol) {
  const sig = await connection.requestAirdrop(to, Math.round(sol * LAMPORTS_PER_SOL));
  const bh = await connection.getLatestBlockhash();
  await connection.confirmTransaction({ signature: sig, ...bh }, "confirmed");
}
export const SOL = 1_000_000_000n;
export const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
