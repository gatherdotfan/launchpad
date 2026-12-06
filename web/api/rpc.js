// The page's way to the chain: the page asks here, and this asks the RPC node named by HELIUS_RPC_URL
// (`vercel env add HELIUS_RPC_URL production`; any mainnet RPC URL will do), whose key so never reaches
// the browser; without one, mainnet's public RPC, which refuses browsers but not servers. Only what the
// page needs is passed on: listing this program's pools, reading accounts (and a wallet's token
// accounts, for its token list), sending a transaction that calls this program and following it, at a
// rate one person at the page needs. It is not an open RPC proxy.
const UPSTREAM = process.env.HELIUS_RPC_URL || process.env.RPC_URL || "https://api.mainnet-beta.solana.com";
const PROGRAM = process.env.PROGRAM_ID || ""; // the launchpad program's address (`vercel env add PROGRAM_ID`)
const ALLOWED = new Set([
  "getProgramAccounts", "getMultipleAccounts", "getAccountInfo", "getBalance", "getLatestBlockhash",
  "getMinimumBalanceForRentExemption", "getBlockHeight", "getSignatureStatuses", "sendTransaction",
  "getTokenAccountBalance", "getSlot", "getTokenAccountsByOwner", "getTokenSupply",
]);
const B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
const key58 = (k) => Buffer.from([...k].reduce((n, c) => n * 58n + BigInt(B58.indexOf(c)), 0n).toString(16).padStart(64, "0"), "hex");
const PROGRAM_KEY = PROGRAM ? key58(PROGRAM) : null;

/** Is this transaction (base64, legacy or v0) one the page builds? Every instruction's program must be one
 * the page calls (or a wallet's memo or Lighthouse check), and one of them this program. A program called is
 * always among a message's own keys, never a lookup table's. */
const PAGE_PROGRAMS = [
  "11111111111111111111111111111111", "ComputeBudget111111111111111111111111111111", "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA", "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb",
  "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL",
  "MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr", "Memo1UhkJRfHyvLMcVucJwxXeuD728EqVDDwQDxFMNo",
  "L2TExMFKdjpN9kozasaurPirfHy9P8sbXoAN1qA3S95",
].map(key58);
function pageTransaction(base64) {
  if (typeof base64 !== "string" || base64.length > 1700) return false;
  const b = Buffer.from(base64, "base64");
  let o = 0;
  const len = () => { let n = 0, s = 0, x; do { x = b[o++]; n |= (x & 0x7f) << s; s += 7; } while (x & 0x80 && s < 21); return n; };
  const skip = (size) => { const n = len(); o += size * n; return n; }; // (not o += …: that reads o before len moves it)
  skip(64); // signatures
  if (b[o] & 0x80) o++; // a versioned message's prefix
  o += 3;
  const keys = len(), at = o;
  o += 32 * keys + 32; // the keys, the blockhash
  if (o > b.length) return false;
  const key = (j) => b.subarray(at + 32 * j, at + 32 * j + 32);
  const n = len();
  for (let i = 0; i < n; i++) {
    if (o >= b.length) return false;
    const k = b[o++];
    if (k >= keys) return false;
    const p = key(k);
    if (!(PROGRAM_KEY && p.equals(PROGRAM_KEY)) && !PAGE_PROGRAMS.some((q) => q.equals(p))) return false;
    skip(1); skip(1); // its accounts, its data
  }
  return n > 0 && o <= b.length; // a launch's first transaction (its accounts) calls only the system and token programs
}

/** Requests in the last minute, by address: at most 240, of which 10 transactions. (Each instance of
 * this function counts its own; a rate rule in Vercel's firewall counts them all.) */
const recent = new Map();
function tooMany(ip, sending) {
  const now = Date.now();
  let r = recent.get(ip);
  if (!r || now - r.since > 60000) {
    if (r) recent.delete(ip);
    if (recent.size >= 10000) for (const [k, v] of recent) { if (recent.size < 7500 && now - v.since <= 60000) break; recent.delete(k); }
    r = { since: now, all: 0, sent: 0 };
    recent.set(ip, r);
  }
  r.all++;
  if (sending) r.sent++;
  return r.all > 240 || r.sent > 10;
}

function refuse(res, id, message) {
  res.status(200).json({ jsonrpc: "2.0", id: id ?? null, error: { code: -32601, message } });
}

export default async function handler(req, res) {
  res.setHeader("Cache-Control", "no-store");
  if (req.method !== "POST") return res.status(405).send("POST JSON-RPC here\n");
  // JSON only: a cross-site page can send text/plain without asking, but not JSON
  if (!/^application\/json\b/i.test(req.headers["content-type"] || "")) return res.status(415).send("Content-Type: application/json\n");
  const body = req.body;
  if (!body || Array.isArray(body) || typeof body.method !== "string") return refuse(res, null, "one JSON-RPC request at a time");
  const { method, params = [], id } = body;
  if (!ALLOWED.has(method)) return refuse(res, id, `${method} is not passed on here`);
  // Vercel's edge sets x-real-ip to the client's address; an IPv6 address counts by its /64
  let ip = String(req.headers["x-real-ip"] || req.socket?.remoteAddress || "");
  if (ip.includes(":")) ip = ip.split(":").slice(0, 4).join(":") + "::/64";
  if (tooMany(ip, method === "sendTransaction")) return res.status(429).json({ jsonrpc: "2.0", id, error: { code: -32005, message: "too many requests: wait a minute" } });
  if (method === "sendTransaction") {
    if (!(params[1]?.encoding === "base64" && pageTransaction(params[0]))) return refuse(res, id, "only the page's own transactions are sent from here");
    params[1] = { encoding: "base64", skipPreflight: false, preflightCommitment: "confirmed", maxRetries: Math.min(5, Number(params[1].maxRetries) || 0) };
  }
  if (method === "getProgramAccounts" && (!PROGRAM || params[0] !== PROGRAM)) return refuse(res, id, "only this program's accounts are listed here");
  if (method === "getMultipleAccounts" && !(Array.isArray(params[0]) && params[0].length <= 100)) return refuse(res, id, "at most 100 accounts at a time");
  if (method === "getSignatureStatuses" && !(Array.isArray(params[0]) && params[0].length <= 50)) return refuse(res, id, "at most 50 signatures at a time");
  try {
    const upstream = await fetch(UPSTREAM, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", id, method, params }),
      signal: AbortSignal.timeout(15000),
    });
    // at most 4 MiB passed on: a larger answer is dropped as it comes
    const parts = [];
    let size = 0;
    for await (const chunk of upstream.body) {
      size += chunk.length;
      if (size > 4 << 20) { upstream.body.cancel().catch(() => {}); return res.status(200).json({ jsonrpc: "2.0", id, error: { code: -32000, message: "the answer is too large to pass on" } }); }
      parts.push(chunk);
    }
    res.status(upstream.status).setHeader("Content-Type", "application/json");
    res.send(Buffer.concat(parts));
  } catch {
    res.status(502).json({ jsonrpc: "2.0", id, error: { code: -32000, message: "the RPC node did not answer" } });
  }
}
