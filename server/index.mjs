// The launchpad's backend: what the site asks a server for, so that a visitor's browser never holds an RPC
// key and need not read the chain's history itself. It holds no key of its own.
//
//   POST /api/rpc              a JSON-RPC relay to RPC_URL, passing on only what the page needs (and only
//                              transactions that call this program)
//   GET  /api/pools            every pool: its state, its token's name, symbol and image, price, market cap,
//                              progress to graduation, 24 h volume and trade count, refreshed every few seconds
//   GET  /api/pool/<address>   one of them
//   GET  /api/trades?pool=     its latest trades;  GET /api/chart?pool=&interval=  its price as candles
//   GET  /api/stats            the protocol's totals (SOL spent on LEAN, LEAN burnt, treasury, launches,
//                              graduations) and the latest buybacks
//   GET  /api/creator/<wallet> a creator's launches and the fees each owes them
//   POST /api/metadata         a launch's name, symbol, description, image and links: pinned to IPFS through
//                              Pinata (PINATA_JWT), else kept in DATA_DIR and served at /m/<id>.json|<ext>
//   GET  /config.js            the site's settings (program, cluster); and the site itself (web/), built
//   GET  /health
//
// The trades come from the program's own events (sol_log_64 lines) in each of its transactions, indexed as
// they land. LOCAL=1 reads the program and RPC from local/.state/local.json (local/start.sh).

import http from "node:http";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, writeFileSync, renameSync } from "node:fs";
import { dirname, join, extname } from "node:path";
import { fileURLToPath } from "node:url";
import { Connection, PublicKey } from "@solana/web3.js";
import * as lp from "@launchpad/sdk";

const ROOT = join(dirname(fileURLToPath(import.meta.url)), "..");
const LOCAL = process.env.LOCAL === "1" || (!process.env.PROGRAM_ID && existsSync(join(ROOT, "local/.state/local.json")));
const local = LOCAL ? JSON.parse(readFileSync(join(ROOT, "local/.state/local.json"), "utf8")) : {};
const PORT = Number(process.env.PORT || (LOCAL ? 8787 : 8080));
const UPSTREAM = process.env.RPC_URL || process.env.HELIUS_RPC_URL || local.rpc || "https://api.mainnet-beta.solana.com";
const PROGRAM = process.env.PROGRAM_ID || local.program || (() => { console.error("PROGRAM_ID is not set: the program's address"); process.exit(1); })();
const CLUSTER = process.env.CLUSTER || (LOCAL ? "localnet" : "mainnet-beta");
const ORIGINS = (process.env.ALLOWED_ORIGINS || "").split(",").filter(Boolean);
const DATA = process.env.DATA_DIR || (LOCAL ? join(ROOT, "local/.state/data") : "/data");
const SITE = process.env.WEB_DIR || join(ROOT, "web");
const program = new PublicKey(PROGRAM);
const connection = new Connection(UPSTREAM, "confirmed");
mkdirSync(join(DATA, "m"), { recursive: true });

// ------------------------------------------------------------------ the RPC relay

const ALLOWED = new Set([
  "getProgramAccounts", "getMultipleAccounts", "getAccountInfo", "getBalance", "getLatestBlockhash",
  "getMinimumBalanceForRentExemption", "getBlockHeight", "getSignatureStatuses", "sendTransaction",
  "getTokenAccountBalance", "getSlot", "getTokenAccountsByOwner", "getEpochInfo", "getTokenSupply",
  // the site's test key gets its SOL here: on the local validator, and on devnet when the test key is offered
  ...(CLUSTER === "localnet" || (CLUSTER === "devnet" && process.env.DEV_WALLET === "1") ? ["requestAirdrop"] : []),
]);
const PROGRAM_KEY = program.toBuffer();
const PAGE_PROGRAMS = [
  "11111111111111111111111111111111", "ComputeBudget111111111111111111111111111111", lp.TOKEN.toBase58(), lp.TOKEN_2022.toBase58(),
  lp.ATA.toBase58(), "MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr", "Memo1UhkJRfHyvLMcVucJwxXeuD728EqVDDwQDxFMNo",
  "L2TExMFKdjpN9kozasaurPirfHy9P8sbXoAN1qA3S95",
].map((k) => new PublicKey(k).toBuffer());

/** Is this transaction (base64, legacy or v0) one the page builds? Every instruction's program is one the page
 * calls (or a wallet's memo or Lighthouse check), and one of them is this program; or else it has the exact
 * shape of the first transaction of a launch or a pool opening (the accounts), which does not call this program:
 * the compute budget, accounts created for this program's pool and for the token programs' mints, the two
 * mints initialised (and the metadata pointer), and token accounts created. A plain SOL or token transfer is not
 * relayed: this relay spends the site's RPC quota only on the site. */
const SYSTEM_KEY = new PublicKey("11111111111111111111111111111111").toBuffer();
const BUDGET_KEY = new PublicKey("ComputeBudget111111111111111111111111111111").toBuffer();
const TOKEN_KEYS = [lp.TOKEN.toBuffer(), lp.TOKEN_2022.toBuffer()], ATA_KEY = lp.ATA.toBuffer();
const WALLET_KEYS = PAGE_PROGRAMS.slice(5); // the memo programs and Lighthouse, which wallets may add
function pageTransaction(base64) {
  if (typeof base64 !== "string" || base64.length > 1700) return false;
  const b = Buffer.from(base64, "base64");
  let o = 0;
  const len = () => { let n = 0, s = 0, x; do { x = b[o++]; n |= (x & 0x7f) << s; s += 7; } while (x & 0x80 && s < 21); return n; };
  const skip = (size) => { const n = len(); o += size * n; return n; };
  skip(64);
  if (b[o] & 0x80) o++;
  o += 3;
  const keys = len(), at = o;
  o += 32 * keys + 32;
  if (o > b.length) return false;
  const key = (j) => b.subarray(at + 32 * j, at + 32 * j + 32);
  const n = len(), ixs = [];
  for (let i = 0; i < n; i++) {
    if (o >= b.length) return false;
    const k = b[o++];
    if (k >= keys) return false;
    const p = key(k);
    if (!p.equals(PROGRAM_KEY) && !PAGE_PROGRAMS.some((q) => q.equals(p))) return false;
    skip(1);
    const dl = len();
    if (o + dl > b.length) return false;
    ixs.push({ p, d: b.subarray(o, o + dl) });
    o += dl;
  }
  if (n === 0 || o > b.length) return false;
  if (ixs.some((x) => x.p.equals(PROGRAM_KEY))) return true;
  // no instruction of this program: a launch's (or a pool opening's) accounts, and nothing else
  let ownPool = false;
  for (const { p, d } of ixs) {
    if (p.equals(BUDGET_KEY) || WALLET_KEYS.some((q) => q.equals(p))) continue;
    if (p.equals(SYSTEM_KEY)) { // CreateAccount, for this program or a token program
      if (d.length !== 52 || d.readUInt32LE(0) !== 0) return false;
      const owner = d.subarray(20, 52);
      if (owner.equals(PROGRAM_KEY)) { ownPool = true; continue; }
      if (TOKEN_KEYS.some((q) => q.equals(owner))) continue;
      return false;
    }
    if (TOKEN_KEYS.some((q) => q.equals(p))) { // InitializeMint2, or (Token-2022) the metadata pointer's Initialize
      if (d[0] === 20 || (p.equals(TOKEN_KEYS[1]) && d[0] === 39 && d[1] === 0)) continue;
      return false;
    }
    if (p.equals(ATA_KEY) && (d.length === 0 || (d.length === 1 && d[0] === 1))) continue; // a token account, created
    return false;
  }
  return ownPool;
}

/** The client's address, for the rate limits. A proxy's header (X-Real-IP, or the last X-Forwarded-For hop, the
 * one the proxy added) counts only when the request comes from a private or local address, so a client
 * talking to this server directly cannot pick its own. */
function clientIp(req) {
  const peer = String(req.socket.remoteAddress || "").replace(/^::ffff:/, "");
  const proxied = /^(127\.|10\.|192\.168\.|172\.(1[6-9]|2\d|3[01])\.|::1$|f[cd][0-9a-f]{2}:)/i.test(peer);
  const fwd = String(req.headers["x-forwarded-for"] || "").split(",").map((x) => x.trim()).filter(Boolean).pop();
  const ip = String((proxied && (req.headers["x-real-ip"] || fwd)) || peer).trim().replace(/^::ffff:/, "");
  return ip.includes(":") ? ip.split(":").slice(0, 4).join(":") + "::/64" : ip;
}
const recent = new Map();
function tooMany(ip, sending) {
  const now = Date.now();
  let r = recent.get(ip);
  if (!r || now - r.since > 60000) {
    if (r) recent.delete(ip);
    if (recent.size >= 20000) for (const [k, v] of recent) { if (recent.size < 15000 && now - v.since <= 60000) break; recent.delete(k); }
    r = { since: now, all: 0, sent: 0 };
    recent.set(ip, r);
  }
  r.all++;
  if (sending) r.sent++;
  return CLUSTER !== "localnet" && (r.all > 300 || r.sent > 12);
}
const MAX_ANSWER = 4 << 20;
async function upstream(method, params, id = 1, cap = 0) {
  const r = await fetch(UPSTREAM, {
    method: "POST", headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ jsonrpc: "2.0", id, method, params }), signal: AbortSignal.timeout(15000),
  });
  if (!cap) return { status: r.status, body: Buffer.from(await r.arrayBuffer()) };
  const parts = [];
  let size = 0;
  for await (const chunk of r.body) {
    size += chunk.length;
    if (size > cap) { r.body.cancel().catch(() => {}); return { status: 413, body: Buffer.alloc(0) }; }
    parts.push(chunk);
  }
  return { status: r.status, body: Buffer.concat(parts) };
}
async function rpc(body, ip) {
  const fail = (id, message, code = -32601) => ({ status: 200, json: { jsonrpc: "2.0", id: id ?? null, error: { code, message } } });
  if (!body || Array.isArray(body) || typeof body.method !== "string") return fail(null, "one JSON-RPC request at a time");
  const { method, params = [], id } = body;
  if (!ALLOWED.has(method)) return fail(id, `${method} is not passed on here`);
  if (tooMany(ip, method === "sendTransaction")) return { status: 429, json: { jsonrpc: "2.0", id, error: { code: -32005, message: "too many requests: wait a minute" } } };
  if (method === "sendTransaction") {
    if (!(params[1]?.encoding === "base64" && pageTransaction(params[0]))) return fail(id, "only the page's own transactions are sent from here");
    params[1] = { encoding: "base64", skipPreflight: false, preflightCommitment: "confirmed", maxRetries: Math.min(5, Number(params[1].maxRetries) || 0) };
  }
  if (method === "requestAirdrop" && !(Number(params[1]) <= 100e9)) return fail(id, "at most 100 SOL at a time");
  if (method === "getProgramAccounts" && params[0] !== PROGRAM) return fail(id, "only this program's accounts are listed here");
  if (method === "getMultipleAccounts" && !(Array.isArray(params[0]) && params[0].length <= 100)) return fail(id, "at most 100 accounts at a time");
  if (method === "getSignatureStatuses" && !(Array.isArray(params[0]) && params[0].length <= 50)) return fail(id, "at most 50 signatures at a time");
  try {
    const r = await upstream(method, params, id, MAX_ANSWER);
    if (r.status === 413) return fail(id, "the answer is too large to pass on", -32000);
    return { status: r.status, raw: r.body };
  } catch {
    return { status: 502, json: { jsonrpc: "2.0", id, error: { code: -32000, message: "the RPC node did not answer" } } };
  }
}

// ------------------------------------------------------------------ pools and their tokens

const POLL = LOCAL ? 2000 : 8000;
let pools = new Map(); // address → parsed pool
let config = null;
const tokenMeta = new Map(); // mint → { name, symbol, uri, image, description, links } (a launch's metadata never changes)
const metaRetry = new Map(); // mint → when to fetch its URI's JSON again, after a failure
let poolsAt = 0;

/** The JSON a launch's URI points at, when it is ours (DATA_DIR) or on IPFS: never an arbitrary address, so
 * a launch cannot make this server fetch what it likes. */
async function uriJson(uri) {
  const ours = /\/m\/([0-9a-f]{16})\.json$/.exec(uri);
  if (ours && existsSync(join(DATA, "m", ours[1] + ".json"))) return JSON.parse(readFileSync(join(DATA, "m", ours[1] + ".json"), "utf8"));
  const ipfs = /^(?:ipfs:\/\/|https:\/\/(?:gateway\.pinata\.cloud|ipfs\.io)\/ipfs\/)([A-Za-z0-9]{46,64})$/.exec(uri);
  if (!ipfs) return null;
  const r = await fetch(`https://gateway.pinata.cloud/ipfs/${ipfs[1]}`, { signal: AbortSignal.timeout(8000) });
  if (!r.ok) throw new Error(`the IPFS gateway answered ${r.status}`); // busy or down: try again later
  const t = await r.text();
  return t.length < 20000 ? JSON.parse(t) : null;
}
const safeLink = (v) => (typeof v === "string" && /^https:\/\/[^\s"<>]{1,200}$/.test(v) ? v : "");
/** An image this server keeps (DATA_DIR), named by a local address (http or https, any port): served from this
 * origin instead, since a launch's URI never changes and the address it was made under may not be reachable. */
const ownImage = (v) => {
  const m = typeof v === "string" && /^https?:\/\/(?:localhost|127\.0\.0\.1)(?::\d+)?\/m\/([0-9a-f]{16}\.(?:png|jpg|webp|gif))$/.exec(v);
  return m && existsSync(join(DATA, "m", m[1])) ? `/m/${m[1]}` : "";
};
const safeImage = (v) => (typeof v === "string" && /^(https:\/\/[^\s"<>]{1,300}|http:\/\/(localhost|127\.0\.0\.1):\d+\/m\/[0-9a-f]{16}\.(png|jpg|webp|gif))$/.test(v) ? v : "");

async function metaOf(mint) {
  const k = mint.toBase58();
  if (tokenMeta.has(k) && !(metaRetry.get(k) <= Date.now())) return tokenMeta.get(k);
  const acc = await connection.getAccountInfo(mint);
  const m = acc && lp.mintMetadata(acc.data);
  const out = { name: m?.name || "", symbol: m?.symbol || "", uri: m?.uri || "", image: "", description: "", links: {} };
  if (k === local.leanMint) Object.assign(out, { name: out.name || "LEAN (local stand-in)", symbol: out.symbol || "LEAN" });
  let failed = false; // the URI's JSON could not be fetched: keep what the mint says, and try again in a minute
  if (m?.uri) {
    try {
      const j = await uriJson(m.uri);
      if (j) Object.assign(out, { image: ownImage(j.image) || safeImage(j.image), description: String(j.description || "").slice(0, 500),
        links: { website: safeLink(j.website || j.external_url), twitter: safeLink(j.twitter), telegram: safeLink(j.telegram) } });
    } catch { failed = true; }
  }
  if (acc || k === local.leanMint) tokenMeta.set(k, out);
  if (failed) metaRetry.set(k, Date.now() + 60000); else metaRetry.delete(k);
  return out;
}

async function refreshPools() {
  const list = await lp.fetchPools(connection, program);
  const next = new Map();
  for (const p of list) next.set(p.address.toBase58(), p);
  pools = next;
  config = await lp.fetchConfig(connection, program);
  await Promise.all(list.map((p) => metaOf(p.mintA).catch(() => null)));
  poolsAt = Date.now();
}

const str = (v) => (typeof v === "bigint" ? v.toString() : v instanceof PublicKey ? v.toBase58() : v);
const plain = (o) => Object.fromEntries(Object.entries(o).map(([k, v]) => [k, str(v)]));
function poolView(p) {
  const k = p.address.toBase58();
  const meta = tokenMeta.get(p.mintA.toBase58()) || { name: "", symbol: "", image: "", description: "", links: {} };
  const b = book.get(k);
  // the last 24 h, by the hour: the volume of its hours, and the change since the price before the first
  const day = Date.now() / 1000 - 86400;
  const hours = b ? b.hours.filter((c) => c.time + 3600 > day) : [];
  const from = hours[0]?.open;
  return {
    ...plain(p), meta, priceSol: lp.priceSol(p), mcapSol: lp.mcapSol(p), progress: lp.progress(p),
    created: created.get(k) || null, trades: b?.count || 0, lastTrade: b?.trades.at(-1)?.t || null,
    volume24h: hours.reduce((s, c) => s + c.volume, 0),
    change24h: from ? lp.priceSol(p) / from - 1 : null,
    graduatedAt: graduated.get(k) || null,
  };
}

// ------------------------------------------------------------------ the indexer (the program's events)

const INDEX = join(DATA, "index.json");
// Each pool's trades: the latest PER_POOL (the trade list and the short charts), how many it has had, and its
// hourly candles (the hour chart, 24 h volume and change) for the last HOURS; so memory, the index file and the
// work per request stay bounded however long the server runs. Buybacks and claims: the latest KEEP of each.
const PER_POOL = 2000, HOURS = 24 * 180, KEEP = 5000;
let book = new Map(), totalTrades = 0; // pool → { trades, count, hours }
let buybacks = [], created = new Map(), graduated = new Map(), claims = [];
const bookOf = (pool) => { let b = book.get(pool); if (!b) book.set(pool, (b = { trades: [], count: 0, hours: [] })); return b; };
function addTrade(x) {
  const b = bookOf(x.pool);
  // in time order (a transaction read late, on a retry, may be older than the last)
  let i = b.trades.length;
  while (i > 0 && b.trades[i - 1].t > x.t) i--;
  b.trades.splice(i, 0, x);
  if (b.trades.length > PER_POOL) b.trades.splice(0, b.trades.length - PER_POOL);
  b.count++; totalTrades++;
  if (x.price == null) return;
  const time = Math.floor(x.t / 3600) * 3600;
  let j = b.hours.length;
  while (j > 0 && b.hours[j - 1].time > time) j--;
  const c = b.hours[j - 1];
  if (c && c.time === time) {
    c.high = Math.max(c.high, x.price); c.low = Math.min(c.low, x.price); c.volume += x.sol / 1e9;
    if (j === b.hours.length) c.close = x.price;
  } else {
    b.hours.splice(j, 0, { time, open: c ? c.close : x.price, high: x.price, low: x.price, close: x.price, volume: x.sol / 1e9 });
    if (b.hours.length > HOURS) b.hours.splice(0, b.hours.length - HOURS);
  }
}
const capped = (a) => (a.length > KEEP ? a.splice(0, a.length - KEEP) : null);
const GENESIS = await connection.getGenesisHash(); // a reset ledger (same program address) starts a new index
let lastSlot = 0; // the newest slot indexed
let seen = new Set(); // the latest signatures indexed (a page may hold some already seen)
const unread = new Map(); // signature → { slot, tries }: a transaction the RPC could not give yet, asked again each round
try {
  const j = JSON.parse(readFileSync(INDEX, "utf8"));
  if (j.program === PROGRAM && j.genesis === GENESIS) {
    ({ buybacks, claims = [], lastSlot = 0 } = j); created = new Map(j.created); graduated = new Map(j.graduated); seen = new Set(j.seen || []);
    if (j.book) { book = new Map(j.book); totalTrades = j.totalTrades || 0; }
    else for (const x of j.trades || []) addTrade(x); // an index file from before the book
    capped(buybacks); capped(claims);
  }
} catch {}
let dirty = false;
function save() {
  if (!dirty) return;
  writeFileSync(INDEX + ".tmp", JSON.stringify({ program: PROGRAM, genesis: GENESIS, lastSlot, seen: [...seen].slice(-5000), book: [...book], totalTrades, buybacks, claims, created: [...created], graduated: [...graduated] }));
  renameSync(INDEX + ".tmp", INDEX);
  dirty = false;
}
setInterval(save, 15000).unref();

async function indexOnce() {
  // the program's signatures, newest first, back to the last slot indexed (by slot and signature: an RPC
  // node may not find a signature given as `until`)
  const fresh = [];
  let before;
  for (let done = false; !done;) {
    const page = await connection.getSignaturesForAddress(program, { before, limit: 1000 }, "confirmed");
    for (const s of page) {
      if (s.slot < lastSlot || seen.has(s.signature)) { done = true; break; }
      fresh.push(s);
    }
    if (page.length < 1000) break;
    before = page[page.length - 1].signature;
  }
  // with those the RPC could not give before, oldest first
  for (const [signature, u] of unread) if (!fresh.some((s) => s.signature === signature)) fresh.push({ signature, slot: u.slot, err: null });
  if (!fresh.length) return;
  const sigs = fresh.sort((a, b) => a.slot - b.slot);
  for (let i = 0; i < sigs.length; i += 20) {
    const batch = sigs.slice(i, i + 20);
    const txs = await Promise.all(batch.map((s) => s.err ? null :
      connection.getTransaction(s.signature, { commitment: "confirmed", maxSupportedTransactionVersion: 0 }).catch(() => undefined)));
    txs.forEach((tx, j) => {
      const s = batch[j];
      if (s.slot > lastSlot) lastSlot = s.slot;
      // an RPC error, or no transaction yet from a node behind: ask again next round (for about ten minutes)
      if (tx === undefined || (tx === null && !s.err)) {
        const u = unread.get(s.signature) || { slot: s.slot, tries: 0 };
        if (++u.tries < 100) { unread.set(s.signature, u); return; }
        console.warn(`gave up reading ${s.signature}`);
      }
      unread.delete(s.signature);
      if (tx) record(s.signature, tx);
      seen.add(s.signature);
    });
  }
  if (seen.size > 10000) seen = new Set([...seen].slice(-5000));
  dirty = true;
}
function record(sig, tx) {
  const t = tx.blockTime || Math.floor(Date.now() / 1000);
  for (const e of lp.eventsOf(program, tx.transaction.message, tx.meta.logMessages)) {
    const v = e.values.map(Number);
    if (e.kind === "launch") { created.set(e.accounts[2], t); continue; }
    if (e.kind === "graduate") { graduated.set(e.accounts[0], t); continue; }
    if (e.kind === "buyback") { buybacks.push({ t, sig, sol: v[0], lean: v[1] }); capped(buybacks); continue; }
    if (e.kind === "claim") { claims.push({ t, sig, pool: e.accounts[1], creator: e.accounts[0], sol: v[0] }); capped(claims); continue; }
    if (e.kind !== "trade") continue;
    // a curve buy, the creator's buy in Launch, or an AMM swap: [side (1 buy), SOL, tokens, fee]
    const buy = v[0] === 1;
    const pool = e.op === 4 ? e.accounts[2] : e.accounts[1];
    const user = e.accounts[0];
    const sol = v[1], tokens = v[2], fee = v[3];
    const net = buy ? sol - fee : sol; // a buy's SOL is what was paid, a sale's what the reserve paid
    addTrade({ t, sig, pool, user, side: buy ? "buy" : "sell", sol: buy ? sol : sol - fee, tokens, fee,
      price: tokens > 0 ? (net / 1e9) / (tokens / 1e6) : null, venue: e.op === 11 ? "amm" : "curve" });
  }
}

let indexing = false;
async function tick() {
  if (indexing) return;
  indexing = true;
  try { await refreshPools(); } catch (e) { console.error("pools:", e.message); }
  try { await indexOnce(); } catch (e) { console.error("index:", e.message); }
  indexing = false;
}
setInterval(tick, POLL).unref();

function candles(pool, seconds) {
  const b = book.get(pool);
  if (!b) return [];
  if (seconds >= 3600) { // from the hourly candles, which reach further back than the latest trades
    const out = [];
    for (const h of b.hours) {
      const time = Math.floor(h.time / seconds) * seconds, c = out[out.length - 1];
      if (c && c.time === time) { c.high = Math.max(c.high, h.high); c.low = Math.min(c.low, h.low); c.close = h.close; c.volume += h.volume; }
      else out.push({ ...h, time });
    }
    return out;
  }
  const out = [];
  for (const x of b.trades) {
    if (x.price == null) continue;
    const time = Math.floor(x.t / seconds) * seconds;
    const c = out[out.length - 1];
    if (c && c.time === time) { c.high = Math.max(c.high, x.price); c.low = Math.min(c.low, x.price); c.close = x.price; c.volume += x.sol / 1e9; }
    else out.push({ time, open: c ? c.close : x.price, high: x.price, low: x.price, close: x.price, volume: x.sol / 1e9 });
  }
  return out;
}

// ------------------------------------------------------------------ launch metadata

const IMAGES = { "image/png": "png", "image/jpeg": "jpg", "image/webp": "webp", "image/gif": "gif" };
const TYPES = Object.fromEntries(Object.entries(IMAGES).map(([t, e]) => [e, t]));
let vaultBal = "0", vaultAt = 0; // the buyback vault's balance, read at most every 8 s
const posted = new Map(); // address → times of its metadata uploads in the last ten minutes
setInterval(() => { const now = Date.now(); for (const [k, v] of posted) if (!v.some((t) => now - t < 600000)) posted.delete(k); }, 60000).unref();
async function pin(bytes, filename, type) {
  const form = new FormData();
  form.append("file", new Blob([bytes], { type }), filename);
  const r = await fetch("https://api.pinata.cloud/pinning/pinFileToIPFS", {
    method: "POST", headers: { Authorization: `Bearer ${process.env.PINATA_JWT.trim()}` }, body: form, signal: AbortSignal.timeout(30000),
  });
  if (!r.ok) throw new Error(`IPFS upload failed (${r.status})`);
  return `https://gateway.pinata.cloud/ipfs/${(await r.json()).IpfsHash}`;
}
async function storeMetadata(body, base) {
  const text = (v, n) => String(v ?? "").trim().slice(0, n);
  const link = (v) => { const u = text(v, 200); return /^https:\/\/[^\s"<>]+$/.test(u) ? u : ""; };
  const name = text(body.name, 32), symbol = text(body.symbol, 10).replace(/\s/g, "");
  if (!name || !symbol) throw new Error("a name and a symbol are needed");
  if (Buffer.byteLength(name) > 32 || Buffer.byteLength(symbol) > 10) throw new Error("the name is at most 32 bytes, the symbol 10");
  const m = /^data:(image\/(?:png|jpeg|webp|gif));base64,([A-Za-z0-9+/=]+)$/.exec(String(body.image || ""));
  if (!m) throw new Error("an image (png, jpeg, webp or gif) is needed");
  const bytes = Buffer.from(m[2], "base64");
  if (bytes.length > 1_000_000) throw new Error("the image is over 1 MB");
  const ext = IMAGES[m[1]];
  const id = createHash("sha256").update(name).update("\0").update(symbol).update("\0").update(bytes).update(String(Date.now())).digest("hex").slice(0, 16);
  const ipfs = !!process.env.PINATA_JWT?.trim();
  const image = ipfs ? await pin(bytes, `${symbol}.${ext}`, m[1]) : `${base}/m/${id}.${ext}`;
  const website = link(body.website), twitter = link(body.twitter), telegram = link(body.telegram);
  const json = {
    name, symbol, description: text(body.description, 500), image,
    ...(website && { external_url: website, website }), ...(twitter && { twitter }), ...(telegram && { telegram }),
    properties: { files: [{ uri: image, type: m[1] }], category: "image" },
    ...(process.env.SITE_URL && { createdOn: process.env.SITE_URL }),
  };
  if (ipfs) return { uri: await pin(Buffer.from(JSON.stringify(json)), `${symbol}.json`, "application/json"), image };
  writeFileSync(join(DATA, "m", `${id}.${ext}`), bytes);
  writeFileSync(join(DATA, "m", `${id}.json`), JSON.stringify(json));
  return { uri: `${base}/m/${id}.json`, image };
}

// ------------------------------------------------------------------ the server

function cors(req, res) {
  const o = req.headers.origin;
  if (o && (ORIGINS.includes(o) || /^http:\/\/(localhost|127\.0\.0\.1):\d+$/.test(o))) {
    res.setHeader("Access-Control-Allow-Origin", o);
    res.setHeader("Vary", "Origin");
    res.setHeader("Access-Control-Allow-Methods", "GET, POST, OPTIONS");
    res.setHeader("Access-Control-Allow-Headers", "Content-Type, solana-client");
    res.setHeader("Access-Control-Max-Age", "86400");
  }
}
function send(res, status, body, type = "application/json", cache = "no-store") {
  res.writeHead(status, { "Content-Type": type, "Cache-Control": cache, "X-Content-Type-Options": "nosniff" });
  res.end(typeof body === "string" || Buffer.isBuffer(body) ? body : JSON.stringify(body));
}
async function readBody(req, max) {
  let raw = "";
  for await (const chunk of req) { raw += chunk; if (raw.length > max) return null; }
  return raw;
}

const STATIC = { "/": "index.html", "/index.html": "index.html", "/app.js": "app.js", "/theme.js": "theme.js", "/logo.svg": "logo.svg" };
const MIME = { ".html": "text/html; charset=utf-8", ".js": "text/javascript; charset=utf-8", ".svg": "image/svg+xml" };
const siteConfig = () => `window.LAUNCHPAD = ${JSON.stringify({
  program: PROGRAM, api: "", rpc: "/api/rpc", cluster: CLUSTER, leanMint: config?.leanMint.toBase58() || local.leanMint || "",
  source: "https://github.com/gatherdotfan/launchpad", devWallet: CLUSTER === "localnet" || (CLUSTER === "devnet" && process.env.DEV_WALLET === "1"),
})};\n`;
const CSP = "default-src 'self'; script-src 'self'; style-src 'self' 'unsafe-inline' https://fonts.googleapis.com; font-src https://fonts.gstatic.com; img-src 'self' data: https: http://localhost:* http://127.0.0.1:*; connect-src 'self'; object-src 'none'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'";

const server = http.createServer(async (req, res) => {
  cors(req, res);
  if (req.method === "OPTIONS") return send(res, 204, "");
  const url = new URL(req.url, "http://x");
  const path = url.pathname;
  const ip = clientIp(req);
  try {
    if (path === "/health") return send(res, 200, { ok: true, program: PROGRAM, cluster: CLUSTER, pools: pools.size, trades: totalTrades, poolsAt });
    if (path === "/config.js") return send(res, 200, siteConfig(), "text/javascript; charset=utf-8");
    if (path === "/api/pools") return send(res, 200, { at: poolsAt, pools: [...pools.values()].map(poolView) });
    const one = /^\/api\/pool\/([1-9A-HJ-NP-Za-km-z]{32,44})$/.exec(path);
    if (one) { const p = pools.get(one[1]); return p ? send(res, 200, poolView(p)) : send(res, 404, { error: "no such pool" }); }
    if (path === "/api/trades") {
      const pool = String(url.searchParams.get("pool") || "");
      const limit = Math.max(1, Math.min(200, Math.floor(Number(url.searchParams.get("limit"))) || 50));
      return send(res, 200, { pool, trades: (book.get(pool)?.trades || []).slice(-limit).reverse() });
    }
    if (path === "/api/chart") {
      const pool = String(url.searchParams.get("pool") || "");
      const seconds = Math.max(15, Math.min(86400, Number(url.searchParams.get("interval")) || 60));
      return send(res, 200, { pool, interval: seconds, candles: candles(pool, seconds) });
    }
    if (path === "/api/stats") {
      const c = config && plain(config);
      if (config && Date.now() - vaultAt > 8000) {
        vaultAt = Date.now();
        vaultBal = await connection.getTokenAccountBalance(config.buybackVault).then((r) => r.value.amount).catch(() => vaultBal);
      }
      const vault = vaultBal;
      return send(res, 200, { config: c, buybackVault: vault, buybacks: buybacks.slice(-50).reverse(), pools: pools.size, trades: totalTrades });
    }
    const cr = /^\/api\/creator\/([1-9A-HJ-NP-Za-km-z]{32,44})$/.exec(path);
    if (cr) return send(res, 200, { creator: cr[1], pools: [...pools.values()].filter((p) => p.kind === "launch" && p.creator.toBase58() === cr[1]).map(poolView), claims: claims.filter((c) => c.creator === cr[1]).reverse() });
    if (path === "/api/metadata" && req.method === "POST") {
      const now = Date.now(), recentPosts = (posted.get(ip) || []).filter((t) => now - t < 600000);
      if (CLUSTER !== "localnet" && recentPosts.length >= 10) return send(res, 429, { error: "too many launches from here: wait a few minutes" });
      const raw = await readBody(req, 1_500_000);
      if (raw == null) return send(res, 413, { error: "too large" });
      let body = null;
      try { body = JSON.parse(raw); } catch { return send(res, 400, { error: "JSON, please" }); }
      try {
        const proto = LOCAL || /^(localhost|127\.0\.0\.1)(:\d+)?$/.test(req.headers.host || "") ? "http" : "https";
        const out = await storeMetadata(body, process.env.PUBLIC_URL || `${proto}://${req.headers.host}`);
        posted.set(ip, [...recentPosts, now]);
        return send(res, 200, out);
      } catch (e) { return send(res, 400, { error: e.message }); }
    }
    const mm = /^\/m\/([0-9a-f]{16})\.(json|png|jpg|webp|gif)$/.exec(path);
    if (mm) {
      const file = join(DATA, "m", `${mm[1]}.${mm[2]}`);
      if (!existsSync(file)) return send(res, 404, { error: "not found" });
      res.writeHead(200, { "Content-Type": mm[2] === "json" ? "application/json" : TYPES[mm[2]], "Cache-Control": "public, max-age=31536000, immutable", "Access-Control-Allow-Origin": "*", "X-Content-Type-Options": "nosniff" });
      return res.end(readFileSync(file));
    }
    if ((path === "/api/rpc" || path === "/rpc") && req.method === "POST") {
      if (!/^application\/json\b/i.test(req.headers["content-type"] || "")) return send(res, 415, { error: "Content-Type: application/json" });
      const raw = await readBody(req, 20000);
      if (raw == null) return send(res, 413, { error: "too large" });
      let body = null;
      try { body = JSON.parse(raw); } catch {}
      const r = await rpc(body, ip);
      return send(res, r.status, r.raw || r.json);
    }
    if (STATIC[path] && req.method === "GET") {
      const file = join(SITE, STATIC[path]);
      if (!existsSync(file)) return send(res, 404, path === "/app.js" ? "// build the site first: npm run web\n" : "not found", "text/plain");
      res.writeHead(200, { "Content-Type": MIME[extname(file)], "Cache-Control": "no-cache", "X-Content-Type-Options": "nosniff",
        "Content-Security-Policy": CSP, "X-Frame-Options": "DENY", "Referrer-Policy": "no-referrer" });
      return res.end(readFileSync(file));
    }
    send(res, 404, { error: "not found" });
  } catch (e) {
    send(res, 502, { error: String(e.message || e) });
  }
});

await tick();
server.listen(PORT, () => console.log(`launchpad backend on http://localhost:${PORT} (${CLUSTER}), program ${PROGRAM}, ${pools.size} pools, ${totalTrades} trades indexed`));
for (const sig of ["SIGINT", "SIGTERM"]) process.on(sig, () => { save(); process.exit(0); });
