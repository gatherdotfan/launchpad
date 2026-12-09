// The launchpad's site: coins from the backend (server/), every quote with the program's own arithmetic
// (sdk/launchpad.js), every transaction built here and handed to the user's wallet to sign. No key is held
// here, except on a local validator, where a test key kept in this browser may stand in for a wallet.

import { Buffer } from "buffer";
import { Connection, Keypair, PublicKey, Transaction } from "@solana/web3.js";
import { getWallets } from "@wallet-standard/app";
import * as lp from "@launchpad/sdk";

globalThis.Buffer = globalThis.Buffer || Buffer;
const cfg = window.LAUNCHPAD || {};
const $ = (id) => document.getElementById(id);
const esc = (s) => String(s ?? "").replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
const store = { get: (k, d) => { try { return localStorage.getItem(k) ?? d; } catch { return d; } }, set: (k, v) => { try { localStorage.setItem(k, v); } catch {} }, del: (k) => { try { localStorage.removeItem(k); } catch {} } };

const API = (cfg.api || "").replace(/\/$/, "");
const absolute = (u) => (u.startsWith("/") ? location.origin + u : u);
const connection = new Connection(API ? API + "/api/rpc" : absolute(cfg.rpc || "/api/rpc"), "confirmed");
const program = cfg.program ? new PublicKey(cfg.program) : null;
const LOCALNET = cfg.cluster === "localnet";
const chain = cfg.cluster === "devnet" ? "solana:devnet" : LOCALNET ? "solana:localnet" : "solana:mainnet";
const explorer = (kind, id) => LOCALNET ? `https://explorer.solana.com/${kind}/${id}?cluster=custom&customUrl=${encodeURIComponent("http://127.0.0.1:8899")}`
  : `https://solscan.io/${kind}/${id}${cfg.cluster === "devnet" ? "?cluster=devnet" : ""}`;
const api = async (path, opts) => { const r = await fetch(API + path, opts); const j = await r.json(); if (!r.ok) throw new Error(j.error || r.statusText); return j; };
const settings = { slip: Number(store.get("lp.slip", 100)), prio: Number(store.get("lp.prio", LOCALNET ? 0 : 20000)) };

// ------------------------------------------------------------------ amounts

const SOL = 1_000_000_000n;
function parseUnits(text, decimals) {
  // a lone comma is a decimal point (1,5 = 1.5); a comma with a point, or two, is ambiguous: refused
  let t = String(text).trim();
  if (t.includes(",")) { if (t.includes(".") || t.indexOf(",") !== t.lastIndexOf(",")) return null; t = t.replace(",", "."); }
  if (!/^\d*\.?\d*$/.test(t) || t === "" || t === ".") return null;
  const [w, f = ""] = t.split(".");
  if (f.length > decimals) return null;
  return BigInt(w || "0") * 10n ** BigInt(decimals) + BigInt((f + "0".repeat(decimals)).slice(0, decimals) || "0");
}
function fmt(units, decimals, digits = 4) {
  if (units == null) return "–";
  units = BigInt(units);
  const u = units < 0n ? -units : units, base = 10n ** BigInt(decimals), whole = u / base;
  const d = whole >= 1000n ? Math.min(digits, 2) : whole >= 1n ? digits : decimals;
  let frac = (u % base).toString().padStart(decimals, "0").slice(0, d);
  if (whole === 0n) { const lead = frac.match(/^0*/)[0].length; frac = frac.slice(0, lead + digits); }
  frac = frac.replace(/0+$/, "");
  return (units < 0n ? "-" : "") + whole.toLocaleString("en-US") + (frac ? "." + frac : "");
}
/** Every digit, for an input field (Max must sell all, not all but the dust). */
const plain = (units, decimals) => {
  const u = BigInt(units), base = 10n ** BigInt(decimals), f = (u % base).toString().padStart(decimals, "0").replace(/0+$/, "");
  return (u / base).toString() + (f ? "." + f : "");
};
const sol = (l, d = 4) => fmt(l, 9, d);
const tok = (u, d = 2) => fmt(u, 6, d);
/** A small price, the zeros after the point counted: 0.0₇5035 is 0.000000050 35. */
function price(x) {
  if (!isFinite(x) || x <= 0) return "–";
  if (x >= 0.001) return x.toPrecision(4);
  const zeros = Math.floor(-Math.log10(x));
  const sub = String(zeros).split("").map((c) => "₀₁₂₃₄₅₆₇₈₉"[c]).join("");
  return "0.0" + sub + Math.round(x * 10 ** (zeros + 4)).toString().slice(0, 4);
}
const compact = (x) => !isFinite(x) ? "–" : x >= 1e6 ? (x / 1e6).toFixed(2) + "M" : x >= 1e3 ? (x / 1e3).toFixed(1) + "K" : x >= 1 ? x.toFixed(2) : x.toPrecision(3);
const short = (k) => { const s = String(k); return s.slice(0, 4) + "…" + s.slice(-4); };
const ago = (t) => { if (!t) return ""; const s = Math.max(0, Date.now() / 1000 - t); return s < 60 ? `${Math.floor(s)}s ago` : s < 3600 ? `${Math.floor(s / 60)}m ago` : s < 86400 ? `${Math.floor(s / 3600)}h ago` : `${Math.floor(s / 86400)}d ago`; };
const pct = (bps) => `${(Number(bps) / 100).toLocaleString("en-US", { maximumFractionDigits: 2 })}%`;

/** A pool as the backend gives it (strings), back to the SDK's shape (keys and BigInts). */
const KEYS = ["address", "mintA", "mintB", "vaultA", "vaultB", "lpMint", "auth", "creator"];
const BIGS = ["resA", "resB", "shares", "virtA", "virtB", "lpFeeBps", "curveFeeBps", "curveCreatorBps", "snipeStartBps", "snipeSlots", "ammLpBps", "ammProtocolBps", "ammCreatorBps",
  "launchSlot", "graduationSol", "lockedShares", "creatorOwed", "buybackOwed", "treasuryOwed", "volume", "fees", "creatorPaid", "toBuyback", "toTreasury"];
function asPool(p) {
  const o = { ...p };
  for (const k of KEYS) o[k] = new PublicKey(p[k]);
  for (const k of BIGS) o[k] = BigInt(p[k]);
  return o;
}

// ------------------------------------------------------------------ the wallet

let wallet = null, account = null, devKey = null, user = null;
const wallets = getWallets();
const usable = () => wallets.get().filter((w) => w.chains?.some((c) => c.startsWith("solana:")) && w.features["standard:connect"] && w.features["solana:signTransaction"]);

function showWallets() {
  const list = $("walletList"); list.innerHTML = "";
  const ws = usable();
  $("noWallet").hidden = ws.length > 0 || cfg.devWallet;
  $("devWallet").hidden = !cfg.devWallet;
  for (const w of ws) {
    const b = document.createElement("button");
    b.className = "w"; b.type = "button";
    b.innerHTML = `<img alt="" src="${esc(w.icon)}"><span></span>`;
    b.querySelector("span").textContent = w.name;
    b.onclick = async () => {
      try {
        await connectWallet(w, false);
        $("walletDialog").close();
      } catch (e) { toast("Couldn't connect", e.message || String(e), "bad"); }
    };
    list.append(b);
  }
}
/** Connects `w` (silently: only if the wallet already trusts this site, with no prompt) and remembers it, so a
 * reload or a new visit reconnects without asking again. Follows the wallet's account changes. */
let unfollow = null;
async function connectWallet(w, silent) {
  const r = await w.features["standard:connect"].connect(silent ? { silent: true } : undefined);
  const acc = (r?.accounts || w.accounts)[0];
  if (!acc) { if (silent) return false; throw new Error("the wallet gave no account"); }
  setAccount(w, acc);
  store.set("lp.wallet", w.name);
  unfollow?.();
  unfollow = w.features["standard:events"]?.on("change", ({ accounts }) => {
    if (wallet !== w || !accounts) return;
    if (accounts.length) { if (accounts[0].address !== account?.address) setAccount(w, accounts[0]); }
    else { wallet = account = user = null; onWallet(); } // the wallet disconnected this site
  }) ?? null;
  return true;
}
function setAccount(w, acc) {
  wallet = w; account = acc; devKey = null; user = new PublicKey(acc.address);
  onWallet();
}
/** The wallet used last, reconnected without a prompt as soon as it shows up (extensions register late). */
let resumed = false;
async function resumeWallet() {
  const name = store.get("lp.wallet", "");
  if (resumed || !name || user) return;
  const w = usable().find((x) => x.name === name);
  if (!w) return;
  resumed = true;
  try { await connectWallet(w, true); } catch {}
}
wallets.on("register", () => { showWallets(); resumeWallet(); });
const askWallet = () => { showWallets(); $("walletDialog").showModal(); };

function useDevKey() {
  let s = store.get("lp.devkey", "");
  if (!s) { s = Buffer.from(Keypair.generate().secretKey).toString("base64"); store.set("lp.devkey", s); }
  devKey = Keypair.fromSecretKey(Buffer.from(s, "base64"));
  wallet = null; account = null; user = devKey.publicKey;
  store.set("lp.usedev", "1");
  onWallet();
}
$("devUse").onclick = async () => {
  useDevKey();
  $("walletDialog").close();
  if ((await connection.getBalance(user)) < 0.5e9) await airdrop();
};
async function airdrop() {
  // the local validator gives 10; devnet's faucet allows less, and refuses when asked too often
  const n = LOCALNET ? 10 : 1;
  const t = toast("Airdrop", `Asking ${LOCALNET ? "the local validator" : "the devnet faucet"} for ${n} test SOL`, "busy", null, true);
  try {
    const sig = await connection.requestAirdrop(user, n * 1e9);
    await lp.confirm(connection, sig);
    t.remove(); toast(`${n} test SOL arrived`, "", "ok");
  } catch (e) { t.remove(); toast("Airdrop failed", e.message, "bad"); }
  refreshBalance();
}

function onWallet() {
  const c = $("connect");
  c.classList.toggle("on", !!user);
  c.innerHTML = user ? `<span class="dot"></span>${short(user.toBase58())}${devKey ? " (test)" : ""}` : "Connect";
  c.title = user ? "Disconnect" : "";
  $("devTools").hidden = !devKey;
  if (devKey) $("devAddr").textContent = user.toBase58();
  refreshBalance();
  route();
}
$("connect").onclick = async () => {
  if (!user) return askWallet();
  if (!confirm(`Disconnect ${short(user.toBase58())}?`)) return;
  const w = wallet;
  unfollow?.(); unfollow = null;
  wallet = account = devKey = user = null;
  store.del("lp.usedev"); store.del("lp.wallet");
  onWallet();
  try { await w?.features["standard:disconnect"]?.disconnect(); } catch {}
};

/** Signs and sends `tx` (the wallet first, then the extra signers: a wallet may add an instruction of its own
 * before signing, which the extra signers must sign too), then waits for it. */
async function sendTx(tx, extra = [], onSent) {
  const { blockhash, lastValidBlockHeight } = await connection.getLatestBlockhash("confirmed");
  tx.recentBlockhash = blockhash;
  tx.feePayer = user;
  let raw;
  if (devKey) {
    tx.sign(devKey, ...extra);
    raw = tx.serialize();
  } else {
    const bytes = tx.serialize({ requireAllSignatures: false, verifySignatures: false });
    const [out] = await wallet.features["solana:signTransaction"].signTransaction({ transaction: bytes, account, chain });
    const signed = Transaction.from(out.signedTransaction);
    if (extra.length) signed.partialSign(...extra);
    raw = signed.serialize();
  }
  const sent = Transaction.from(raw);
  const ours = (i) => !!sent.instructions[i]?.programId.equals(program);
  let sig;
  try { sig = await connection.sendRawTransaction(raw, { maxRetries: 5 }); }
  catch (e) { throw new Error(lp.explain(String(e?.message || e), ours)); } // refused in simulation: never sent
  onSent?.(sig);
  await lp.confirm(connection, sig, lastValidBlockHeight, ours);
  return sig;
}

// ------------------------------------------------------------------ toasts, and one action at a time

function toast(title, text = "", kind = "", link = null, keep = false) {
  const t = document.createElement("div");
  t.className = `toast ${kind}`;
  t.innerHTML = `<b></b><span></span>`;
  t.querySelector("b").innerHTML = (kind === "busy" ? `<span class="spin"></span>` : "") + esc(title);
  t.querySelector("span").textContent = text;
  if (link) { const a = document.createElement("a"); a.href = link; a.target = "_blank"; a.rel = "noopener"; a.textContent = "View the transaction ↗"; t.append(a); }
  t.onclick = (e) => { if (e.target.tagName !== "A" && kind !== "busy") t.remove(); };
  $("toasts").append(t);
  if (!keep) setTimeout(() => t.remove(), kind === "bad" ? 12000 : 7000);
  return t;
}
const said = (e) => { const m = String(e?.message || e); return /reject|denied|cancel/i.test(m) ? "You cancelled it in your wallet." : lp.explain(m); };

/** Runs `steps` (each: a label and a function that sends one transaction), with the button busy, one action
 * at a time: while it runs, the periodic refresh leaves every action button disabled (`acting`). `touched`: the
 * pools it changes, read again from the chain after it so the next quote does not use the state before it. */
async function run(button, steps, after, touched = view === "token" && current ? [current] : []) {
  if (!user) { askWallet(); return false; }
  if (acting) return false;
  acting = true;
  const was = button.textContent;
  button.disabled = true;
  let ok = false;
  try {
    for (const [label, fn] of steps) {
      button.textContent = devKey ? "Sending…" : "Confirm in your wallet…";
      const busy = toast(label, devKey ? "Sending" : "Waiting for your wallet to sign", "busy", null, true);
      let sent = null;
      try {
        const sig = await fn((s) => { sent = s; button.textContent = "Confirming…"; busy.querySelector("span").textContent = "Sent. Waiting for the network to confirm"; });
        busy.remove();
        toast(`${label}: done`, "", "ok", sig ? explorer("tx", sig) : null);
        ok = true;
      } catch (e) {
        busy.remove();
        // sent, but the network did not say how it went: it may still land, so no retry without a look
        if (sent && e?.unknown) toast(`${label}: not confirmed yet`, "The network didn't answer in time. Check the transaction before you try again.", "bad", explorer("tx", sent), true);
        else toast(`${label} didn't go through`, said(e), "bad");
        ok = false;
        break;
      }
    }
    if (ok) await freshen(touched);
  } finally {
    acting = false;
    button.textContent = was;
    button.disabled = false;
  }
  if (ok && after) await after();
  await refreshAll();
  return ok;
}
/** Reads `addresses` (pools) from the chain, to stand in for the backend's copy until it has caught up. */
async function freshen(addresses) {
  await Promise.all(addresses.map(async (a) => {
    const p = await lp.fetchPool(connection, new PublicKey(a)).catch(() => null);
    if (p) fresh.set(a, { p, at: Date.now() });
  }));
}

// ------------------------------------------------------------------ state

let launching = false;    // one launch at a time: a second click while the metadata uploads would launch a second coin
let acting = false;       // a transaction is being signed or confirmed (run): no other action starts meanwhile
const fresh = new Map();  // pool → { p: the chain's state after this page's action, at }: until the backend has it
let pools = [];           // from the backend, as the SDK's pools (plus the backend's fields)
let config = null;        // Config, from the chain
let stats = null;
let balance = 0n;         // the user's SOL, in lamports
let slot = 0;

async function refreshPools() {
  try {
    const r = await api("/api/pools");
    pools = r.pools.map(asPool);
    for (const p of pools) {
      const a = p.address.toBase58(), f = fresh.get(a);
      if (!f) continue;
      if (r.at > f.at + 2000) fresh.delete(a); // the backend read the pool after our action
      else Object.assign(p, f.p);
    }
  } catch (e) { console.warn(e); }
}
async function refreshConfig() {
  try { config = await lp.fetchConfig(connection, program); } catch (e) { console.warn(e); }
}
async function refreshBalance() {
  balance = user ? BigInt(await connection.getBalance(user).catch(() => 0)) : 0n;
  if ($("lBal")) $("lBal").textContent = user ? sol(balance) : "–";
}
let configAt = 0;
async function refreshAll() {
  // Config: again when it failed, and every minute (the admin may change the parameters)
  const cfgNow = !config || Date.now() - configAt > 60_000 ? refreshConfig().then(() => { if (config) configAt = Date.now(); }) : null;
  await Promise.all([refreshPools(), refreshBalance(), connection.getSlot().then((s) => (slot = s)).catch(() => {}), cfgNow]);
  render();
}
const poolAt = (k) => pools.find((p) => p.address.toBase58() === k);
async function tokenBalance(owner, mint, prog = lp.TOKEN_2022) {
  const a = await connection.getAccountInfo(lp.ataOf(owner, mint, prog)).catch(() => null);
  return a ? a.data.readBigUInt64LE(64) : 0n;
}

// ------------------------------------------------------------------ routes

let view = "home", current = null;
function route() {
  const h = location.hash.replace(/^#\/?/, "");
  const t = /^t\/([1-9A-HJ-NP-Za-km-z]{32,44})$/.exec(h);
  view = t ? "token" : ["launch", "burn", "me"].includes(h) ? h : "home";
  if (t && current !== t[1]) { current = t[1]; tokenState.reset(); }
  for (const v of ["home", "launch", "token", "burn", "me"]) $("view-" + v).hidden = v !== view;
  for (const a of document.querySelectorAll(".tabs a")) a.toggleAttribute("aria-current", a.dataset.view === view);
  render();
  if (view === "token") loadToken();
  if (view === "burn" || view === "home") loadStats();
}
addEventListener("hashchange", () => { route(); scrollTo({ top: 0 }); });

function render() {
  if (view === "home") renderFeed();
  if (view === "launch") renderLaunch();
  if (view === "token") renderToken();
  if (view === "me") renderMe();
}

// ------------------------------------------------------------------ coins

let sort = "new";
for (const b of document.querySelectorAll("[data-sort]")) b.onclick = () => {
  sort = b.dataset.sort;
  for (const x of document.querySelectorAll("[data-sort]")) x.setAttribute("aria-pressed", String(x === b));
  renderFeed();
};
$("feedSearch").oninput = () => renderFeed();

const avatar = (m, cls = "") => m.image ? `<img alt="" src="${esc(m.image)}" class="${cls}" referrerpolicy="no-referrer">` : `<span class="ph ${cls}">${esc((m.symbol || "?").slice(0, 1))}</span>`;
function renderFeed() {
  const q = $("feedSearch").value.trim().toLowerCase();
  let list = pools.filter((p) => p.kind === "launch");
  if (q) list = list.filter((p) => [p.meta.name, p.meta.symbol, p.mintA.toBase58(), p.address.toBase58()].some((s) => s.toLowerCase().includes(q)));
  if (sort === "graduated") list = list.filter((p) => p.phase === "amm");
  const by = { new: (p) => p.created || 0, active: (p) => p.lastTrade || 0, mcap: (p) => p.mcapSol, graduated: (p) => p.graduatedAt || 0 }[sort];
  list.sort((a, b) => by(b) - by(a));
  $("hCoins").textContent = pools.filter((p) => p.kind === "launch").length;
  $("feed").innerHTML = list.length ? list.map((p) => `
    <a class="lcard" href="#/t/${p.address.toBase58()}" style="text-decoration:none">
      <div class="top">${avatar(p.meta)}<div class="nm"><b>${esc(p.meta.name || short(p.mintA))}</b><small>$${esc(p.meta.symbol)} · ${ago(p.created)}</small></div></div>
      <div class="row3"><span>market cap</span><b>${compact(p.mcapSol)} SOL</b></div>
      ${p.phase === "curve" ? `<div class="prog" title="${(p.progress * 100).toFixed(1)}% to graduation"><span style="width:${(p.progress * 100).toFixed(1)}%"></span></div>
        <div class="row3"><span>${(p.progress * 100).toFixed(1)}% of ${sol(p.graduationSol, 2)} SOL</span><span>${p.trades} trades</span></div>`
      : `<div class="row3"><span class="phase amm">graduated</span><span>${p.trades} trades</span></div>`}
    </a>`).join("") : `<div class="empty-state">${q ? "No coin matches." : "No coins yet: launch the first."}</div>`;
}

async function loadStats() {
  try { stats = await api("/api/stats"); } catch { return; }
  const c = stats.config;
  if (!c) return;
  const burnt = tok(c.leanBurnt, 0), spent = sol(c.solSpent, 3);
  $("hBurnt").textContent = burnt; $("hSpent").textContent = spent;
  $("bBurnt").textContent = burnt; $("bSpent").textContent = spent; $("bCount").textContent = c.buybacks;
  $("bVault").textContent = sol(stats.buybackVault, 4) + " SOL";
  $("bTreasury").textContent = sol(c.treasurySwept, 3) + " SOL"; $("bCreators").textContent = sol(c.creatorPaid, 3) + " SOL";
  $("bRows").innerHTML = stats.buybacks.length ? stats.buybacks.map((b) => `<tr><td>${ago(b.t)}</td><td class="r">${sol(b.sol)}</td><td class="r">${tok(b.lean)}</td><td><a href="${explorer("tx", b.sig)}" target="_blank" rel="noopener">${short(b.sig)}</a></td></tr>`).join("")
    : `<tr><td colspan="4" style="color:var(--ink-3)">No buyback yet. The keeper buys LEAN once fees reach the vault.</td></tr>`;
}

// ------------------------------------------------------------------ launch

let image = null; // a data URL
$("lImage").onchange = () => {
  const f = $("lImage").files[0];
  if (!f) return;
  if (f.size > 1_000_000) { toast("That image is over 1 MB", "", "bad"); return; }
  const r = new FileReader();
  r.onload = () => { image = r.result; $("dropImg").outerHTML = `<img id="dropImg" alt="" src="${esc(image)}">`; renderLaunch(); };
  r.readAsDataURL(f);
};
for (const id of ["lName", "lSymbol", "lDev"]) $(id).oninput = () => renderLaunch();
$("lDevMax").onclick = () => { if (config) { $("lDev").value = plain(lp.maxDevBuy(config), 9); renderLaunch(); } };

function launchProblems() {
  const name = $("lName").value.trim(), symbol = $("lSymbol").value.trim();
  const out = [];
  if (!name) out.push("A name");
  else if (new TextEncoder().encode(name).length > 32) out.push("A name of at most 32 bytes");
  if (!symbol) out.push("A symbol");
  else if (/\s/.test(symbol) || new TextEncoder().encode(symbol).length > 10) out.push("A symbol of at most 10 bytes, without spaces");
  if (!image) out.push("An image");
  return out;
}
function renderLaunch() {
  renderPending();
  if (config) {
    $("lGrad").textContent = sol(config.graduationSol, 2);
    $("lFee").textContent = pct(config.curveFeeBps);
    $("lCreator").textContent = pct(config.curveCreatorBps);
    $("lSnipe").textContent = String(config.snipeSlots);
    $("lCap").textContent = pct(config.devBuyCapBps);
  }
  const dev = $("lDev").value.trim() ? parseUnits($("lDev").value, 9) : 0n;
  const checks = [];
  let q = null;
  if (dev == null) checks.push(["bad", "That amount isn't a number of SOL."]);
  else if (dev > 0n && config) {
    q = lp.devBuyQuote(config, dev);
    if (!q) checks.push(["bad", "That is too little to buy a token."]);
    else if (!q.allowed || q.complete) checks.push(["bad", `That buys more than the ${pct(config.devBuyCapBps)} cap: at most ${sol(lp.maxDevBuy(config))} SOL.`]);
  }
  $("lDevOut").textContent = q && q.allowed ? `≈ ${tok(q.out, 0)} tokens (${(Number(q.out) / Number(lp.SUPPLY) * 100).toFixed(2)}% of the supply)` : " ";
  const rent = 0.012; // the mint, pool, LP mint and vaults, about
  if (user && dev != null && Number(balance) / 1e9 < Number(dev) / 1e9 + rent + 0.01) checks.push(["warn", `You need about ${(Number(dev) / 1e9 + rent + 0.01).toFixed(3)} SOL: the buy, about ${rent} SOL of rent for the coin's accounts and the network fees.`]);
  $("lChecks").innerHTML = checks.map(([c, t]) => `<div class="${c}">${esc(t)}</div>`).join("");
  const missing = launchProblems();
  const go = $("lGo");
  if (launching || acting) return; // the button stays as the launch set it
  go.disabled = !!user && (missing.length > 0 || checks.some(([c]) => c === "bad"));
  go.textContent = !user ? "Connect a wallet" : missing.length ? `${missing[0]}, please` : dev > 0n ? `Launch and buy ${sol(dev)} SOL` : "Launch";
}
// A launch whose accounts were created (its first transaction) but which was not launched (the second refused,
// cancelled or lost): kept per wallet in this browser, with the pool's key, so it can be finished on the same
// accounts instead of their rent (about 0.012 SOL) being left behind.
const pendingKey = () => `lp.pending.${user?.toBase58()}`;
const loadPending = () => { try { return user ? JSON.parse(store.get(pendingKey(), "null")) : null; } catch { return null; } };
const savePending = (v) => { if (!user) return; v ? store.set(pendingKey(), JSON.stringify(v)) : store.del(pendingKey()); };
function renderPending() {
  const box = $("lPending"), pend = loadPending();
  box.hidden = !pend;
  if (!pend || launching || acting) return;
  box.innerHTML = `<div class="warn">Your launch of <b>$${esc(pend.symbol)}</b> isn't finished: its accounts are paid for, the launch itself
    didn't go through.<div style="display:flex;gap:8px;margin-top:8px"><button class="go" type="button" id="pendGo" style="padding:8px 14px">Finish the launch</button>
    <button class="pill" type="button" id="pendForget">Forget it</button></div></div>`;
  $("pendGo").onclick = finishPending;
  $("pendForget").onclick = () => {
    if (!confirm(`Forget the launch of $${pend.symbol}? The SOL in its accounts (about 0.012) can't be recovered after.`)) return;
    savePending(null); renderLaunch();
  };
}
async function finishPending() {
  const pend = loadPending();
  if (!pend || launching || acting) return;
  launching = true;
  try {
    const poolKey = Keypair.fromSecretKey(Buffer.from(pend.pool, "base64"));
    const info = await connection.getAccountInfo(poolKey.publicKey);
    if (!info) { savePending(null); toast("Nothing to finish", "That launch's accounts were never created.", "bad"); return; }
    if (info.data.readBigUInt64LE(0) !== 0n) { // launched after all (the confirmation was lost)
      savePending(null); toast(`$${pend.symbol} is launched`, "", "ok");
      location.hash = `#/t/${poolKey.publicKey.toBase58()}`; return;
    }
    const a = lp.launchAccounts(program, poolKey.publicKey, new PublicKey(pend.mint), new PublicKey(pend.lpMint));
    const devBuy = BigInt(pend.devBuy || "0");
    const q = devBuy > 0n && config ? lp.devBuyQuote(config, devBuy) : null;
    const tx = lp.launchTx(program, user, a, { name: pend.name, symbol: pend.symbol, uri: pend.uri, devBuy,
      devMinOut: q ? lp.atLeast(q.out, settings.slip) : 0n, priority: settings.prio });
    launching = false; // run() takes over from here
    const ok = await run($("pendGo"), [["Launch", (s) => sendTx(tx, [poolKey], s)]], null, []);
    if (ok) {
      savePending(null);
      for (let i = 0; i < 20 && !poolAt(a.pool.toBase58()); i++) { await new Promise((r) => setTimeout(r, 1000)); await refreshPools(); }
      location.hash = `#/t/${a.pool.toBase58()}`;
    }
  } catch (e) { toast("The launch didn't go through", said(e), "bad"); }
  finally { launching = false; if (view === "launch") renderLaunch(); }
}
const LAUNCH_FIELDS = ["lName", "lSymbol", "lDesc", "lWeb", "lTw", "lTg", "lDev", "lImage", "lDevMax"];
$("lGo").onclick = async () => {
  if (!user) return askWallet();
  if (launching || acting) return;
  launching = true;
  $("lGo").disabled = true;
  $("lGo").textContent = "Uploading the image and details…";
  for (const id of LAUNCH_FIELDS) $(id).disabled = true;
  try { await launchNow(); }
  catch (e) { toast("The launch didn't go through", said(e), "bad"); }
  finally {
    launching = false;
    for (const id of LAUNCH_FIELDS) $(id).disabled = false;
    if (view === "launch") renderLaunch();
  }
};
async function launchNow() {
  // the form, read once: the metadata and the mint carry the same name and symbol
  const f = { name: $("lName").value.trim(), symbol: $("lSymbol").value.trim(), description: $("lDesc").value.trim(),
    website: $("lWeb").value.trim(), twitter: $("lTw").value.trim(), telegram: $("lTg").value.trim() };
  const dev = $("lDev").value.trim() ? parseUnits($("lDev").value, 9) : 0n;
  const q = dev > 0n ? lp.devBuyQuote(config, dev) : null;
  const steps = $("lSteps").children;
  const mark = (n) => [...steps].forEach((li, i) => { li.className = i < n ? "done" : i === n ? "now" : ""; });
  let made = null, uri = null;
  mark(0);
  try {
    uri = (await api("/api/metadata", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ ...f, image }) })).uri;
  } catch (e) { toast("The image and metadata didn't upload", e.message, "bad"); mark(-1); return; }
  mark(1);
  made = await lp.launchTxs(connection, program, user, { name: f.name, symbol: f.symbol, uri,
    devBuy: dev, devMinOut: q ? lp.atLeast(q.out, settings.slip) : 0n, priority: settings.prio });
  const ok = await run($("lGo"), [
    ["Create the coin's accounts", (s) => sendTx(made.setup.tx, made.setup.signers, s).then((x) => {
      // paid for: if the launch itself does not go through, it can be finished later on these accounts
      savePending({ pool: Buffer.from(made.keys.pool.secretKey).toString("base64"), mint: made.keys.mint.toBase58(),
        lpMint: made.keys.lpMint.toBase58(), name: f.name, symbol: f.symbol, uri, devBuy: String(dev) });
      mark(2); return x;
    })],
    ["Launch", (s) => sendTx(made.launch.tx, made.launch.signers, s).then((x) => { savePending(null); return x; })],
  ], null, []);
  if (ok) {
    mark(3);
    for (const id of ["lName", "lSymbol", "lDesc", "lWeb", "lTw", "lTg", "lDev"]) $(id).value = "";
    image = null; $("dropImg").outerHTML = `<span class="ph" id="dropImg">+</span>`;
    // the coin's page, once the backend lists the coin (it reads the chain every few seconds)
    const a = made.pool.toBase58();
    for (let i = 0; i < 20 && !poolAt(a); i++) { await new Promise((r) => setTimeout(r, 1000)); await refreshPools(); }
    location.hash = `#/t/${a}`;
  } else mark(-1);
}

// ------------------------------------------------------------------ a coin

const tokenState = {
  side: "buy", interval: 60, tokenBal: 0n, lpBal: 0n, progA: lp.TOKEN_2022, trades: [], candles: [], liqTab: "dep", wdPct: 0,
  reset() {
    Object.assign(this, { side: "buy", tokenBal: 0n, lpBal: 0n, progA: lp.TOKEN_2022, trades: [], candles: [], wdPct: 0 });
    $("tradeIn").value = ""; $("depSol").value = "";
  },
};
async function loadToken() {
  const key = current; // the coin this load is for: if the page moves to another meanwhile, its results are dropped
  if (!poolAt(key)) { await refreshPools(); if (current !== key) return; if (!poolAt(key)) { $("tkHead").innerHTML = `<h1>No such coin</h1>`; return; } }
  const pool = poolAt(key);
  const mintAcc = await connection.getAccountInfo(pool.mintA).catch(() => null);
  if (current !== key) return;
  if (mintAcc) tokenState.progA = mintAcc.owner;
  // the pool itself from the chain too: quotes and plans use its state now, not the backend's of a few seconds ago
  const [t, c, now] = await Promise.all([api(`/api/trades?pool=${key}&limit=100`).catch(() => ({ trades: [] })),
    api(`/api/chart?pool=${key}&interval=${tokenState.interval}`).catch(() => ({ candles: [] })),
    lp.fetchPool(connection, new PublicKey(key)).catch(() => null)]);
  if (current !== key) return;
  if (now) { fresh.set(key, { p: now, at: Date.now() }); Object.assign(poolAt(key) || {}, now); }
  tokenState.trades = t.trades; tokenState.candles = c.candles;
  if (user) {
    const bals = await Promise.all([tokenBalance(user, pool.mintA, tokenState.progA), tokenBalance(user, pool.lpMint, lp.TOKEN)]);
    if (current !== key) return;
    [tokenState.tokenBal, tokenState.lpBal] = bals;
  }
  renderToken();
}
for (const b of $("tkIntervals").querySelectorAll("button")) b.onclick = () => {
  tokenState.interval = Number(b.dataset.i);
  for (const x of $("tkIntervals").querySelectorAll("button")) x.setAttribute("aria-pressed", String(x === b));
  loadToken();
};
$("sideBuy").onclick = () => { tokenState.side = "buy"; $("tradeIn").value = ""; renderToken(); };
$("sideSell").onclick = () => { tokenState.side = "sell"; $("tradeIn").value = ""; renderToken(); };
$("tradeIn").oninput = (e) => { e.target.value = e.target.value.replace(/[^0-9.,]/g, ""); renderTrade(); };
const spendableSol = () => (balance > 10_000_000n ? balance - 10_000_000n : 0n); // keep 0.01 SOL for fees and accounts
$("tradeMax").onclick = () => { $("tradeIn").value = tokenState.side === "buy" ? plain(spendableSol(), 9) : plain(tokenState.tokenBal, 6); renderTrade(); };
$("tradeHalf").onclick = () => { $("tradeIn").value = tokenState.side === "buy" ? plain(spendableSol() / 2n, 9) : plain(tokenState.tokenBal / 2n, 6); renderTrade(); };

function renderToken() {
  if (view !== "token") return;
  const p = poolAt(current);
  if (!p) return;
  const m = p.meta;
  const links = Object.entries(m.links || {}).filter(([, v]) => v).map(([k, v]) => `<a href="${esc(v)}" target="_blank" rel="noopener nofollow">${esc(k)} ↗</a>`).join("");
  $("tkHead").innerHTML = `${avatar(m)}<div><h1>${esc(m.name || short(p.mintA))} <span style="opacity:.7">$${esc(m.symbol)}</span></h1>
    <div class="sub2"><span class="phase ${p.phase}">${p.phase === "curve" ? "bonding curve" : p.phase === "amm" ? (p.kind === "open" ? "pool" : "graduated") : "graduating"}</span>
    <button class="copyaddr" type="button" id="copyMint" title="Copy the mint address">${short(p.mintA.toBase58())} ⧉</button>
    ${p.kind === "launch" ? `<span>by <a href="${explorer("address", p.creator.toBase58())}" target="_blank" rel="noopener">${short(p.creator.toBase58())}</a></span>` : ""}
    ${links}<a href="${explorer("address", p.mintA.toBase58())}" target="_blank" rel="noopener">explorer ↗</a></div>
    ${m.description ? `<p style="margin:8px 0 0;color:var(--on-2);max-width:640px">${esc(m.description)}</p>` : ""}</div>`;
  $("copyMint").onclick = () => navigator.clipboard?.writeText(p.mintA.toBase58()).then(() => toast("Mint address copied"));
  $("tkPrice").textContent = `${price(p.priceSol)} SOL`;
  $("tkChange").textContent = p.change24h == null ? " " : `${p.change24h >= 0 ? "+" : ""}${(p.change24h * 100).toFixed(1)}% in 24h`;
  $("tkChange").className = p.change24h == null ? "" : p.change24h >= 0 ? "good" : "bad";
  $("tkMcap").textContent = p.kind === "launch" ? `${compact(p.mcapSol)} SOL` : "–";
  $("tkVol").textContent = `${compact(p.volume24h)} SOL`;
  $("tkLiq").textContent = `${sol(p.resB, 2)} SOL`;
  $("tkTrades").textContent = p.trades;
  // the bonding curve
  if (p.kind === "launch") {
    $("tkBond").hidden = false;
    const done = p.phase !== "curve";
    $("tkBond").innerHTML = `<h3>${done ? "Graduated" : "Bonding curve"}</h3>
      <div class="bar"><span class="${done ? "done" : ""}" style="width:${(p.progress * 100).toFixed(2)}%"></span></div>
      <div class="milestones"><span>${done ? `${sol(p.graduationSol, 2)} SOL raised` : `${sol(p.resB, 3)} of ${sol(p.graduationSol, 2)} SOL raised`}</span><span>${done ? "" : tok(p.resA, 0) + " tokens left on the curve"}</span></div>
      <p class="sub" style="margin:0">${done ? `The curve filled${p.graduatedAt ? " " + ago(p.graduatedAt) : ""}: the 200M tokens held back and the SOL raised became this coin's pool. Its launch liquidity is locked for good.`
        : `When ${sol(p.graduationSol, 2)} SOL is raised, the 200M tokens held back and the SOL become a pool, its liquidity locked for good.`}</p>`;
  } else $("tkBond").hidden = true;
  // the creator's fees
  const mine = user && p.kind === "launch" && p.creator.equals(user);
  $("tkClaim").hidden = !mine;
  if (mine && !acting) {
    $("tkClaim").innerHTML = `<div><b>Your creator fees</b><div class="sub">${sol(p.creatorOwed, 6)} SOL to claim · ${sol(p.creatorPaid, 6)} SOL claimed before</div></div><button class="go" id="claimGo" type="button" ${p.creatorOwed > 0n ? "" : "disabled"}>Claim</button>`;
    $("claimGo").onclick = () => run($("claimGo"), [["Claim creator fees", (s) => sendTx(lp.claimTx(program, p, user, settings.prio), [], s)]], loadToken);
  }
  // trades
  $("tkTradeRows").innerHTML = tokenState.trades.length ? tokenState.trades.map((t) => `<tr><td>${ago(t.t)}</td><td class="${t.side}">${t.side}</td>
    <td class="r">${sol(t.sol)}</td><td class="r">${tok(t.tokens, 0)}</td><td class="r">${price(t.price)}</td>
    <td><a href="${explorer("address", t.user)}" target="_blank" rel="noopener">${short(t.user)}</a></td><td><a href="${explorer("tx", t.sig)}" target="_blank" rel="noopener">tx</a></td></tr>`).join("")
    : `<tr><td colspan="7" style="color:var(--ink-3)">No trades yet.</td></tr>`;
  drawChart(tokenState.candles);
  renderTrade();
  renderLiquidity();
}

function tradeQuote(p) {
  const buy = tokenState.side === "buy";
  const amount = parseUnits($("tradeIn").value, buy ? 9 : 6);
  if (!amount) return { amount };
  if (p.phase === "curve") {
    if (!slot) return { amount, waiting: true }; // the launch surcharge depends on it
    const extra = lp.surchargeAt(p, slot);
    return { amount, extra, q: buy ? lp.curveBuyQuote(p, amount, extra) : lp.curveSellQuote(p, amount, extra) };
  }
  if (p.phase === "amm") return { amount, q: lp.ammQuote(p, buy, amount) };
  return { amount };
}
function renderTrade() {
  const p = poolAt(current);
  if (!p) return;
  const buy = tokenState.side === "buy";
  $("sideBuy").setAttribute("aria-pressed", String(buy)); $("sideSell").setAttribute("aria-pressed", String(!buy));
  $("tradeVenue").textContent = p.phase === "curve" ? "bonding curve" : p.phase === "amm" ? "pool" : "graduating";
  $("tradeInTok").textContent = buy ? "SOL" : "$" + (p.meta.symbol || "TOKEN");
  $("tradeInLab").textContent = buy ? "You pay" : "You sell";
  $("tradeBal").textContent = user ? `Balance ${buy ? sol(balance) + " SOL" : tok(tokenState.tokenBal)}` : "";
  $("slipLabel").textContent = `${pct(settings.slip)} slippage`;
  const { amount, q, extra, waiting } = tradeQuote(p);
  const facts = [];
  let problem = null;
  if (p.phase === "complete") problem = "Graduating: trading resumes in its pool in a moment";
  else if (waiting) problem = "Reading the network…";
  else if (amount === null && $("tradeIn").value) problem = "Not a number";
  else if (amount && !q) problem = buy ? "Too small, or more than is left" : "Too small, or more than the reserve holds";
  else if (amount && user && (buy ? amount > spendableSol() : amount > tokenState.tokenBal)) problem = buy ? "Not enough SOL" : "You don't hold that many";
  if (q) {
    const symbol = "$" + (p.meta.symbol || "TOKEN");
    if (buy) {
      facts.push(["You receive, about", `${tok(q.out)} ${esc(symbol)}`]);
      facts.push(["At least", `${tok(lp.atLeast(q.out, settings.slip))} ${esc(symbol)}`]);
      if (q.complete) facts.push(["This buy fills the curve", `you pay ${sol(q.paid)} SOL; the rest stays yours`, "good"]);
    } else {
      facts.push(["You receive, about", `${sol(q.got)} SOL`]);
      facts.push(["At least", `${sol(lp.atLeast(q.got, settings.slip))} SOL`]);
    }
    facts.push(["Fee", `${sol(q.fee, 6)} SOL (${pct(q.feeBps ?? (p.ammProtocolBps + p.ammCreatorBps))}${p.phase === "amm" ? ` + ${pct(p.lpFeeBps)} to liquidity` : ""})`]);
    if (extra > 0n) facts.push(["Launch surcharge", `+${pct(extra)}, falling to 0 within ${Number(p.launchSlot + p.snipeSlots) - slot} slots`, "warn"]);
    facts.push(["Of the fee", `${sol(q.buyback, 6)} buys LEAN to burn · ${sol(q.treasury, 6)} treasury · ${sol(q.creator, 6)} creator`]);
  }
  $("tradeFacts").innerHTML = facts.map(([a, b, c = ""]) => `<div><span>${a}</span><b class="${c}">${b}</b></div>`).join("");
  const go = $("tradeGo");
  go.className = "go" + (buy ? "" : " danger");
  if (!acting) {
    go.disabled = !!user && (!q || !!problem);
    go.textContent = !user ? "Connect a wallet" : problem || (!amount ? "Enter an amount" : buy ? `Buy for ${sol(amount)} SOL` : `Sell ${tok(amount)} $${p.meta.symbol || "TOKEN"}`);
  }
  $("tradeNote").textContent = p.phase === "curve" ? "Prices on the curve rise with every buy and fall with every sale." : "";
  $("tradePresets").innerHTML = buy && user ? ["0.1", "0.5", "1"].map((v) => `<button class="pill" type="button" data-v="${v}">${v}</button>`).join("") : "";
  for (const b of $("tradePresets").querySelectorAll("button")) b.onclick = () => { $("tradeIn").value = b.dataset.v; renderTrade(); };
}
$("tradeGo").onclick = () => {
  if (!user) return askWallet();
  const p = poolAt(current);
  const { amount, q } = tradeQuote(p);
  if (!q) return;
  const buy = tokenState.side === "buy";
  const label = `${buy ? "Buy" : "Sell"} $${p.meta.symbol || "token"}`;
  const build = () => {
    if (p.phase === "curve") return buy ? lp.curveBuyTx(program, p, user, amount, lp.atLeast(q.out, settings.slip), q.complete, settings.prio)
      : lp.curveSellTx(program, p, user, amount, lp.atLeast(q.got, settings.slip), settings.prio);
    return lp.swapTx(program, p, user, tokenState.progA, buy, amount, lp.atLeast(buy ? q.out : q.got, settings.slip), settings.prio);
  };
  run($("tradeGo"), [[label, (s) => sendTx(build(), [], s)]], async () => { $("tradeIn").value = ""; await loadToken(); });
};

// liquidity (a pool)
$("tabDep").onclick = () => { tokenState.liqTab = "dep"; renderLiquidity(); };
$("tabWd").onclick = () => { tokenState.liqTab = "wd"; renderLiquidity(); };
$("depSol").oninput = () => renderLiquidity();
for (const b of $("wdPane").querySelectorAll("[data-p]")) b.onclick = () => { tokenState.wdPct = Number(b.dataset.p); renderLiquidity(); };
function depositPlan(p) {
  const b = parseUnits($("depSol").value, 9);
  if (!b || p.resB === 0n) return null;
  const a = (b * p.resA) / p.resB + 1n;
  const shares = (b * p.shares) / p.resB;
  return { b, a, shares, maxA: a + (a * BigInt(settings.slip)) / 10000n };
}
function renderLiquidity() {
  const p = poolAt(current);
  const card = $("liqCard");
  card.hidden = !p || p.phase !== "amm";
  if (card.hidden) return;
  $("tabDep").setAttribute("aria-selected", String(tokenState.liqTab === "dep")); $("tabWd").setAttribute("aria-selected", String(tokenState.liqTab === "wd"));
  $("depPane").hidden = tokenState.liqTab !== "dep"; $("wdPane").hidden = tokenState.liqTab !== "wd";
  $("depSolBal").textContent = user ? sol(balance) : "–";
  const symbol = "$" + (p.meta.symbol || "TOKEN");
  const d = depositPlan(p);
  $("depFacts").innerHTML = d ? `<div><span>With it, about</span><b>${tok(d.a)} ${esc(symbol)}</b></div><div><span>Your share of the pool</span><b>${(Number(d.shares) / Number(p.shares + d.shares) * 100).toFixed(3)}%</b></div>
    <div><span>Liquidity earns</span><b>${pct(p.lpFeeBps)} of every swap</b></div>` : "";
  const dProblem = !d ? "Enter an amount of SOL" : user && d.b > spendableSol() ? "Not enough SOL" : user && d.maxA > tokenState.tokenBal ? `Not enough ${symbol}` : null;
  if (!acting) {
    $("depGo").disabled = !!user && !!dProblem;
    $("depGo").textContent = !user ? "Connect a wallet" : dProblem || `Add ${sol(d.b)} SOL of liquidity`;
  }
  $("wdBal").textContent = tok(tokenState.lpBal);
  for (const b of $("wdPane").querySelectorAll("[data-p]")) b.setAttribute("aria-pressed", String(Number(b.dataset.p) === tokenState.wdPct));
  const shares = (tokenState.lpBal * BigInt(tokenState.wdPct)) / 100n;
  const outA = p.shares ? (shares * p.resA) / p.shares : 0n, outB = p.shares ? (shares * p.resB) / p.shares : 0n;
  $("wdFacts").innerHTML = shares ? `<div><span>You receive, about</span><b>${sol(outB)} SOL + ${tok(outA)} ${esc(symbol)}</b></div>` : "";
  if (!acting) {
    $("wdGo").disabled = !!user && !shares;
    $("wdGo").textContent = !user ? "Connect a wallet" : !tokenState.lpBal ? "You hold no liquidity here" : !shares ? "Choose how much" : "Remove liquidity";
  }
}
$("depGo").onclick = () => {
  if (!user) return askWallet();
  const p = poolAt(current), d = depositPlan(p);
  if (!d) return;
  run($("depGo"), [["Add liquidity", (s) => sendTx(lp.depositTx(program, p, user, tokenState.progA, d.maxA, d.b, lp.atLeast(d.shares, settings.slip), settings.prio), [], s)]],
    async () => { $("depSol").value = ""; await loadToken(); });
};
$("wdGo").onclick = () => {
  if (!user) return askWallet();
  const p = poolAt(current);
  const shares = (tokenState.lpBal * BigInt(tokenState.wdPct)) / 100n;
  if (!shares) return;
  const minA = lp.atLeast((shares * p.resA) / p.shares, settings.slip), minB = lp.atLeast((shares * p.resB) / p.shares, settings.slip);
  run($("wdGo"), [["Remove liquidity", (s) => sendTx(lp.withdrawTx(program, p, user, tokenState.progA, shares, minA, minB, settings.prio), [], s)]],
    async () => { tokenState.wdPct = 0; await loadToken(); });
};

/** The price as candles, drawn in SVG (no chart library). */
function drawChart(candles) {
  const box = $("chartBox");
  if (!candles.length) { box.innerHTML = `<div class="chart-empty">No trades yet: the chart starts with the first.</div>`; return; }
  const W = 800, H = 320, L = 8, R = 78, T = 12, B = 22;
  const list = candles.slice(-120);
  let lo = Math.min(...list.map((c) => c.low)), hi = Math.max(...list.map((c) => c.high));
  if (hi === lo) { hi *= 1.05; lo *= 0.95; }
  const pad = (hi - lo) * 0.08; hi += pad; lo -= pad;
  const y = (v) => T + (H - T - B) * (1 - (v - lo) / (hi - lo));
  const step = (W - L - R) / Math.max(list.length, 20);
  const bw = Math.max(2, step * 0.66);
  const bars = list.map((c, i) => {
    const x = L + i * step + step / 2, up = c.close >= c.open;
    const col = up ? "var(--ok)" : "var(--bad)";
    const top = y(Math.max(c.open, c.close)), h = Math.max(1, Math.abs(y(c.open) - y(c.close)));
    return `<line x1="${x}" x2="${x}" y1="${y(c.high)}" y2="${y(c.low)}" stroke="${col}" stroke-width="1"/><rect x="${x - bw / 2}" y="${top}" width="${bw}" height="${h}" fill="${col}"/>`;
  }).join("");
  const ticks = [0, 0.25, 0.5, 0.75, 1].map((f) => { const v = lo + (hi - lo) * f; return `<line x1="${L}" x2="${W - R}" y1="${y(v)}" y2="${y(v)}" stroke="var(--paper-3)" stroke-dasharray="2 4"/><text x="${W - R + 6}" y="${y(v) + 4}">${price(v)}</text>`; }).join("");
  const first = list[0].time, last = list[list.length - 1].time;
  const when = (t) => new Date(t * 1000).toLocaleTimeString([], { hour: "2-digit", minute: "2-digit" });
  box.innerHTML = `<svg class="chart-svg" viewBox="0 0 ${W} ${H}" preserveAspectRatio="none" role="img" aria-label="Price chart">${ticks}${bars}
    <text x="${L}" y="${H - 6}">${when(first)}</text><text x="${W - R - 40}" y="${H - 6}">${when(last)}</text></svg>`;
}

// ------------------------------------------------------------------ my launches

async function renderMe() {
  if (acting) return; // a claim is in flight: its button stays as it is
  if (!user) { $("meList").innerHTML = `<div class="empty-state">Connect a wallet to see your launches.</div>`; return; }
  const mine = pools.filter((p) => p.kind === "launch" && p.creator.equals(user));
  if (!mine.length) { $("meList").innerHTML = `<div class="empty-state">This wallet hasn't launched a coin. <a href="#/launch" style="color:var(--accent)">Launch one</a>.</div>`; return; }
  $("meList").innerHTML = mine.map((p) => `<div class="claimrow"><div style="display:flex;gap:12px;align-items:center">${avatar(p.meta, "ticon")}<div>
      <a href="#/t/${p.address.toBase58()}" style="font-weight:600;text-decoration:none">${esc(p.meta.name)} $${esc(p.meta.symbol)}</a>
      <div class="sub">${p.phase === "curve" ? `${(p.progress * 100).toFixed(1)}% to graduation` : "graduated"} · ${sol(p.creatorOwed, 6)} SOL to claim · ${sol(p.creatorPaid, 6)} claimed</div></div></div>
      <button class="go" type="button" data-claim="${p.address.toBase58()}" ${p.creatorOwed > 0n ? "" : "disabled"}>Claim</button></div>`).join("");
  for (const b of $("meList").querySelectorAll("[data-claim]")) b.onclick = () => {
    const p = poolAt(b.dataset.claim);
    run(b, [[`Claim fees of $${p.meta.symbol}`, (s) => sendTx(lp.claimTx(program, p, user, settings.prio), [], s)]], null, [b.dataset.claim]);
  };
}

// ------------------------------------------------------------------ settings and dialogs

for (const b of document.querySelectorAll("[data-close]")) b.onclick = () => b.closest("dialog").close();
$("slipBtn").onclick = () => $("slipDialog").showModal();
for (const b of $("slipPresets").querySelectorAll("button")) b.onclick = () => { setSlip(Number(b.dataset.v)); $("slipDialog").close(); };
$("slipCustom").onchange = () => { const v = Number($("slipCustom").value); if (v > 0 && v <= 50) setSlip(Math.round(v * 100)); };
function setSlip(v) { settings.slip = v; store.set("lp.slip", v); renderTrade(); }
$("settings").onclick = () => { $("setPrio").value = settings.prio; $("settingsDialog").showModal(); };
$("setSave").onclick = () => { const v = Number($("setPrio").value); if (v >= 0) { settings.prio = Math.floor(v); store.set("lp.prio", settings.prio); } $("settingsDialog").close(); };
$("devAirdrop").onclick = () => airdrop();
$("devForget").onclick = () => { if (confirm("Forget this test key? Its test SOL and tokens are lost.")) { store.del("lp.devkey"); store.del("lp.usedev"); devKey = user = null; onWallet(); $("settingsDialog").close(); } };
$("theme").onclick = () => {
  const night = document.documentElement.dataset.theme !== "night";
  document.documentElement.dataset.theme = night ? "night" : "";
  store.set("theme", night ? "night" : "");
};
$("footSource").href = cfg.source || "#";
$("localBar").hidden = !LOCALNET;
addEventListener("scroll", () => $("nav").classList.toggle("scrolled", scrollY > 4), { passive: true });

// ------------------------------------------------------------------ start

if (!program) {
  document.querySelector("main").innerHTML = `<div class="empty-state">This site has no program set (config.js).</div>`;
} else {
  if (cfg.devWallet && store.get("lp.usedev", "") === "1") useDevKey();
  else resumeWallet();
  await Promise.all([refreshConfig(), refreshAll()]);
  route();
  setInterval(async () => {
    if (document.hidden) return;
    await refreshAll();
    if (view === "token") loadToken();
    if (view === "burn" || view === "home") loadStats();
  }, 4000);
}
