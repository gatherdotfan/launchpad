// The market page: pools from the launchpad's backend (or the chain), quotes with the program's own formulas
// (amm.js), every transaction handed to the user's wallet to sign. No key held here.

import { Buffer } from "buffer";
import { Connection, PublicKey } from "@solana/web3.js";
import { getWallets } from "@wallet-standard/app";
import * as amm from "./amm.js";
import * as tokens from "./tokens.js";
import { pickToken, setUpPicker, icon, guardIcons } from "./picker.js";

globalThis.Buffer = globalThis.Buffer || Buffer;
const cfg = window.LAUNCHPAD || {};
const $ = (id) => document.getElementById(id);
const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
const store = { get: (k, d) => { try { return localStorage.getItem(k) ?? d; } catch { return d; } }, set: (k, v) => { try { localStorage.setItem(k, v); } catch {} } };

// ------------------------------------------------------------------ settings and connection

const API = (cfg.api || "").replace(/\/$/, "");
tokens.setBackend(API);
const absolute = (u) => (u.startsWith("/") ? location.origin + u : u);
const settings = {
  rpc: store.get("amm.rpc2", ""),
  slip: Number(store.get("amm.slip", 50)), // hundredths of a percent
  prio: Number(store.get("amm.prio", 20000)),
};
const rpcUrl = () => settings.rpc || (API ? API + "/rpc" : absolute(cfg.rpc || "/api/rpc"));
let connection = new Connection(rpcUrl(), "confirmed");
const program = cfg.program ? new PublicKey(cfg.program) : null; // set by program/scripts/deploy.sh
const chain = "solana:mainnet";
const solscan = (kind, id) => `https://solscan.io/${kind}/${id}`;
const SOL = amm.WSOL.toBase58();
const key = (m) => (typeof m === "string" ? m : m.toBase58());
const sym = (m) => tokens.label(m);

// ------------------------------------------------------------------ amounts

function parseUnits(text, decimals) {
  const t = String(text).trim().replace(/,/g, "");
  if (decimals == null || !/^\d*\.?\d*$/.test(t) || t === "" || t === ".") return null;
  const [w, f = ""] = t.split(".");
  if (f.length > decimals) return null;
  return BigInt(w || "0") * 10n ** BigInt(decimals) + BigInt((f + "0".repeat(decimals)).slice(0, decimals) || "0");
}
function fmt(units, decimals, digits = 6) {
  if (units == null || decimals == null) return "–";
  const u = units < 0n ? -units : units;
  const base = 10n ** BigInt(decimals);
  const whole = u / base;
  const d = whole >= 1000n ? Math.min(digits, 2) : digits;
  const frac = (u % base).toString().padStart(decimals, "0").slice(0, Math.min(decimals, d)).replace(/0+$/, "");
  return (units < 0n ? "-" : "") + whole.toLocaleString("en-US") + (frac ? "." + frac : "");
}
const plain = (units, decimals) => fmt(units, decimals, decimals).replace(/,/g, "");
const ratio = (a, decA, b, decB) => Number(a) / 10 ** decA / (Number(b) / 10 ** decB);
const num = (x) => (!isFinite(x) || x === 0 ? "–" : x >= 1000 ? x.toLocaleString("en-US", { maximumFractionDigits: 2 }) : x >= 1 ? x.toPrecision(6).replace(/\.?0+$/, "") : x.toPrecision(4));
const dollars = (v) => v >= 1e6 ? "$" + (v / 1e6).toFixed(2) + "M" : v >= 1e3 ? "$" + (v / 1e3).toFixed(1) + "K" : "$" + v.toLocaleString("en-US", { maximumFractionDigits: v < 1 ? 4 : 2 });
const usdOf = (units, decimals, mint) => { const p = tokens.info(mint).usd; return p && units != null && decimals != null ? (Number(units) / 10 ** decimals) * p : null; };
const usdText = (units, decimals, mint) => { const v = usdOf(units, decimals, mint); return v == null ? "" : "≈ " + dollars(v); };

function tokenButton(el, mint, prompt = "Select token") {
  const caret = `<svg class="caret" viewBox="0 0 5 3" aria-hidden="true"><path fill="currentColor" d="M0 0h5v1H4v1H3v1H2V2H1V1H0z"/></svg>`;
  if (!mint) { el.classList.add("empty"); el.innerHTML = `${esc(prompt)} ${caret}`; return; }
  el.classList.remove("empty");
  el.innerHTML = icon(tokens.info(mint)) + `<span>${esc(sym(mint))}</span>${caret}`;
  guardIcons(el);
}

// ------------------------------------------------------------------ the wallet

let wallet = null, account = null, user = null;
const wallets = getWallets();
const usable = () => wallets.get().filter((w) => w.chains?.some((c) => c.startsWith("solana:")) && w.features["standard:connect"] && w.features["solana:signTransaction"]);

function showWallets() {
  const list = $("walletList"); list.innerHTML = "";
  const ws = usable();
  $("noWallet").hidden = ws.length > 0;
  for (const w of ws) {
    const b = document.createElement("button");
    b.className = "w"; b.type = "button";
    b.innerHTML = `<img alt="" src="${esc(w.icon)}"><span></span>`;
    b.querySelector("span").textContent = w.name;
    b.onclick = async () => {
      try {
        const r = await w.features["standard:connect"].connect();
        const acc = (r.accounts || w.accounts)[0];
        if (!acc) throw new Error("the wallet gave no account");
        wallet = w; account = acc; user = new PublicKey(acc.address);
        store.set("amm.wallet", w.name);
        $("walletDialog").close();
        onWallet();
      } catch (e) { toast("Couldn't connect", e.message || String(e), "bad"); }
    };
    list.append(b);
  }
}
wallets.on("register", showWallets);
const askWallet = () => { showWallets(); $("walletDialog").showModal(); };

function onWallet() {
  const c = $("connect");
  c.classList.toggle("on", !!user);
  c.innerHTML = user ? `<span class="dot"></span>${tokens.short(user)}` : "Connect";
  c.title = user ? "Disconnect" : "";
  held = null;
  refreshBalances().then(render);
}

async function walletSign(tx) {
  const bytes = tx.serialize({ requireAllSignatures: false, verifySignatures: false });
  const [out] = await wallet.features["solana:signTransaction"].signTransaction({ transaction: bytes, account, chain });
  return connection.sendRawTransaction(out.signedTransaction, { maxRetries: 5, skipPreflight: false });
}

let held = null;
const heldTokens = async () => { if (!user) return null; if (!held) held = await tokens.walletTokens(connection, user); return held; };

// ------------------------------------------------------------------ state

let pools = [];
let balances = { sol: 0n, tokens: new Map() };
const sel = { from: SOL, to: null, inverted: false, manage: null, tab: "dep", mine: false };
const open = { a: SOL, b: null, fee: 0, infoA: null, infoB: null, opened: null };
let loadedOnce = false;

const asPool = (p) => ({
  ...p, address: new PublicKey(p.address), mintA: new PublicKey(p.mintA), mintB: new PublicKey(p.mintB),
  vaultA: new PublicKey(p.vaultA), vaultB: new PublicKey(p.vaultB), lpMint: new PublicKey(p.lpMint), auth: new PublicKey(p.auth),
  progA: new PublicKey(p.progA), progB: new PublicKey(p.progB), resA: BigInt(p.resA), resB: BigInt(p.resB), shares: BigInt(p.shares),
  virtA: BigInt(p.virtA ?? 0), virtB: BigInt(p.virtB ?? 0),
});
const tvlOf = (p) => [[p.mintA, p.resA, p.decA], [p.mintB, p.resB, p.decB]]
  .reduce((v, [m, r, d]) => { const t = tokens.info(m); return v + (t.verified && t.usd ? (Number(r) / 10 ** d) * t.usd : 0); }, 0);
const verified = (p) => tokens.info(p.mintA).verified && tokens.info(p.mintB).verified;

/** Is the pool's recorded authority the address derived from "auth", the pool and its bump? Only then does
 * the program alone control its vaults (a pool opened otherwise, before the check on chain, is not shown). */
function ownAuthority(p) {
  try { return PublicKey.createProgramAddressSync([Buffer.from("auth"), p.address.toBuffer(), Buffer.from([p.bump])], program).equals(p.auth); } catch { return false; }
}

async function loadPools() {
  if (!program) { $("poolList").innerHTML = `<div class="empty-state">No program is set in config.js yet.</div>`; render(); return; }
  try {
    if (API && !settings.rpc) {
      const r = await fetch(API + "/pools", { signal: AbortSignal.timeout(15000) });
      if (!r.ok) throw new Error(`backend ${r.status}`);
      const d = await r.json();
      for (const t of Object.values(d.tokens || {})) tokens.remember(t);
      pools = d.pools.map(asPool);
    } else {
      const found = await amm.fetchPools(connection, program);
      const mints = found.flatMap((p) => [p.mintA, p.mintB]);
      const infos = [];
      for (let i = 0; i < mints.length; i += 100) infos.push(...(await connection.getMultipleAccountsInfo(mints.slice(i, i + 100))));
      await tokens.lookup(mints);
      pools = found.map((p, k) => ({ ...p, progA: infos[2 * k]?.owner || amm.TOKEN, progB: infos[2 * k + 1]?.owner || amm.TOKEN }));
    }
    pools = pools.filter(ownAuthority);
    pools.sort((x, y) => tvlOf(y) - tvlOf(x));
    if (!loadedOnce) {
      loadedOnce = true;
      const first = pools.find(verified);
      if (!sel.to && first) { sel.from = key(first.mintA) === SOL ? SOL : key(first.mintB) === SOL ? SOL : key(first.mintA); sel.to = key(sel.from === key(first.mintA) ? first.mintB : first.mintA); }
    }
  } catch (e) {
    if (!pools.length) $("poolList").innerHTML = `<div class="empty-state">Couldn't read the pools: ${esc(e.message || e)}. Retrying…</div>`;
  }
  await refreshBalances().catch(() => {});
  render();
}

async function refreshBalances() {
  if (!user) return;
  const accs = new Set();
  for (const p of pools) { const u = amm.userAccounts(p, user); accs.add(u.a.toBase58()); accs.add(u.b.toBase58()); accs.add(u.lp.toBase58()); }
  for (const [m, info] of [[open.a, open.infoA], [open.b, open.infoB]]) if (m && info) accs.add(amm.ataOf(user, new PublicKey(m), info.owner).toBase58());
  const keys = [...accs].map((a) => new PublicKey(a));
  const map = new Map();
  for (let i = 0; i < keys.length; i += 100) {
    const infos = await connection.getMultipleAccountsInfo(keys.slice(i, i + 100));
    infos.forEach((x, k) => map.set(keys[i + k].toBase58(), x && x.data.length >= 72 ? x.data.readBigUInt64LE(64) : 0n));
  }
  balances = { sol: BigInt(await connection.getBalance(user)), tokens: map };
}

function spendableOf(mint, tokenProgram) {
  if (!user) return 0n;
  if (key(mint) === SOL) { const s = balances.sol - 20_000_000n; return s > 0n ? s : 0n; }
  return balances.tokens.get(amm.ataOf(user, new PublicKey(key(mint)), tokenProgram).toBase58()) || 0n;
}
const spendable = (p, side) => spendableOf(side === "A" ? p.mintA : p.mintB, side === "A" ? p.progA : p.progB);
const lpHeld = (p) => (user ? balances.tokens.get(amm.userAccounts(p, user).lp.toBase58()) || 0n : 0n);

// ------------------------------------------------------------------ routing

function route(from, to, amount) {
  const cands = pools.filter((p) => (key(p.mintA) === from && key(p.mintB) === to) || (key(p.mintA) === to && key(p.mintB) === from));
  let best = null;
  for (const p of cands) {
    const aToB = key(p.mintA) === from;
    const [ri, ro] = aToB ? [p.resA + (p.virtA ?? 0n), p.resB + (p.virtB ?? 0n)] : [p.resB + (p.virtB ?? 0n), p.resA + (p.virtA ?? 0n)];
    if (ri === 0n || ro === 0n) continue;
    const out = amount ? amm.poolSwapOut(p, aToB, amount) : 0n;
    if (!best || (amount ? out > best.out : ro > best.depth)) best = { p, aToB, out, depth: ro, ri, ro };
  }
  return { best, count: cands.length };
}

/** Every way to trade `from` for `to`: a pool of both, or two pools through a token both trade against.
 * With `amount` null, the shapes alone. */
function routes(from, to, amount) {
  const out = [];
  const direct = route(from, to, amount);
  if (direct.best) {
    const { p, aToB } = direct.best;
    out.push({ kind: "amm", p, aToB, out: direct.best.out, fee: p.fee, count: direct.count,
      decIn: aToB ? p.decA : p.decB, decOut: aToB ? p.decB : p.decA, progIn: aToB ? p.progA : p.progB, progOut: aToB ? p.progB : p.progA });
  }
  // two pools, through any token both trade against
  const mids = new Set(pools.flatMap((p) => [key(p.mintA), key(p.mintB)]));
  for (const m of mids) {
    if (m === from || m === to) continue;
    const r1 = route(from, m, amount), r2 = route(m, to, null);
    if (!r1.best || !r2.best) continue;
    const p1 = r1.best.p, p2 = r2.best.p, a1 = r1.best.aToB, a2 = r2.best.aToB;
    const mid = amount ? amm.atLeast(r1.best.out, settings.slip) : 0n;
    const o = amount ? amm.poolSwapOut(p2, a2, mid) : 0n;
    out.push({ kind: "hop", via: m, p: p1, p2, aToB: a1, aToB2: a2, mid, midOut: r1.best.out, out: o, fee: p1.fee + p2.fee,
      decIn: a1 ? p1.decA : p1.decB, decOut: a2 ? p2.decB : p2.decA, progIn: a1 ? p1.progA : p1.progB, progOut: a2 ? p2.progB : p2.progA });
  }
  return out;
}

/** Everything the swap card shows, for the current inputs. */
function quote() {
  const shapes = sel.to ? routes(sel.from, sel.to, null) : [];
  const shape = shapes[0];
  const decIn = shape ? shape.decIn : (sel.from === SOL ? 9 : tokens.info(sel.from).decimals);
  const decOut = shape ? shape.decOut : (sel.to ? tokens.info(sel.to).decimals : null);
  const amount = parseUnits($("swapIn").value, decIn);
  const all = amount && sel.to ? routes(sel.from, sel.to, amount) : shapes;
  const best = amount ? all.reduce((b, r) => (!b || r.out > b.out ? r : b), null) : shape;
  const out = best && amount ? best.out : 0n;
  let impact = 0, spot = null;
  if (best) {
    // the price for a sliver, through the same route: the impact is how far this amount falls short of it
    const probe = BigInt(10) ** BigInt(Math.max(0, decIn - 3)) || 1n;
    const pr = routes(sel.from, sel.to, probe).find((r) => r.kind === best.kind && r.via === best.via);
    if (pr && pr.out) spot = ratio(pr.out, decOut, probe, decIn);
    if (spot && amount && out) impact = Math.max(0, 1 - ratio(out, decOut, amount, decIn) / spot);
  }
  const min = !best || !out ? 0n : amm.atLeast(out, settings.slip);
  const progIn = best ? best.progIn : amm.TOKEN, progOut = best ? best.progOut : amm.TOKEN;
  return { best, decIn, decOut, progIn, progOut, amount, out, min, impact, spot, bal: spendableOf(sel.from, progIn), count: shapes.length };
}

/** The transaction for a quote's route. */
function buildSwap(q) {
  const b = q.best;
  if (b.kind === "amm") return amm.swapTx(program, b.p, user, b.aToB, q.amount, q.min, settings.prio);
  return amm.swap2Tx(program, b.p, b.aToB, b.p2, b.aToB2, user, q.amount, b.mid, q.min, settings.prio);
}
const impactClass = (x) => (x > 0.05 ? "bad" : x > 0.01 ? "warn" : "good");

// ------------------------------------------------------------------ rendering: swap

function fact(label, value, cls = "") { return `<div><span>${label}</span><b class="${cls}">${value}</b></div>`; }

function renderSwap() {
  tokenButton($("swapInBtn"), sel.from);
  tokenButton($("swapOutBtn"), sel.to);
  $("slipLabel").textContent = `${settings.slip / 100}% slippage`;
  const q = quote();
  $("swapBalWrap").textContent = user && q.decIn != null ? `Balance ${fmt(q.bal, q.decIn)}` : "";
  const outBal = user && sel.to && q.decOut != null ? spendableOf(sel.to, q.progOut) : null;
  $("swapOutBal").textContent = outBal != null ? `Balance ${fmt(outBal, q.decOut)}` : "";
  $("swapOut").value = q.out ? fmt(q.out, q.decOut, q.decOut > 6 ? 6 : q.decOut) : "";
  const inUsd = q.amount ? usdOf(q.amount, q.decIn, sel.from) : null, outUsd = q.out ? usdOf(q.out, q.decOut, sel.to) : null;
  $("swapInUsd").innerHTML = inUsd != null ? "≈ " + dollars(inUsd) : "&nbsp;";
  $("swapOutUsd").innerHTML = outUsd != null ? "≈ " + dollars(outUsd) : "&nbsp;";
  const diff = inUsd && outUsd ? outUsd / inUsd - 1 : null;
  $("swapOutDiff").textContent = diff != null && Math.abs(diff) > 0.001 ? `${diff > 0 ? "+" : ""}${(diff * 100).toFixed(2)}%` : "";
  $("swapOutDiff").className = "num " + (diff != null && diff < -0.03 ? "bad" : diff != null && diff < -0.01 ? "warn" : "");

  // the price line
  if (q.best && q.spot) {
    const [a, b, x] = sel.inverted ? [sel.to, sel.from, 1 / q.spot] : [sel.from, sel.to, q.spot];
    const unitUsd = usdOf(10n ** BigInt(sel.inverted ? q.decOut : q.decIn), sel.inverted ? q.decOut : q.decIn, a);
    $("rateBtn").innerHTML = `1 ${esc(sym(a))} = ${num(x)} ${esc(sym(b))}${unitUsd ? ` <span style="color:var(--ink-3)">(${dollars(unitUsd)})</span>` : ""} <span aria-hidden="true">⇄</span>`;
    $("impactLine").textContent = q.amount && q.out ? `${(q.impact * 100).toFixed(2)}% impact` : "";
    $("impactLine").className = "impact num " + (q.amount && q.out ? impactClass(q.impact) : "");
  } else { $("rateBtn").innerHTML = ""; $("impactLine").textContent = ""; }

  let facts = "";
  if (q.best) {
    const b = q.best, cp = b.p;
    const poolLink = (x) => `<a href="${solscan("account", x.address.toBase58())}" target="_blank" rel="noopener">${tokens.short(x.address)}</a>`;
    if (q.amount && q.out) {
      facts += fact("Minimum received", `${fmt(q.min, q.decOut)} ${esc(sym(sel.to))}`);
      facts += fact("Price impact", `${(q.impact * 100).toFixed(2)}%`, impactClass(q.impact));
    }
    if (cp) facts += fact("Pool fee (to liquidity providers)", `${b.fee / 100}%`, b.fee === 0 ? "good" : "");
    if (b.kind === "hop" && q.amount && b.midOut > b.mid) facts += fact(`Left in your wallet, at most`, `${fmt(b.midOut - b.mid, tokens.info(b.via).decimals ?? 9, 6)} ${esc(sym(b.via))}`);
    facts += fact("Platform fee", "0", "good");
    facts += fact("Slippage tolerance", `${settings.slip / 100}%`);
    const route_ = b.kind === "amm" ? `${esc(sym(cp.mintA))} / ${esc(sym(cp.mintB))} pool · ${poolLink(cp)}`
      : `${esc(sym(sel.from))} → ${esc(sym(b.via))} → ${esc(sym(sel.to))} · ${poolLink(cp)}, ${poolLink(b.p2)}`;
    facts += fact("Route", route_);
  }
  $("swapFacts").innerHTML = facts;
  $("more").hidden = !q.best;

  const go = $("swapGo");
  let label, ok = false, danger = false;
  if (!user) { label = "Connect a wallet"; ok = true; }
  else if (!sel.to) label = "Select a token";
  else if (!q.best) label = q.count ? "Pool is empty" : "No pool for this pair";
  else if (!q.amount) label = "Enter an amount";
  else if (q.amount > q.bal) label = `Insufficient ${sym(sel.from)}`;
  else if (!q.out) label = "Amount too small";
  else { ok = true; danger = q.impact > 0.15; label = danger ? "Swap anyway (high price impact)" : q.impact > 0.05 ? "Swap (high price impact)" : "Review swap"; }
  go.textContent = label; go.disabled = !ok; go.classList.toggle("danger", danger);

  const note = $("swapNote");
  if (sel.to && !q.best) note.innerHTML = `No pool trades ${esc(sym(sel.from))} for ${esc(sym(sel.to))} yet. <a href="#create" id="openThis">Open one</a> and earn its fees.`;
  else if (sel.to && !tokens.info(sel.to).verified) note.innerHTML = `<span class="warn">${esc(sym(sel.to))} isn't verified by Jupiter.</span> Check the mint <a href="${solscan("token", sel.to)}" target="_blank" rel="noopener">${tokens.short(sel.to)}</a> is the token you mean.`;
  else note.textContent = "";
  const link = $("openThis");
  if (link) link.onclick = () => { open.a = sel.from; open.b = sel.to; refreshOpenMints().then(renderOpen); };
}

// ------------------------------------------------------------------ rendering: pools

function renderPools() {
  const q = $("poolSearch").value.trim().toLowerCase();
  $("fAll").setAttribute("aria-pressed", !sel.mine); $("fMine").setAttribute("aria-pressed", sel.mine);
  const total = pools.reduce((s, p) => s + tvlOf(p), 0);
  $("statPools").textContent = pools.length.toLocaleString("en-US");
  $("statTvl").textContent = total ? dollars(total) : "–";
  const rows = pools.filter((p) => (!sel.mine || lpHeld(p) > 0n) && (!q ||
    [sym(p.mintA), sym(p.mintB), tokens.info(p.mintA).name, tokens.info(p.mintB).name, p.mintA.toBase58(), p.mintB.toBase58(), p.address.toBase58()]
      .some((s) => (s || "").toLowerCase().includes(q))));
  if (!rows.length) {
    $("poolList").innerHTML = `<div class="empty-state">${!loadedOnce ? "Loading pools…" : sel.mine ? (user ? "You have no liquidity in any pool yet." : "Connect a wallet to see your positions.") : pools.length ? "No pool matches your search." : "No pools yet. Open the first one."}</div>`;
    return;
  }
  const head = `<div class="prow headrow"><span>Pool</span><span>Liquidity</span><span>Price</span><span>Reserves</span><span>Your share</span><span></span></div>`;
  $("poolList").innerHTML = head + rows.map((p) => {
    const k = p.address.toBase58();
    const ia = tokens.info(p.mintA), ib = tokens.info(p.mintB);
    const tvl = tvlOf(p);
    const ea = p.resA + (p.virtA ?? 0n), eb = p.resB + (p.virtB ?? 0n);
    const price = ea > 0n && eb > 0n ? `1 ${esc(sym(p.mintA))} = ${num(ratio(eb, p.decB, ea, p.decA))} ${esc(sym(p.mintB))}` : "empty";
    const h = lpHeld(p);
    const share = h > 0n && p.shares > 0n ? `<span class="chip mine">${((Number(h) / Number(p.shares)) * 100).toPrecision(3)}%</span>` : `<span style="color:var(--ink-3)">–</span>`;
    return `<div class="prow">
      <div class="pair"><span class="pairicons">${icon(ia)}${icon(ib)}</span><div><b>${esc(sym(p.mintA))} / ${esc(sym(p.mintB))} <span class="chip">${p.fee / 100}%</span></b><small><a href="${solscan("account", p.address.toBase58())}" target="_blank" rel="noopener">${tokens.short(p.address)}</a></small></div></div>
      <div class="num"><span class="k">Liquidity</span>${tvl ? dollars(tvl) : "–"}</div>
      <div class="num"><span class="k">Price</span>${price}</div>
      <div class="num" style="font-size:14px"><span class="k">Reserves</span>${fmt(p.resA, p.decA, 2)} ${esc(sym(p.mintA))}<br>${fmt(p.resB, p.decB, 2)} ${esc(sym(p.mintB))}</div>
      <div><span class="k">Your share</span>${share}</div>
      <div class="acts">${c ? `<button class="act primary" type="button" data-swap="${k}">Trade</button>` : `<button class="act" type="button" data-swap="${k}">Swap</button><button class="act primary" type="button" data-manage="${k}">${h > 0n ? "Manage" : "Add liquidity"}</button>`}</div>
    </div>`;
  }).join("");
  guardIcons($("poolList"));
}

// ------------------------------------------------------------------ rendering: manage (deposit / withdraw)

function renderManage() {
  const p = poolAt(sel.manage);
  if (!p) return;
  $("mgTitle").innerHTML = `<span class="pairicons" style="vertical-align:-6px;margin-right:8px">${icon(tokens.info(p.mintA))}${icon(tokens.info(p.mintB))}</span>${esc(sym(p.mintA))} / ${esc(sym(p.mintB))} · ${p.fee / 100}%`;
  guardIcons($("mgTitle"));
  const h = lpHeld(p);
  const mine = h > 0n ? amm.withdrawQuote(p, h) : null;
  $("mgFacts").innerHTML = fact("Reserves", `${fmt(p.resA, p.decA, 2)} ${esc(sym(p.mintA))} + ${fmt(p.resB, p.decB, 2)} ${esc(sym(p.mintB))}`)
    + (mine ? fact("Your position", `${fmt(mine.outA, p.decA)} ${esc(sym(p.mintA))} + ${fmt(mine.outB, p.decB)} ${esc(sym(p.mintB))}`) : "");
  $("tabDep").setAttribute("aria-selected", sel.tab === "dep"); $("tabWd").setAttribute("aria-selected", sel.tab === "wd");
  $("depPane").hidden = sel.tab !== "dep"; $("wdPane").hidden = sel.tab !== "wd";
  $("depALab").textContent = sym(p.mintA); $("depBLab").textContent = sym(p.mintB);
  const balA = spendable(p, "A"), balB = spendable(p, "B");
  $("depABal").textContent = user ? fmt(balA, p.decA) : "–"; $("depBBal").textContent = user ? fmt(balB, p.decB) : "–";
  const a = parseUnits($("depA").value, p.decA), b = parseUnits($("depB").value, p.decB);
  const dep = $("depGo"); let facts = "";
  if (a && b) {
    const q = amm.depositQuote(p, a, b);
    facts += fact("You deposit", `${fmt(q.payA, p.decA)} ${esc(sym(p.mintA))} + ${fmt(q.payB, p.decB)} ${esc(sym(p.mintB))}`);
    facts += p.shares > 0n ? fact("Your share after", `${((Number(q.shares + h) / Number(p.shares + q.shares)) * 100).toPrecision(3)}%`) : fact("First deposit", "sets the price", "warn");
    dep.disabled = !(user && q.shares > 0n && q.payA <= balA && q.payB <= balB);
    dep.textContent = !user ? "Connect a wallet" : q.payA > balA ? `Insufficient ${sym(p.mintA)}` : q.payB > balB ? `Insufficient ${sym(p.mintB)}` : q.shares === 0n ? "Amount too small" : "Deposit";
  } else { dep.disabled = !!user; dep.textContent = user ? "Enter an amount" : "Connect a wallet"; }
  $("depFacts").innerHTML = facts;
  $("wdBal").textContent = user ? fmt(h, 9) : "–";
  const s = parseUnits($("wdAmt").value, 9), wd = $("wdGo");
  if (s) {
    const q = amm.withdrawQuote(p, s);
    $("wdFacts").innerHTML = fact("You receive", `${fmt(q.outA, p.decA)} ${esc(sym(p.mintA))} + ${fmt(q.outB, p.decB)} ${esc(sym(p.mintB))}`)
      + fact("At least", `${fmt(amm.atLeast(q.outA, settings.slip), p.decA)} + ${fmt(amm.atLeast(q.outB, settings.slip), p.decB)}`);
    wd.disabled = !(user && s <= h); wd.textContent = !user ? "Connect a wallet" : s > h ? "More than you hold" : "Withdraw";
  } else { $("wdFacts").innerHTML = ""; wd.disabled = !!user; wd.textContent = user ? "Enter an amount" : "Connect a wallet"; }
  if (!user) dep.disabled = wd.disabled = false;
}

// ------------------------------------------------------------------ rendering: create

async function refreshOpenMints() {
  const ms = [open.a, open.b].filter(Boolean);
  const infos = ms.length ? await connection.getMultipleAccountsInfo(ms.map((m) => new PublicKey(m))).catch(() => ms.map(() => null)) : [];
  open.infoA = open.a ? infos[0] : null;
  open.infoB = open.b ? infos[open.a ? 1 : 0] : null;
  await tokens.lookup(ms); await tokens.prices(ms);
  await refreshBalances().catch(() => {});
}

function renderOpen() {
  const go = $("openGo");
  tokenButton($("openABtn"), open.a, "First token");
  tokenButton($("openBBtn"), open.b, "Second token");
  for (const b of $("openTiers").querySelectorAll("button")) b.setAttribute("aria-pressed", Number(b.dataset.fee) === open.fee);
  const ca = open.a ? tokens.poolable(open.infoA) : null, cb = open.b ? tokens.poolable(open.infoB) : null;
  const checks = [];
  for (const [m, c] of [[open.a, ca], [open.b, cb]]) {
    if (!m || !c) continue;
    if (!c.ok) checks.push(`<div class="bad">${esc(sym(m))} can't be pooled: ${esc(c.why)}.</div>`);
    else if (!tokens.info(m).verified) checks.push(`<div class="warn">${esc(sym(m))} isn't verified by Jupiter. Check <a href="${solscan("token", m)}" target="_blank" rel="noopener">${tokens.short(m)}</a> is the token you mean.</div>`);
  }
  const existing = open.a && open.b ? pools.filter((p) => [key(p.mintA), key(p.mintB)].sort().join() === [open.a, open.b].sort().join()) : [];
  if (existing.length) {
    const same = existing.find((p) => p.fee === open.fee);
    checks.push(`<div>${existing.length === 1 ? "A pool" : `${existing.length} pools`} of this pair already exist${existing.length === 1 ? "s" : ""}${same ? ", one with this fee" : ""}. <button type="button" id="provideInstead">Add liquidity to ${same ? "it" : "one"} instead</button></div>`);
  }
  $("openChecks").innerHTML = checks.join("");
  const pi = $("provideInstead");
  if (pi) pi.onclick = () => openManage((existing.find((x) => x.fee === open.fee) || existing[0]).address.toBase58());

  const decA = ca?.ok ? ca.decimals : null, decB = cb?.ok ? cb.decimals : null;
  $("openALab").textContent = open.a ? sym(open.a) : "A";
  $("openBLab").textContent = open.b ? sym(open.b) : "B";
  const balA = open.a && open.infoA ? spendableOf(open.a, open.infoA.owner) : 0n;
  const balB = open.b && open.infoB ? spendableOf(open.b, open.infoB.owner) : 0n;
  $("openABal").textContent = user && decA != null ? fmt(balA, decA) : "–";
  $("openBBal").textContent = user && decB != null ? fmt(balB, decB) : "–";
  const x = parseUnits($("openAmtA").value, decA), y = parseUnits($("openAmtB").value, decB);
  $("openAUsd").innerHTML = x ? usdText(x, decA, open.a) || "&nbsp;" : "&nbsp;";
  $("openBUsd").innerHTML = y ? usdText(y, decB, open.b) || "&nbsp;" : "&nbsp;";
  const pa = open.a ? tokens.info(open.a).usd : null, pb = open.b ? tokens.info(open.b).usd : null;
  const market = pa && pb ? pa / pb : null;
  let box = "";
  if (decA != null && decB != null) {
    if (x && y) {
      const pr = ratio(y, decB, x, decA);
      box += `<div class="line"><span>Opening price</span><b>1 ${esc(sym(open.a))} = ${num(pr)} ${esc(sym(open.b))}</b></div>`;
      if (market) {
        const off = pr / market - 1;
        box += `<div class="line"><span>Market (Jupiter)</span><b>1 ${esc(sym(open.a))} = ${num(market)} ${esc(sym(open.b))}</b></div>`;
        box += `<div class="line ${Math.abs(off) > 0.02 ? "off" : "close"}">${Math.abs(off) > 0.02 ? `${(Math.abs(off) * 100).toFixed(1)}% ${off > 0 ? "above" : "below"} the market: arbitrage would trade it back at your expense.` : "Within 2% of the market price."}</div>`;
      } else box += `<div class="line">No market price is known for ${pa ? esc(sym(open.b)) : esc(sym(open.a))}: make sure this is the price you mean.</div>`;
    } else if (market) box += `<div class="line"><span>Market (Jupiter)</span><b>1 ${esc(sym(open.a))} = ${num(market)} ${esc(sym(open.b))}</b></div>`;
    if (market && x) box += `<button type="button" id="matchMarket">Set ${esc(sym(open.b))} to the market price</button>`;
  }
  $("openPrice").innerHTML = box; $("openPrice").hidden = !box;
  const mm = $("matchMarket");
  if (mm) mm.onclick = () => { $("openAmtB").value = plain(BigInt(Math.round((Number(x) / 10 ** decA) * market * 10 ** decB)), decB); renderOpen(); };
  let facts = "";
  if (x && y) {
    const s = amm.firstShares(x, y);
    facts += fact("LP tokens for you", fmt(s > amm.LOCKED ? s - amm.LOCKED : 0n, 9));
    if (pa && pb) facts += fact("Deposit value", dollars((Number(x) / 10 ** decA) * pa + (Number(y) / 10 ** decB) * pb));
  }
  facts += fact("Rent kept in the pool's accounts", "≈ 0.009 SOL");
  $("openFacts").innerHTML = facts;
  for (const li of $("openSteps").children) li.className = open.opened ? (li.dataset.s === "1" ? "done" : "now") : (li.dataset.s === "1" ? "now" : "");
  const ready = open.a && open.b && ca?.ok && cb?.ok && x && y && amm.firstShares(x, y) > amm.LOCKED;
  const enough = x <= balA && y <= balB;
  go.disabled = !(user && ready && enough);
  go.textContent = !user ? "Connect a wallet" : !open.a || !open.b ? "Select two tokens" : !(ca?.ok && cb?.ok) ? "Can't pool this token"
    : !(x && y) ? "Enter both deposits" : !enough ? `Insufficient ${x > balA ? sym(open.a) : sym(open.b)}`
    : amm.firstShares(x, y) <= amm.LOCKED ? "First deposit too small" : open.opened ? "Make the first deposit" : "Open the pool";
  if (!user) go.disabled = false;
}

function render() { renderSwap(); renderPools(); renderManage(); renderOpen(); }

// ------------------------------------------------------------------ views (#swap, #pools, #create)

function showView() {
  const views = ["swap", "pools", "create"];
  const v = views.includes(location.hash.slice(1)) ? location.hash.slice(1) : "swap";
  for (const id of views) $("view-" + id).hidden = id !== v;
  for (const a of document.querySelectorAll(".tabs a")) a.toggleAttribute("aria-current", a.dataset.view === v), a.dataset.view === v && a.setAttribute("aria-current", "page");
  if (v === "create" && !open.infoA) refreshOpenMints().then(renderOpen);
  scrollTo({ top: 0 });
}
addEventListener("hashchange", showView);

// ------------------------------------------------------------------ toasts and sending

function toast(title, text = "", kind = "", link = null, keep = false) {
  const t = document.createElement("div");
  t.className = `toast ${kind}`;
  t.innerHTML = `<b></b><span></span>`;
  t.querySelector("b").innerHTML = (kind === "busy" ? `<span class="spin"></span>` : "") + esc(title);
  t.querySelector("span").textContent = text;
  if (link) { const a = document.createElement("a"); a.href = link; a.target = "_blank"; a.rel = "noopener"; a.textContent = "View on Solscan ↗"; t.append(a); }
  $("toasts").append(t);
  if (!keep) setTimeout(() => t.remove(), kind === "bad" ? 12000 : 8000);
  return t;
}

async function run(button, label, build, after) {
  if (!user) { askWallet(); return false; }
  const was = button.textContent;
  button.disabled = true; button.textContent = "Confirm in your wallet…";
  const busy = toast(label, "Waiting for your wallet to sign", "busy", null, true);
  let ok = false;
  try {
    const built = await build();
    const sending = amm.send(connection, user, built, async (tx) => {
      const sig = await walletSign(tx);
      button.textContent = "Confirming…";
      busy.querySelector("span").textContent = "Sent. Waiting for the network to confirm";
      return sig;
    });
    const sig = await sending;
    busy.remove();
    toast(`${label}: done`, "", "ok", solscan("tx", sig));
    ok = true;
    if (after) await after(built);
  } catch (e) {
    busy.remove();
    const m = String(e?.message || e);
    toast(`${label} didn't go through`, /reject|denied|cancel/i.test(m) ? "You cancelled it in your wallet." : amm.explain(e), "bad");
  } finally {
    button.textContent = was;
    held = null;
    await loadPools();
  }
  return ok;
}

// ------------------------------------------------------------------ swap actions

setUpPicker();
const choose = (title, not) => pickToken({ title, wallet: user ? heldTokens : null, not });

$("swapInBtn").onclick = async () => { const m = await choose("You pay", ""); if (!m) return; if (m === sel.to) sel.to = sel.from; sel.from = m; await tokens.prices([m]); renderSwap(); };
$("swapOutBtn").onclick = async () => { const m = await choose("You receive", ""); if (!m) return; if (m === sel.from) sel.from = sel.to || SOL; sel.to = m; await tokens.prices([m]); renderSwap(); };
$("swapFlip").onclick = () => {
  if (!sel.to) return;
  const out = $("swapOut").value;
  [sel.from, sel.to] = [sel.to, sel.from];
  $("swapIn").value = out ? out.replace(/,/g, "") : "";
  renderSwap();
};
$("swapIn").oninput = (e) => { e.target.value = e.target.value.replace(/[^0-9.,]/g, ""); renderSwap(); };
const setFraction = (num_, den) => {
  if (!user) { askWallet(); return; }
  const q = quote();
  if (q.decIn != null) { $("swapIn").value = plain((q.bal * num_) / den, q.decIn); renderSwap(); }
};
$("swapMax").onclick = () => setFraction(1n, 1n);
$("swapHalf").onclick = () => setFraction(1n, 2n);
$("rateBtn").onclick = () => { sel.inverted = !sel.inverted; renderSwap(); };

/** The swap the review shows, sent as it is: its route, amount and minimum. */
let reviewed = null;
$("swapGo").onclick = () => {
  if (!user) { askWallet(); return; }
  const q = quote();
  if (!q.best || !q.amount || !q.out) return;
  reviewed = { q, from: sel.from, to: sel.to };
  $("rvIn").textContent = fmt(q.amount, q.decIn);
  $("rvOut").textContent = fmt(q.out, q.decOut);
  $("rvInTok").innerHTML = icon(tokens.info(sel.from)) + esc(sym(sel.from));
  $("rvOutTok").innerHTML = icon(tokens.info(sel.to)) + esc(sym(sel.to));
  guardIcons($("reviewDialog"));
  const rate = `1 ${esc(sym(sel.from))} = ${num(ratio(q.out, q.decOut, q.amount, q.decIn))} ${esc(sym(sel.to))}`;
  $("rvFacts").innerHTML = fact("Rate", rate) + fact("Minimum received", `${fmt(q.min, q.decOut)} ${esc(sym(sel.to))}`)
    + fact("Price impact", `${(q.impact * 100).toFixed(2)}%`, impactClass(q.impact))
    + (q.best.p ? fact("Pool fee", `${q.best.p.fee / 100}%`) : "") + fact("Platform fee", "0", "good")
    + (usdOf(q.out, q.decOut, sel.to) ? fact("Value", "≈ " + dollars(usdOf(q.out, q.decOut, sel.to))) : "");
  $("rvGo").classList.toggle("danger", q.impact > 0.15);
  $("rvGo").textContent = q.impact > 0.15 ? "Confirm anyway" : "Confirm swap";
  $("reviewDialog").showModal();
};
$("rvGo").onclick = () => {
  $("reviewDialog").close();
  const r = reviewed; reviewed = null;
  if (!r) return;
  const q = r.q, b = q.best;
  // through a pool: when the reviewed route would now pay less than its minimum, the price has moved
  if (b.p) {
    const p = poolAt(b.p.address.toBase58());
    const p2 = b.p2 ? poolAt(b.p2.address.toBase58()) : null;
    const now = !p ? 0n : b.kind === "amm" ? amm.poolSwapOut(p, b.aToB, q.amount)
      : !p2 || amm.poolSwapOut(p, b.aToB, q.amount) < b.mid ? 0n : amm.poolSwapOut(p2, b.aToB2, b.mid);
    if (now < q.min) { toast("The price moved", "The swap you reviewed would now pay less than its minimum. Review it again.", "bad"); renderSwap(); return; }
  }
  run($("swapGo"), `Swap ${sym(r.from)} → ${sym(r.to)}`, () => buildSwap(q), () => { $("swapIn").value = ""; });
};

// slippage
function renderSlip() {
  for (const b of $("slipPresets").querySelectorAll("button")) b.setAttribute("aria-pressed", Number(b.dataset.v) === settings.slip);
  const custom = ![10, 50, 100].includes(settings.slip);
  $("slipCustom").value = custom ? settings.slip / 100 : "";
  $("slipWarn").textContent = settings.slip > 300 ? "High tolerance: a swap can land at a much worse price." : settings.slip < 10 ? "Very low tolerance: swaps may fail." : "";
  $("slipWarn").className = "sub " + (settings.slip > 300 ? "warn" : "");
}
const setSlip = (v) => { settings.slip = Math.max(1, Math.min(5000, v)); store.set("amm.slip", settings.slip); renderSlip(); render(); };
$("slipBtn").onclick = () => { renderSlip(); $("slipDialog").showModal(); };
$("slipPresets").onclick = (e) => { const b = e.target.closest("button"); if (b) setSlip(Number(b.dataset.v)); };
$("slipCustom").oninput = (e) => { const v = Math.round(Number(e.target.value) * 100); if (v > 0) { settings.slip = Math.max(1, Math.min(5000, v)); store.set("amm.slip", settings.slip); render(); for (const b of $("slipPresets").querySelectorAll("button")) b.setAttribute("aria-pressed", "false"); } };

// ------------------------------------------------------------------ pool actions

/** A pool by its address: the list is re-read and re-sorted, so a position would name another pool after. */
const poolAt = (a) => (a ? pools.find((p) => p.address.toBase58() === a) : null);

function openManage(k, tab = "dep") {
  if (!poolAt(k)) return;
  sel.manage = k; sel.tab = tab;
  $("depA").value = $("depB").value = $("wdAmt").value = "";
  renderManage();
  $("manageDialog").showModal();
}
$("poolSearch").oninput = renderPools;
$("fAll").onclick = () => { sel.mine = false; renderPools(); };
$("fMine").onclick = () => { sel.mine = true; renderPools(); };
$("poolList").onclick = (e) => {
  const b = e.target.closest("button"); if (!b) return;
  if (b.dataset.swap) {
    const p = poolAt(b.dataset.swap); if (!p) return;
    sel.from = key(p.mintA); sel.to = key(p.mintB);
    location.hash = "#swap"; renderSwap();
  }
  if (b.dataset.manage) openManage(b.dataset.manage);
};
function follow(side) {
  const p = poolAt(sel.manage); if (!p || p.shares === 0n) { renderManage(); return; }
  if (side === "A") { const a = parseUnits($("depA").value, p.decA); $("depB").value = a ? plain((a * p.resB + p.resA - 1n) / p.resA, p.decB) : ""; }
  else { const b = parseUnits($("depB").value, p.decB); $("depA").value = b ? plain((b * p.resA + p.resB - 1n) / p.resB, p.decA) : ""; }
  renderManage();
}
$("depA").oninput = () => follow("A");
$("depB").oninput = () => follow("B");
$("depAMax").onclick = () => { const p = poolAt(sel.manage); if (p && user) { $("depA").value = plain(spendable(p, "A"), p.decA); follow("A"); } };
$("depBMax").onclick = () => { const p = poolAt(sel.manage); if (p && user) { $("depB").value = plain(spendable(p, "B"), p.decB); follow("B"); } };
$("wdAmt").oninput = renderManage;
document.querySelectorAll(".pcts button").forEach((b) => b.onclick = () => { const p = poolAt(sel.manage); if (p) { $("wdAmt").value = plain((lpHeld(p) * BigInt(b.dataset.p)) / 100n, 9); renderManage(); } });
$("tabDep").onclick = () => { sel.tab = "dep"; renderManage(); };
$("tabWd").onclick = () => { sel.tab = "wd"; renderManage(); };
$("depGo").onclick = () => {
  const p = poolAt(sel.manage); if (!p) return;
  if (!user) { askWallet(); return; }
  run($("depGo"), `Deposit to ${sym(p.mintA)} / ${sym(p.mintB)}`, () => {
    const a = parseUnits($("depA").value, p.decA), b = parseUnits($("depB").value, p.decB);
    const q = amm.depositQuote(p, a, b);
    return amm.depositTx(program, p, user, a, b, amm.atLeast(q.shares, settings.slip), settings.prio);
  }, () => { $("depA").value = $("depB").value = ""; });
};
$("wdGo").onclick = () => {
  const p = poolAt(sel.manage); if (!p) return;
  if (!user) { askWallet(); return; }
  run($("wdGo"), `Withdraw from ${sym(p.mintA)} / ${sym(p.mintB)}`, () => {
    const s = parseUnits($("wdAmt").value, 9);
    const q = amm.withdrawQuote(p, s);
    return amm.withdrawTx(program, p, user, s, amm.atLeast(q.outA, settings.slip), amm.atLeast(q.outB, settings.slip), settings.prio);
  }, () => { $("wdAmt").value = ""; });
};

// ------------------------------------------------------------------ create actions

$("openABtn").onclick = async () => { const m = await choose("First token", open.b || ""); if (!m) return; open.a = m; open.opened = null; await refreshOpenMints(); renderOpen(); };
$("openBBtn").onclick = async () => { const m = await choose("Second token", open.a || ""); if (!m) return; open.b = m; open.opened = null; await refreshOpenMints(); renderOpen(); };
$("openFlip").onclick = () => {
  [open.a, open.b] = [open.b, open.a]; [open.infoA, open.infoB] = [open.infoB, open.infoA];
  const xa = $("openAmtA").value; $("openAmtA").value = $("openAmtB").value; $("openAmtB").value = xa;
  open.opened = null; renderOpen();
};
$("openTiers").onclick = (e) => { const b = e.target.closest("button"); if (b) { open.fee = Number(b.dataset.fee); open.opened = null; renderOpen(); } };
for (const id of ["openAmtA", "openAmtB"]) $(id).oninput = () => renderOpen();
$("openAMax").onclick = () => { const c = tokens.poolable(open.infoA); if (user && c.ok) { $("openAmtA").value = plain(spendableOf(open.a, open.infoA.owner), c.decimals); renderOpen(); } };
$("openBMax").onclick = () => { const c = tokens.poolable(open.infoB); if (user && c.ok) { $("openAmtB").value = plain(spendableOf(open.b, open.infoB.owner), c.decimals); renderOpen(); } };
$("openGo").onclick = async () => {
  if (!user) { askWallet(); return; }
  const ca = tokens.poolable(open.infoA), cb = tokens.poolable(open.infoB);
  const x = parseUnits($("openAmtA").value, ca.decimals), y = parseUnits($("openAmtB").value, cb.decimals);
  if (!open.opened) {
    const ok = await run($("openGo"), "Open the pool", async () => {
      const built = await amm.openPoolTx(connection, program, user, new PublicKey(open.a), new PublicKey(open.b), open.fee, settings.prio);
      open.pending = built.pool; return built;
    }, async () => { open.opened = open.pending; });
    if (!ok) return;
    toast("Pool opened", "Now the first deposit, which sets its price.", "ok");
  }
  // at least the shares a first deposit gets: if someone else deposited first, at another price, this is refused
  const done = await run($("openGo"), "First deposit", () => amm.depositTx(program, open.opened, user, x, y, amm.atLeast(amm.firstShares(x, y) - amm.LOCKED, settings.slip), settings.prio));
  if (done) { open.opened = null; $("openAmtA").value = $("openAmtB").value = ""; renderOpen(); location.hash = "#pools"; }
};




// a shared link to a token: ?t=<mint> opens the swap from SOL to it
{
  const t = new URLSearchParams(location.search).get("t");
  if (t && /^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(t)) { sel.from = SOL; sel.to = t; loadedOnce = true; }
}

// ------------------------------------------------------------------ chrome: wallet, settings, theme, dialogs

$("connect").onclick = async () => {
  if (user) { try { await wallet.features["standard:disconnect"]?.disconnect(); } catch {} wallet = account = user = null; store.set("amm.wallet", ""); onWallet(); return; }
  askWallet();
};
for (const d of document.querySelectorAll("dialog")) {
  d.addEventListener("click", (e) => { if (e.target === d || e.target.closest("[data-close]")) d.close(); });
}
$("settings").onclick = () => { $("setRpc").value = settings.rpc; $("setPrio").value = settings.prio; $("settingsDialog").showModal(); };
$("setSave").onclick = () => {
  settings.rpc = $("setRpc").value.trim();
  settings.prio = Math.max(0, Math.round(Number($("setPrio").value) || 0));
  store.set("amm.rpc2", settings.rpc); store.set("amm.prio", settings.prio);
  connection = new Connection(rpcUrl(), "confirmed");
  $("settingsDialog").close();
  loadPools();
};
const root = document.documentElement;
$("theme").onclick = () => { root.dataset.theme = root.dataset.theme === "night" ? "blue" : "night"; store.set("theme", root.dataset.theme); };
addEventListener("scroll", () => $("nav").classList.toggle("scrolled", scrollY > 8), { passive: true });
const src = cfg.source || "https://github.com/gatherdotfan/launchpad";
$("trustSource").href = $("footSource").href = src;
if (program) {
  $("trustVerify").href = solscan("account", program.toBase58()) + "#programVerification";
  $("footProgram").href = solscan("account", program.toBase58());
}
$("feeDocs").href = src + "/blob/main/program/UPSTREAM-README.md#opening-a-pool-with-a-fee";

// ------------------------------------------------------------------ start

showView();
render();
tokens.lookup(tokens.POPULAR).then(() => tokens.prices([SOL])).then(render).catch(() => {});
loadPools();
setInterval(() => { if (document.visibilityState === "visible") loadPools(); }, 15000);
setTimeout(async () => {
  const last = store.get("amm.wallet", "");
  const w = usable().find((x) => x.name === last);
  if (!w) return;
  try {
    const r = await w.features["standard:connect"].connect({ silent: true });
    const acc = (r.accounts || w.accounts)[0];
    if (acc) { wallet = w; account = acc; user = new PublicKey(acc.address); onWallet(); }
  } catch {}
}, 400);
