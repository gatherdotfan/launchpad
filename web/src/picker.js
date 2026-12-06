// The token picker: search by name, symbol or mint address; the tokens this page vouches for; the
// user's own, with balances. Every token shows whether Jupiter has verified it, and the start of its
// mint, so that a look-alike cannot pass for the real one.

import * as tokens from "./tokens.js";

const byId = (id) => document.getElementById(id);
const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));

function amount(units, decimals) {
  const x = Number(units) / 10 ** decimals;
  return x >= 1000 ? x.toLocaleString("en-US", { maximumFractionDigits: 0 }) : x >= 1 ? x.toLocaleString("en-US", { maximumFractionDigits: 3 }) : x.toPrecision(3);
}

/** A token's icon, or its first letter on a plain square when it has none (or the image fails). */
export function icon(t) {
  const letter = esc((t.symbol || "?").slice(0, 1));
  const u = tokens.iconOf(t);
  return u
    ? `<span class="ticon"><img alt="" src="${esc(u)}" loading="lazy" referrerpolicy="no-referrer" data-letter="${letter}"></span>`
    : `<span class="ticon blank">${letter}</span>`;
}

/** Icons that fail to load become their letter. */
export function guardIcons(root) {
  for (const img of root.querySelectorAll(".ticon img:not([data-guarded])")) {
    img.dataset.guarded = "1";
    img.addEventListener("error", () => { const s = img.parentElement; s.classList.add("blank"); s.textContent = img.dataset.letter; });
  }
}

function row(t, held) {
  const badges = [
    t.trusted ? "" : t.verified ? `<span class="badge ok" title="Verified by Jupiter">✓ verified</span>` : `<span class="badge warn" title="Jupiter has not verified this token">unverified</span>`,
    t.token2022 ? `<span class="badge">Token-2022</span>` : "",
    t.freezable && !t.trusted ? `<span class="badge" title="Its issuer can freeze accounts">freezable</span>` : "",
  ].join("");
  const usd = held && t.usd ? `<small>$${((Number(held.amount) / 10 ** held.decimals) * t.usd).toLocaleString("en-US", { maximumFractionDigits: 2 })}</small>` : "";
  const bal = held ? `<span class="tbal">${amount(held.amount, held.decimals)}${usd}</span>` : "";
  return `<button type="button" class="trow" data-mint="${esc(t.mint)}">${icon(t)}<span class="tname"><b>${esc(t.symbol || tokens.short(t.mint))}</b>${badges}<small>${esc(t.name || "")}${t.name ? " · " : ""}${tokens.short(t.mint)}</small></span>${bal}</button>`;
}

let resolveOpen = null;
let held = new Map();
let exclude = "";
let timer = null;

async function render(query) {
  const q = query.trim();
  const list = byId("pickList");
  if (!q) {
    const mine = [...held.values()].filter((h) => h.mint !== exclude);
    await tokens.lookup([...tokens.POPULAR, ...mine.map((h) => h.mint)]);
    if (byId("pickSearch").value.trim()) return;
    byId("pickPopular").innerHTML = tokens.POPULAR.filter((m) => m !== exclude).map((m) => {
      const t = tokens.info(m);
      return `<button type="button" class="chip-t" data-mint="${m}">${icon(t)}${esc(t.symbol)}</button>`;
    }).join("");
    list.innerHTML = mine.length
      ? `<div class="psec">Your tokens</div>` + mine.map((h) => row(tokens.info(h.mint), h)).join("")
      : `<div class="psec">Search for any token by name, symbol or mint address</div>`;
    guardIcons(byId("tokenDialog"));
    return;
  }
  list.innerHTML = `<div class="psec">Searching…</div>`;
  const found = (await tokens.search(q)).filter((t) => t.mint !== exclude);
  if (byId("pickSearch").value.trim() !== q) return;
  let html = found.slice(0, 40).map((t) => row(t, held.get(t.mint))).join("");
  if (!found.length && tokens.isAddress(q)) {
    html = `<button type="button" class="trow" data-mint="${esc(q)}"><span class="ticon blank">?</span><span class="tname"><b>${tokens.short(q)}</b><span class="badge warn">unlisted</span><small>Not in Jupiter's list: use this mint address as it is</small></span></button>`;
  }
  list.innerHTML = html || `<div class="psec">No token matches “${esc(q)}”</div>`;
  guardIcons(list);
}

/** Opens the picker; resolves with the chosen mint (a string), or null if it is closed. `wallet`, if
 * given, is called for the user's tokens; `not` is a mint not to offer (the other side's). */
export async function pickToken({ title = "Select a token", wallet = null, not = "" } = {}) {
  exclude = not;
  held = new Map();
  byId("pickTitle").textContent = title;
  byId("pickSearch").value = "";
  byId("pickPopular").innerHTML = "";
  byId("pickList").innerHTML = `<div class="psec">Loading…</div>`;
  byId("tokenDialog").showModal();
  byId("pickSearch").focus();
  const done = new Promise((r) => { resolveOpen = r; });
  if (wallet) {
    wallet().then((list) => {
      if (!list) return;
      held = new Map(list.map((h) => [h.mint, h]));
      if (!byId("pickSearch").value.trim()) render("");
    }).catch(() => {});
  }
  render("");
  return done;
}

function choose(mint) {
  const r = resolveOpen;
  resolveOpen = null;
  if (byId("tokenDialog").open) byId("tokenDialog").close();
  if (r) r(mint);
}

export function setUpPicker() {
  byId("pickSearch").oninput = () => { clearTimeout(timer); timer = setTimeout(() => render(byId("pickSearch").value), 250); };
  for (const id of ["pickList", "pickPopular"]) {
    byId(id).onclick = (e) => { const b = e.target.closest("[data-mint]"); if (b) choose(b.dataset.mint); };
  }
  byId("tokenDialog").onclick = (e) => { if (e.target === byId("tokenDialog")) choose(null); };
  byId("tokenDialog").addEventListener("close", () => { if (resolveOpen) choose(null); });
  byId("pickClose").onclick = () => choose(null);
}
