// The site in a real browser (Playwright's Chromium), driven as a person would: the home page, a launch with an
// image and a creator buy (clicking Launch twice), buys and sells on the curve, the creator's claim, the buy
// that graduates the coin, swaps, adding and removing liquidity, the burn and profile pages, and a reload.
// It signs with the site's built-in test wallet (a key in the browser), so the server must offer it: localnet,
// or devnet with DEV_WALLET=1. Every on-screen number it checks is compared with the chain; every console
// error, page error and failed API call is reported. Screenshots go to $SHOTS (default /tmp/launchpad-e2e).
//
//   BASE=http://localhost:8787 NETWORK=devnet RPC_URL=… LAUNCHPAD_STATE=local/.state-devnet \
//     ADMIN_KEYPAIR=… node local/e2e.mjs
import { mkdirSync } from "node:fs";
import { join } from "node:path";
import { chromium } from "playwright";
import { PublicKey, SystemProgram, Transaction } from "@solana/web3.js";
import * as lp from "@launchpad/sdk";
import { SOL, connect, keyOf, readState, sendWith, sleep } from "./lib.mjs";

const BASE = process.env.BASE || "http://localhost:8787";
const SHOTS = process.env.SHOTS || "/tmp/launchpad-e2e";
mkdirSync(SHOTS, { recursive: true });
const st = readState();
const connection = connect();
const program = new PublicKey(st.program);
const tester = keyOf("e2e");
let passed = 0, failed = 0, shot = 0;
const check = (what, ok, detail = "") => { ok ? passed++ : failed++; console.log(`${ok ? "  ok " : "  FAIL"} ${what}${!ok && detail !== "" ? "  — " + detail : ""}`); };
const problems = [];
let blocking = false; // the test itself is failing a request: its errors are not the page's

// fund the test wallet: the creator buy, the buys to graduation, swaps, liquidity, rent and fees
const cfg = await lp.fetchConfig(connection, program);
{
  const want = cfg.graduationSol * 2n + SOL / 5n;
  const has = BigInt(await connection.getBalance(tester.publicKey));
  if (has < want) await sendWith(connection, keyOf("admin"), new Transaction().add(SystemProgram.transfer({ fromPubkey: keyOf("admin").publicKey, toPubkey: tester.publicKey, lamports: want - has })));
}
console.log(`test wallet ${tester.publicKey.toBase58()}, ${Number(await connection.getBalance(tester.publicKey)) / 1e9} SOL`);

const browser = await chromium.launch();
const ctx = await browser.newContext({ viewport: { width: 1280, height: 900 } });
await ctx.addInitScript((k) => { localStorage.setItem("lp.devkey", k); localStorage.setItem("lp.usedev", "1"); }, Buffer.from(tester.secretKey).toString("base64"));
const page = await ctx.newPage();
page.on("console", (m) => { if (m.type() === "error" && !blocking) problems.push(`console: ${m.text()}`); });
page.on("pageerror", (e) => problems.push(`page error: ${e.message}`));
page.on("requestfailed", (r) => { if (r.url().startsWith(BASE) && !blocking && r.failure()?.errorText !== "net::ERR_ABORTED") /* a reload's */ problems.push(`request failed: ${r.url()} ${r.failure()?.errorText}`); });
page.on("response", (r) => { if (r.url().startsWith(BASE) && r.status() >= 400) problems.push(`HTTP ${r.status()}: ${r.request().method()} ${r.url()}`); });
const snap = async (name) => page.screenshot({ path: join(SHOTS, `${String(++shot).padStart(2, "0")}-${name}.png`), fullPage: true });
const $ = (id) => page.locator("#" + id);
/** Waits for the toast of `label` to end: true if it went through, else the error it showed. */
async function outcome(label, timeout = 90_000) {
  const t = page.locator("#toasts .toast:not(.busy)", { hasText: label }).last();
  await t.waitFor({ timeout });
  const cls = await t.getAttribute("class");
  await sleep(3000); // the page reads the chain again after an action: let it settle before the next
  return cls.includes("ok") ? true : (await t.innerText()).replace(/\s+/g, " ");
}
const api = async (path) => (await fetch(BASE + path)).json();
const poolApi = async (addr) => api(`/api/pool/${addr}`);
const tokenBal = async (mint) => {
  const a = await connection.getAccountInfo(lp.ataOf(tester.publicKey, mint, lp.TOKEN_2022));
  return a ? a.data.readBigUInt64LE(64) : 0n;
};
const units = (s) => BigInt(Math.round(Number(String(s).replace(/[^0-9.]/g, "")) * 1e6));
/** While an action confirms, the button must stay disabled through the page's periodic refresh. */
async function staysLocked(button, label) {
  await sleep(5500); // past one refresh (every 4 s)
  const busy = await page.locator("#toasts .toast.busy", { hasText: label }).count();
  if (!busy) return true; // it already ended
  return await $(button).isDisabled();
}

try {
  console.log("Home");
  await page.goto(BASE);
  await page.locator("#feed a").first().waitFor({ timeout: 30_000 });
  const pools = (await api("/api/pools")).pools.filter((p) => p.kind === "launch");
  check("the home page lists every launch", (await page.locator("#feed a").count()) === pools.length, `${await page.locator("#feed a").count()} vs ${pools.length}`);
  check("and counts them", (await $("hCoins").innerText()).trim() === String(pools.length));
  check("the test wallet is connected", (await $("connect").innerText()).includes(tester.publicKey.toBase58().slice(0, 4)));
  await snap("home");

  console.log("Launch");
  await page.goto(BASE + "/#/launch");
  const png = Buffer.from("iVBORw0KGgoAAAANSUhEUgAAAAgAAAAICAIAAABLbSncAAAAEklEQVR4nGP4X8GAFWEXHbQSAOGkXcFq3LySAAAAAElFTkSuQmCC", "base64");
  await $("lImage").setInputFiles({ name: "e2e.png", mimeType: "image/png", buffer: png });
  const stamp = Date.now().toString(36).slice(-4).toUpperCase();
  await $("lName").fill(`E2E Test ${stamp}`);
  await $("lSymbol").fill(`E2E${stamp}`);
  await $("lDesc").fill("A coin made by the browser test.");
  await $("lDev").fill("0.005");
  await sleep(300);
  check("the creator buy is quoted", /tokens/.test(await $("lDevOut").innerText()), await $("lDevOut").innerText());
  await snap("launch-form");
  const before = (await api("/api/pools")).pools.length;
  await $("lGo").click();
  await $("lGo").click({ force: true, timeout: 2000 }).catch(() => {}); // a second, impatient click
  const launched = await outcome("Launch", 180_000);
  check("the launch went through", launched === true, String(launched));
  await page.waitForURL(/#\/t\//, { timeout: 30_000 });
  const poolAddr = page.url().split("#/t/")[1];
  await sleep(10_000);
  const mine = (await api("/api/pools")).pools.filter((p) => p.meta.symbol === `E2E${stamp}`);
  check("one click, one coin (the second click did nothing)", mine.length === 1, `${mine.length} coins, ${(await api("/api/pools")).pools.length - before} new pools`);
  let p = await poolApi(poolAddr);
  // with Pinata the metadata is on IPFS; a network that blocks the gateway leaves the server without the image
  check("the coin has its name, and its image and description (or their IPFS address)", p.meta.name === `E2E Test ${stamp}` &&
    ((p.meta.image !== "" && p.meta.description !== "") || /\/ipfs\/[A-Za-z0-9]{46,}$/.test(p.meta.uri)), JSON.stringify(p.meta).slice(0, 200));
  const mint = new PublicKey(p.mintA);
  check("the creator buy's tokens arrived", (await tokenBal(mint)) > 0n);
  await snap("token-after-launch");

  console.log("The curve");
  // wait out the launch surcharge
  while (BigInt(await connection.getSlot()) < BigInt(p.launchSlot) + BigInt(p.snipeSlots)) await sleep(1000);
  await page.reload();
  await $("tradeIn").waitFor();
  await $("tradeIn").fill("0.05");
  await sleep(500);
  const quoted = units(await page.locator("#tradeFacts div", { hasText: "You receive" }).locator("b").innerText());
  let bal0 = await tokenBal(mint);
  await $("tradeGo").click();
  check("the Buy button stays locked while the buy confirms", await staysLocked("tradeGo", "Buy"));
  const bought = await outcome("Buy");
  check("a buy goes through", bought === true, String(bought));
  const got = (await tokenBal(mint)) - bal0;
  check("it got what the page quoted (to the token shown)", got / 1_000_000n === quoted / 1_000_000n || (got - quoted < 1_000_000n && quoted - got < 1_000_000n), `${got} vs ${quoted}`);
  await snap("after-buy");

  await $("sideSell").click();
  await $("tradeHalf").click();
  await sleep(500);
  bal0 = await tokenBal(mint);
  const selling = units(await $("tradeIn").inputValue());
  await $("tradeGo").click();
  const sold = await outcome("Sell");
  check("a sale goes through", sold === true, String(sold));
  check("it sold the amount entered", bal0 - (await tokenBal(mint)) === selling, `${bal0 - (await tokenBal(mint))} vs ${selling}`);
  await snap("after-sell");

  console.log("The creator's fees");
  await page.reload();
  await page.locator("#claimGo").waitFor({ timeout: 20_000 });
  p = await poolApi(poolAddr);
  await sleep(5000); // a refresh, which reads the pool from the chain
  const shown = Number(/([0-9.]+) SOL to claim/.exec(await $("tkClaim").innerText())?.[1]);
  const owed = Number((await lp.fetchPool(connection, new PublicKey(poolAddr))).creatorOwed) / 1e9;
  check("the page shows the fees owed (the chain's)", Math.abs(shown - owed) < 1e-9, `${shown} vs ${owed}`);
  await page.locator("#claimGo").click();
  const claimed = await outcome("Claim");
  check("the claim goes through", claimed === true, String(claimed));
  await sleep(8000);
  check("and nothing is owed after", (await lp.fetchPool(connection, new PublicKey(poolAddr))).creatorOwed === 0n);

  console.log("Graduation");
  await page.reload();
  await $("sideBuy").click();
  const chain = await lp.fetchPool(connection, new PublicKey(poolAddr));
  const enough = ((chain.graduationSol - chain.resB) * 12n) / 10n;
  await $("tradeIn").fill((Number(enough) / 1e9).toFixed(4));
  await sleep(500);
  check("the page says this buy fills the curve", (await $("tradeFacts").innerText()).includes("fills the curve"), await $("tradeFacts").innerText());
  await snap("filling-buy");
  await $("tradeGo").click();
  const filled = await outcome("Buy");
  check("the filling buy goes through", filled === true, String(filled));
  check("and the coin graduated", (await lp.fetchPool(connection, new PublicKey(poolAddr))).phase === "amm");
  await sleep(9000);
  await page.reload();
  await sleep(2000);
  check("the page shows it trading in its pool", (await $("tradeVenue").innerText()).trim().toLowerCase() === "pool", await $("tradeVenue").innerText());
  await snap("graduated");

  console.log("The pool");
  await $("tradeIn").fill("0.02");
  await sleep(500);
  await $("tradeGo").click();
  const swapped = await outcome("Buy");
  check("a swap in goes through", swapped === true, String(swapped));
  await $("sideSell").click();
  await $("tradeHalf").click();
  await $("tradeGo").click();
  const swappedOut = await outcome("Sell");
  check("a swap out goes through", swappedOut === true, String(swappedOut));
  await page.reload();
  await $("depSol").waitFor();
  await $("depSol").fill("0.01");
  await sleep(800);
  check("the deposit is planned", (await $("depFacts").innerText()).includes("share"), await $("depFacts").innerText());
  await $("depGo").click();
  const dep = await outcome("Add liquidity");
  check("adding liquidity goes through", dep === true, String(dep));
  await sleep(3000);
  await $("tabWd").click();
  await page.locator("#wdPane [data-p='100']").click();
  await sleep(500);
  await $("wdGo").click();
  const wd = await outcome("Remove liquidity");
  check("removing it goes through", wd === true, String(wd));
  await snap("after-liquidity");

  console.log("An unfinished launch");
  {
    // the coin's accounts are created, then the launch never reaches the network (as if refused in the wallet)
    await page.goto(BASE + "/#/launch");
    await $("lImage").setInputFiles({ name: "e2e.png", mimeType: "image/png", buffer: png });
    const sym = `E2F${stamp}`;
    await $("lName").fill(`E2E Finish ${stamp}`);
    await $("lSymbol").fill(sym);
    await $("lDev").fill("");
    let sends = 0;
    await page.route("**/api/rpc", (route) => {
      const body = route.request().postDataJSON();
      if (body?.method === "sendTransaction" && ++sends === 2) { blocking = true; return route.abort(); }
      return route.continue();
    });
    await $("lGo").click();
    const first = await outcome("Launch", 180_000);
    await page.unroute("**/api/rpc");
    blocking = false;
    check("a launch whose second transaction is lost fails", first !== true, String(first));
    await page.reload();
    await page.locator("#pendGo").waitFor({ timeout: 20_000 });
    check("the launch page offers to finish it", (await $("lPending").innerText()).includes(sym));
    await snap("unfinished-launch");
    await page.locator("#pendGo").click();
    const finished = await outcome("Launch", 180_000);
    check("finishing it goes through", finished === true, String(finished));
    await page.waitForURL(/#\/t\//, { timeout: 40_000 });
    const addr = page.url().split("#/t/")[1];
    const fp = await lp.fetchPool(connection, new PublicKey(addr));
    check("on the accounts made the first time, now a launch", fp.phase === "curve" && fp.creator.equals(tester.publicKey));
    await page.goto(BASE + "/#/launch");
    await sleep(1500);
    check("and the offer is gone", await $("lPending").isHidden());
  }

  console.log("The other pages");
  await page.goto(BASE + "/#/burn");
  await sleep(3000);
  const s = await api("/api/stats");
  check("the burn page shows the buyback count", (await $("bCount").innerText()).trim() === String(s.config.buybacks));
  await snap("burn");
  await page.goto(BASE + "/#/me");
  await sleep(3000);
  check("the profile lists the test launch", (await $("meList").innerText()).includes(`E2E${stamp}`));
  await snap("me");
  await page.reload();
  await sleep(2000);
  check("after a reload the wallet is still connected", (await $("connect").innerText()).includes(tester.publicKey.toBase58().slice(0, 4)));
} catch (e) {
  failed++;
  console.log(`  FAIL the run stopped: ${e.message.split("\n")[0]}`);
  await snap("stopped").catch(() => {});
} finally {
  await browser.close();
}

const seen = [...new Set(problems)];
console.log(`\n${seen.length ? seen.length + " problems in the page:\n  " + seen.join("\n  ") : "no console errors, page errors or failed API calls"}`);
console.log(`${passed} passed, ${failed} failed; screenshots in ${SHOTS}`);
process.exit(failed || seen.length ? 1 : 0);
