// Cases for scripts/refine.sh that take the program's refusals: each of a sample of captured cases changed
// one way an attacker or a mistake would (instruction data altered or cut short, a signature or a write taken
// away, an account's owner, data or lamports changed, two accounts swapped).
//   node scripts/refine-mutate.mjs FROM TO [EACH=2] [SEED=1]
import { readdirSync, readFileSync, writeFileSync, mkdirSync } from "node:fs";

const [from, to, eachArg = "2", seedArg = "1"] = process.argv.slice(2);
const each = Number(eachArg);
let seed = Number(seedArg) >>> 0;
const rand = (n) => { seed = (seed * 1103515245 + 12345) >>> 0; return (seed >>> 16) % n; };

// protobuf, as far as the fixtures go: fields of varints and of bytes
function fields(b) {
  const out = []; let o = 0;
  const varint = () => { let v = 0n, s = 0n; for (;;) { const x = b[o++]; v |= BigInt(x & 0x7f) << s; s += 7n; if (x < 0x80) return v; } };
  while (o < b.length) {
    const key = Number(varint()); const n = key >> 3, kind = key & 7;
    if (kind === 0) out.push({ n, v: varint() });
    else if (kind === 2) { const len = Number(varint()); out.push({ n, b: b.subarray(o, o + len) }); o += len; }
    else throw new Error(`wire type ${kind}`);
  }
  return out;
}
function encode(fs) {
  const parts = [];
  const varint = (v) => { v = BigInt(v); const a = []; while (v >= 0x80n) { a.push(Number(v & 0x7fn) | 0x80); v >>= 7n; } a.push(Number(v)); return Buffer.from(a); };
  for (const f of fs) {
    if (f.b !== undefined) parts.push(varint((f.n << 3) | 2), varint(f.b.length), Buffer.from(f.b));
    else parts.push(varint(f.n << 3), varint(f.v));
  }
  return Buffer.concat(parts);
}

// (programs and their code are not the AMM's to be given wrong: a loader's accounts are left alone)
const loaders = ["02a8f6914e88a1b0e210153ef763ae2b00c2b93d16c124d2c0537a1004800000", "02a8f6914e88a16e395ae128948ffa695693376818dd47435221f3c600000000",
  "02a8f6914e88a16bbd2395855f6404d9b4f456b7821bb0145749428c00000000", "058784bf148ba4282fb012574888a9f153a07dadf765c0455c9a970380000000"];
const plain = (x) => !loaders.includes(Buffer.from(x.a.find((g) => g.n === 6)?.b ?? []).toString("hex"));

const mutations = [
  ["data", (ix) => { const d = Buffer.from(ix.find((f) => f.n === 5).b); if (d.length > 1) d[1 + rand(d.length - 1)] ^= 1 << rand(8); ix.find((f) => f.n === 5).b = d; }],
  ["short", (ix) => { const f = ix.find((f) => f.n === 5); f.b = f.b.subarray(0, Math.max(1, f.b.length - 1 - rand(8))); }],
  ["unsigned", (ix) => { const ms = ix.filter((f) => f.n === 4).map((f) => ({ f, m: fields(f.b) })).filter((x) => x.m.some((g) => g.n === 3 && g.v === 1n)); if (!ms.length) return false; const x = ms[rand(ms.length)]; x.f.b = encode(x.m.map((g) => (g.n === 3 ? { n: 3, v: 0n } : g))); }],
  ["readonly", (ix) => { const ms = ix.filter((f) => f.n === 4).map((f) => ({ f, m: fields(f.b) })).filter((x) => x.m.some((g) => g.n === 2 && g.v === 1n)); if (!ms.length) return false; const x = ms[rand(ms.length)]; x.f.b = encode(x.m.map((g) => (g.n === 2 ? { n: 2, v: 0n } : g))); }],
  ["owner", (ix) => { const as = ix.filter((f) => f.n === 3).map((f) => ({ f, a: fields(f.b) })).filter(plain).filter((x) => !x.a.some((g) => g.n === 4 && g.v === 1n)); if (!as.length) return false; const x = as[rand(as.length)]; const own = Buffer.alloc(32); own[rand(32)] = 1 + rand(255); x.f.b = encode(x.a.map((g) => (g.n === 6 ? { n: 6, b: own } : g))); }],
  ["account data", (ix) => { const as = ix.filter((f) => f.n === 3).map((f) => ({ f, a: fields(f.b) })).filter(plain).filter((x) => { const d = x.a.find((g) => g.n === 9); return d && d.b.length && !x.a.some((g) => g.n === 4 && g.v === 1n); }); if (!as.length) return false; const x = as[rand(as.length)]; x.f.b = encode(x.a.map((g) => { if (g.n !== 9) return g; const d = Buffer.from(g.b); d[rand(d.length)] ^= 1 << rand(8); return { n: 9, b: d }; })); }],
  ["lamports", (ix) => { const as = ix.filter((f) => f.n === 3).map((f) => ({ f, a: fields(f.b) })).filter(plain); if (!as.length) return false; const x = as[rand(as.length)]; x.f.b = encode(x.a.map((g) => (g.n === 2 ? { n: 2, v: BigInt(rand(3) === 0 ? 0 : rand(2_000_000_000)) } : g))); }],
  ["swapped", (ix) => { const ms = ix.filter((f) => f.n === 4); if (ms.length < 2) return false; const i = rand(ms.length); let j = rand(ms.length); if (i === j) j = (j + 1) % ms.length; const t = ms[i].b; ms[i].b = ms[j].b; ms[j].b = t; }],
];

mkdirSync(to, { recursive: true });
const files = readdirSync(from).filter((f) => f.endsWith(".fix")).sort();
let made = 0;
for (const name of files) {
  for (let k = 0; k < each; k++) {
    const top = fields(readFileSync(`${from}/${name}`));
    const ix = fields(top.find((f) => f.n === 2).b);
    const [label, mutate] = mutations[rand(mutations.length)];
    if (mutate(ix) === false) continue;
    writeFileSync(`${to}/${name.replace(".fix", "")}-${k}-${label.replace(" ", "_")}.fix`, encode([{ n: 2, b: encode(ix) }]));
    made++;
  }
}
console.log(`${made} cases from ${files.length}`);
