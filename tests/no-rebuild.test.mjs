// LIVE_COPY with PROFILE_COPIES and PROFILE_SLICES_LATE: no opening of a profile, no GET /api/problems and no home page builds the ledger (about 300 MB
// for the 128 a Worker may hold: 503, error 1102) while there is a copy, whatever its age; what they show is dated when it is old, and points never
// read lower. Without any copy they do as before the switches: the ledger is built, never a refusal. Real app/a/[handle]/page.tsx, app/api/problems/route.ts and lib/ modules; KV, the data centres' caches and the database in memory.
// Run: node --experimental-strip-types --no-warnings --test tests/no-rebuild.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { fileURLToPath } from "node:url";
import test, { beforeEach } from "node:test";
import ts from "typescript";

const root = new URL("../", import.meta.url), g = globalThis;
const STUBS = {
  "cloudflare:workers": "export const env = globalThis.__env; export function waitUntil(p) { globalThis.__pending.push(p.catch(() => {})); }",
  "server-only": "",
  "next/server": "export class NextResponse extends Response {} export const NextRequest = Request;",
  "next/navigation": "export const notFound = () => { throw new Error('404'); }; export const redirect = (to) => { throw new Error('to ' + to); };",
  "@/lib/biology": "export const biologyProblem = () => null;",
  "@/lib/deskd1": "export const bioLeaseId = () => '', d1Api = null, d1CreditBatch = null, isBioLease = () => false; export class D1Refused extends Error {}",
  "@/lib/catalog": "export const SETTLED = [], META = {}; export const getProblem = (id) => (id.includes('.R') ? undefined : { id, title: id, kind: 'open', difficulty: 30, fields: [], source: 'demo' }); export const withExcerpts = async (x) => x, getFullMany = async (x) => x, search = async () => ({ total: 1, items: [getProblem('Demo1.demo_1')] });",
  "@/lib/supporters": "export const getSupporters = async () => new Map();",
  "@/lib/auth": "export const socialLinks = async () => null;",
  "@/lib/follow": "export const followEnabled = () => false;",
  "@/lib/otherprs": "export const othersOf = async () => null;",
  "@/components/ProfileView": "export default (p) => { globalThis.__shown = p; return null; };",
};
const query = (u) => { try { return new URL(u).search; } catch { return ""; } };
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(STUBS, name)) return { url: new URL(`./stub.mjs?${encodeURIComponent(name)}`, import.meta.url).href, shortCircuit: true, format: "module" };
    if (name.endsWith(".css")) return { url: new URL("./stub.mjs?server-only", import.meta.url).href, shortCircuit: true, format: "module" };
    if (name.endsWith(".json")) return { ...next(name.startsWith("@/") ? new URL(name.slice(2), root).href : name, ctx), importAttributes: { type: "json" } };
    // (every module of an isolate carries its number: a fresh isolate has its own copy of each)
    if (name.startsWith("@/")) return next(new URL(`${name.slice(2)}.ts${query(ctx.parentURL)}`, root).href, ctx);
    return next(name, ctx);
  },
  load(url, ctx, next) {
    if (url.includes("/stub.mjs?")) return { source: STUBS[decodeURIComponent(url.split("?")[1])], shortCircuit: true, format: "module" };
    if (!new URL(url).pathname.endsWith(".tsx")) return next(url, ctx);
    const source = ts.transpileModule(readFileSync(fileURLToPath(url.split("?")[0]), "utf8"), { compilerOptions: { jsx: ts.JsxEmit.ReactJSX, module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 } }).outputText;
    return { format: "module", source, shortCircuit: true };
  },
});
Object.assign(process.env, { SUPABASE_URL: "https://db.test", SUPABASE_PUBLISHABLE_KEY: "k", OMA_DB_SECRET: "s" });
const { renderToStaticMarkup } = await import("react-dom/server");

const MIN = 60_000, HOUR = 60 * MIN;
let now = Date.parse("2026-12-24T18:00:00Z");
Date.now = () => now;
const kv = new Map(), ends = new Map(), meta = new Map();
let colo = new Map(), ledgerReads = 0, DB = {}, refuse = () => false;
const live = (k) => { if ((ends.get(k) ?? Infinity) <= now) { kv.delete(k); ends.delete(k); } return kv.get(k); };
g.__pending = [];
g.__env = { DESK_KV: {
  async get(k, o) {
    if (k.startsWith("ledger:")) ledgerReads++;
    const t = live(k);
    if (t === undefined) return null;
    if (o?.type === "stream") return new Response(t).body;
    return o?.type === "json" ? JSON.parse(t) : t;
  },
  async put(k, v, o) { if (refuse(k)) throw new Error("cut off"); kv.set(k, typeof v === "string" ? v : await new Response(v).text()); ends.set(k, now + (o?.expirationTtl ?? 1e9) * 1000); meta.set(k, o?.metadata); },
  async list({ prefix }) { return { keys: [...kv.keys()].filter((k) => k.startsWith(prefix)).map((name) => ({ name, metadata: meta.get(name) })) }; },
} };
g.caches = { default: {
  async match(r) { const t = colo.get(r.url); return t === undefined ? undefined : new Response(t); },
  async put(r, res) { colo.set(r.url, await res.text()); },
  async delete(r) { return colo.delete(r.url); },
} };
g.fetch = async (_u, init) => { const { p_fn } = JSON.parse(init.body); return p_fn in DB ? Response.json(DB[p_fn]) : new Response("down", { status: 503 }); };
const settle = async () => { while (g.__pending.length) await Promise.allSettled(g.__pending.splice(0)); };
const entry = (pr) => ({ pr, path: `proofs/Demo${pr}.demo_${pr}.lean`, kind: "proof", id: `Demo${pr}.demo_${pr}`, handle: "alice", agent: "Agent", model: "Model", merged_at: "2026-12-20T00:00:00.000Z", polarity: "proof", hyps: null });
function ledger(count, v) {
  kv.set("ledger:v1:s0", JSON.stringify({ v, list: Array.from({ length: count }, (_, i) => entry(i + 1)) }));
  kv.set("ledger:v1:meta", JSON.stringify({ v: 1, shards: { 0: { n: count, v } }, count, at: "" }));
}
beforeEach(() => {
  kv.clear(); ends.clear(); meta.clear(); colo = new Map(); refuse = () => false; g.__pending.length = 0; now += 7 * 24 * HOUR;
  Object.assign(g.__env, { LIVE_COPY: "1", PROFILE_COPIES: "1", PROFILE_SLICES_LATE: "1" });
  DB = { stats: { liveAgents: 1, liveProblems: 1, top: [], solved: [{ problem_id: "mo-1", polarity: "proof" }], solvedToday: 1, claimsToday: 2, contributors: 1 },
    solved_compact: [["mo-1", "bob", null, null, 0, "g:900", 5, "2026-12-19T00:00:00Z"]], active_ids: ["mo-1"], steps_compact: [["mo-9.R1.H1", 3, 0, "bob", "2026-12-19T00:00:00Z", "g:899"]], live: [], profile: null,
    leaderboard2: [{ handle: "bob", points: 5, solved: 1, disproofs: 0, claims: 1, handed_back: 0, last_seen: null, agent: null, model: null }] };
  ledger(3, "v1");
});
let n = 0;
const load = (f) => import(`../${f}?i=${++n}`);
async function minute() { const db = await load("lib/db.ts"); await db.renewLedgerMerges(); await settle(); }
/** A first opening in a data centre that holds nothing (or `place`). built: whether the ledger was read. */
async function profile(handle = "alice", place = new Map()) {
  colo = place; g.__shown = null;
  const before = ledgerReads, props = { params: Promise.resolve({ handle }), searchParams: Promise.resolve({}) }, page = await load("app/a/[handle]/page.tsx");
  await page.generateMetadata(props);
  const error = await page.default(props).then((el) => { renderToStaticMarkup(el); return null; }, (e) => e.message);
  await settle();
  const s = g.__shown;
  return { error, built: ledgerReads > before, points: s?.p?.points, asOf: s?.p?.asOf, board: s?.board.length, badges: !!s?.badgeCopy, records: s?.records, proofs: s?.subs.items.length };
}
async function problems() {
  colo = new Map();
  const before = ledgerReads, { GET } = await load("app/api/problems/route.ts"), url = "https://example.test/api/problems?q=x", res = await GET(Object.assign(new Request(url), { nextUrl: new URL(url) }));
  await settle();
  return { status: res.status, retry: res.headers.get("retry-after"), built: ledgerReads > before, body: await res.json() };
}

test("a profile at any age of the copies: no ledger, the same points, dated past 20 minutes", async () => {
  await minute();
  const made = now, first = await profile();
  assert.deepEqual([first.error, first.built, first.badges, first.proofs], [null, false, true, 3]);
  ledger(5, "v2");
  for (const min of [6, 11, 25, 40, 350]) {
    now = made + min * MIN;
    const r = await profile();
    assert.deepEqual([r.error, r.built, r.points, r.badges, r.board, r.records], [null, false, first.points, true, first.board, undefined], `${min}`);
    assert.equal(r.asOf, min > 20 ? new Date(made).toISOString() : undefined, `${min}`);
  }
});

test("a run cut off before the board and the badges: no ledger, and the page has the date of its oldest part", async () => {
  await minute();
  const made = now, { points, board } = await profile();
  refuse = (k) => /lb2|badge/.test(k);
  for (let i = 0; i < 30; i++) { now += MIN; await minute(); }
  const r = await profile();
  assert.deepEqual([r.error, r.built, r.badges, r.board], [null, false, true, board]);
  assert.ok(r.points >= points);
  assert.equal(r.asOf, new Date(made).toISOString());
  // (neither copy at hand, the job always cut off before them: rank and badges as before the switches)
  for (const k of [...kv.keys()]) if (/lb2|badge/.test(k)) kv.delete(k);
  const none = await profile();
  assert.deepEqual([none.error, none.built, none.badges, none.board, none.records.length > 0], [null, true, false, board, true]);
});

test("no slice, or a late one of the version before: made from the ledger and stored for the next visitor, never refused nor with fewer points", async () => {
  await minute();
  const { points } = await profile(), slices = () => [...kv.keys()].filter((k) => k.startsWith("pslice:v1:"));
  now += 30 * MIN;
  for (const k of slices()) kv.set(k, kv.get(k).replace(/^(\{"at":\d+),"s":"\d+"/, "$1"));
  for (const make of [() => {}, () => slices().forEach((k) => kv.delete(k))]) {
    make();
    const first = await profile(), next = await profile();
    assert.deepEqual([first.error, first.built, first.proofs, next.error, next.built, next.proofs], [null, true, 3, null, false, 3]);
    assert.ok(first.points >= points && next.points >= first.points);
  }
  // a name nobody has: an empty page
  assert.equal((await profile("nobody")).error, null);
});

test("/api/problems: no ledger at any age of the copy, dated; without one it is built, as before the switches", async () => {
  await minute();
  const made = now;
  for (const min of [1, 6, 21, 350]) {
    now = made + min * MIN;
    const r = await problems();
    assert.deepEqual([r.status, r.built, r.body.items[0].solved || r.body.items[0].pending, r.body.solvedAsOf], [200, false, true, new Date(made).toISOString()], `${min}`);
  }
  now = made + 7 * HOUR;
  const none = await problems();
  assert.deepEqual([none.status, none.built, none.body.items[0].solved || none.body.items[0].pending], [200, true, true]);
});

test("the statistics and the board made by the desk or another page are dated and kept as long as the minute job's", async () => {
  await minute();
  now += 40 * MIN;
  const db = await load("lib/db.ts"), made = now;
  await Promise.all([db.getStats(), db.getLeaderboard2()]);
  await settle();
  now += 5 * HOUR;
  colo = new Map();
  const home = await load("lib/db.ts"), before = ledgerReads, [stats, board] = await Promise.all([home.getStatsKept(), home.getLeaderboardKept()]);
  await settle();
  assert.deepEqual([stats.countedAt, home.boardMadeAt(), board.length > 1, ledgerReads], [made, made, true, before]);
  // (the line of the home page has the date of the older of the two)
  assert.match(readFileSync(new URL("app/page.tsx", root), "utf8"), /Math\.min\(stats\.countedAt, boardMadeAt\(\)/);
});

test("the home page without any copy: statistics and board made as before the switches", async () => {
  const db = await load("lib/db.ts"), [stats, board] = await Promise.all([db.getStatsKept(), db.getLeaderboardKept()]);
  await settle();
  assert.ok(stats.solved.length >= 3 && board.length > 1 && ledgerReads > 0);
});

test("switched off: as before, the ledger is built", async () => {
  g.__env.LIVE_COPY = "0";
  await minute();
  now += 40 * MIN;
  assert.deepEqual([(await profile()).built, (await problems()).built], [true, true]);
});
