// LIVE_COPY (lib/livecopy.ts, lib/db.ts): what /live, its tabs, /labs and /calendar show of the solved list comes from a small copy the
// minute job makes. Whatever the age of the shared copies, or without any, no page reads the ledger; an old copy is dated; a day
// it cannot speak of is not 0. Real lib/ modules; KV, the data centres' caches and the database are in memory. Needs typescript and react.
// Run: node --experimental-strip-types --no-warnings --test tests/live-copy.test.mjs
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
  "next/server": "export const NextResponse = Response;",
  "@/lib/biology": "export const biologyProblem = () => null;",
  "@/lib/deskd1": "export const bioLeaseId = () => '', d1Api = null, d1CreditBatch = null, isBioLease = () => false; export class D1Refused extends Error {}",
  "@/lib/catalog": "export const SETTLED = []; export const getProblem = (id) => (id.includes('.R') ? undefined : { id, title: id, kind: id.startsWith('Known') ? 'known' : 'open', difficulty: 30 });",
  "@/lib/site": "export const REPO = 'example/demo', REPO_URL = '';",
  "@/lib/opsstatus": "export const opsView = async () => ({ sample: null, hours: [], days: {} });",
  "@/lib/submitenv": "export const submitStore = () => null;",
  "@/lib/texplain": "export const texPlain = (s) => s;",
  "@/lib/tokenenv": "export const publicTokens = () => ({ async *pages() { yield globalThis.__tokens; } }); export const creditLookup = (l) => async (id) => { const s = l.findLast((x) => x.problem_id === id); return s && { handle: s.handle, ref: s.pr_url, model: s.model }; };",
  "@/lib/countryenv": "export const countryDeclarations = { all: async () => new Map([['alice', 'FR'], ['bob', 'FR'], ['carol', 'FR']]) };",
  "@/components/Title": "export const splitTitle = (id, title) => ({ main: title, variant: null });",
  "@/components/LiveView": "export default (p) => p.day;",
  "@/components/LabsRanking": "import { createElement } from 'react'; export default (p) => createElement('pre', null, JSON.stringify(p));", "@/components/LabsHow": "export default () => null;",
  "@/components/TokenCompare": "import { createElement } from 'react'; export default (p) => createElement('pre', null, JSON.stringify(p));",
  "@/components/Link": "import { createElement } from 'react'; export default (p) => createElement('a', { href: p.href }, p.children);",
  ...Object.fromEntries(["AutoRefresh", "SponsorStrip", "LiveTabs"].map((c) => [`@/components/${c}`, "export default () => null;"])),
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

const MIN = 60_000, HOUR = 60 * MIN, DAY = 24 * HOUR;
const START = Date.parse("2026-12-24T18:00:00Z");
let now = START, week = 0;
Date.now = () => now;
const kv = new Map();
let colo = new Map(), ledgerReads = 0;
g.__pending = [];
g.__env = { DESK_KV: {
  async get(k, o) {
    if (k.startsWith("ledger:")) ledgerReads++;
    const t = kv.get(k);
    if (t === undefined) return null;
    if (o?.type === "stream") return new Response(t).body;
    if (o?.type === "arrayBuffer") return new TextEncoder().encode(t).buffer;
    return o?.type === "json" ? JSON.parse(t) : t;
  },
  async put(k, v) { kv.set(k, typeof v === "string" ? v : await new Response(v).text()); },
} };
g.caches = { default: {
  async match(r) { const t = colo.get(r.url); return t === undefined ? undefined : new Response(t); },
  async put(r, res) { colo.set(r.url, await res.text()); },
  async delete(r) { return colo.delete(r.url); },
} };
let DB = {};
g.fetch = async (_u, init) => { const { p_fn } = JSON.parse(init.body); return p_fn in DB ? Response.json(DB[p_fn]) : new Response("down", { status: 503 }); };
const settle = async () => { while (g.__pending.length) await Promise.allSettled(g.__pending.splice(0)); };
const row = (id, who, model, ago, pr) => [id, who, "Agent", model, 0, `g:${pr}`, 5, new Date(now - ago).toISOString()];
const PEOPLE = ["Alice", "bob", "carol"];
const calendar = () => Array.from({ length: 60 }, (_, i) => ({ day: new Date(now - i * DAY).toISOString().slice(0, 10), claims: 9, released: 1, submitted: 2, solved: 777, reduced: 0, people: 4 }));
function data(n = 30) {
  const list = Array.from({ length: n }, (_, i) => row(i % 3 ? `Known${i}.x` : `Open${i}.x`, PEOPLE[i % 3], ["claude-opus-5", "gpt-6-codex", null][i % 3], i * 2 * HOUR, 100 + i));
  DB = { solved_compact: list, stats: { liveAgents: 1, liveProblems: 1, top: [], solved: list.map((r) => ({ problem_id: r[0], polarity: "proof" })), solvedToday: 1, claimsToday: 2, contributors: 3 },
    active_ids: list.map((r) => r[0]), steps_compact: [["Open0.x.R1.H1", 3, 0, "bob", "2026-12-19T00:00:00Z", "g:899"]], live: [{ problem_id: "Open0.x", agents: 2 }], events: [],
    calendar: calendar() };
  kv.set("ledger:v1:s0", JSON.stringify({ v: "v1", list: [{ pr: 1, path: "proofs/Open0.x.lean", kind: "proof", id: "Open0.x", handle: "alice", agent: null, model: null, merged_at: "2026-12-20T00:00:00.000Z", polarity: "proof", hyps: null }] }));
  kv.set("ledger:v1:meta", JSON.stringify({ v: 1, shards: { 0: { n: 1, v: "v1" } }, count: 1, at: "" }));
}
beforeEach(() => { kv.clear(); colo = new Map(); g.__pending.length = 0; g.__env.LIVE_COPY = "1"; g.__env.LIVE_VIEW = "1"; now = START + ++week * 7 * DAY; data(); g.__tokens = []; });
let n = 0;
const load = (q, f) => import(`../${f}?i=${q}`);
/** The minute job, then its next run, which makes the labs report. */
async function minute() {
  const db = await load(++n, "lib/db.ts"), keys = await db.renewLedgerMerges();
  await settle();
  await (await load(++n, "lib/tablesmake.ts")).renewTables();
  await settle();
  return keys;
}
const PAGES = { live: "app/live/page.tsx", labsTab: "app/live/labs/page.tsx", countries: "app/live/countries/page.tsx", tokens: "app/live/tokens/page.tsx", labs: "app/labs/page.tsx", calendar: "app/calendar/page.tsx" };
/** Each page in a new isolate of a data centre with nothing cached; reads: how often the ledger was read. */
async function open(which = Object.keys(PAGES)) {
  const out = {};
  for (const p of which) {
    colo = new Map();
    const before = ledgerReads, { default: Page } = await load(++n, PAGES[p]);
    out[p] = { html: renderToStaticMarkup(await Page({ searchParams: Promise.resolve({}) })), reads: 0 };
    await settle();
    out[p].reads = ledgerReads - before;
  }
  return out;
}
const huge = (h) => /lv-huge">([^<]*)</.exec(h)?.[1];

test("no page reads the ledger, whatever the age of the copies, nor without any; the /api/live answer neither", async () => {
  assert.ok((await minute()).includes("live-copy:v1"));
  const made = now;
  for (const age of [1 * MIN, 6 * MIN, 40 * MIN, 5 * HOUR]) {
    now = made + age;
    for (const [p, r] of Object.entries(await open())) assert.equal(r.reads, 0, `${p} at ${age / MIN} min`);
    colo = new Map();
    const before = ledgerReads, api = await (await load(++n, "app/api/live/route.ts")).GET();
    await settle();
    assert.equal(api.status, 200);
    assert.equal(ledgerReads, before);
  }
  for (const k of [...kv.keys()]) if (k.startsWith("json1:")) kv.delete(k);
  for (const [p, r] of Object.entries(await open())) assert.equal(r.reads, 0, `${p} without a copy`);
});

test("several openings at once in one isolate: still none", async () => {
  await minute();
  now += 40 * MIN;
  colo = new Map();
  const { default: Page } = await load(++n, PAGES.live), before = ledgerReads;
  await Promise.all(Array.from({ length: 8 }, () => Page({})));
  await settle();
  assert.equal(ledgerReads, before);
});

test("the copy says what the solved list says", async () => {
  await minute();
  const on = await open();
  g.__env.LIVE_COPY = "0";
  const off = await open();
  // (the page's own hour is the real clock's here, not the test's)
  const same = (h) => h.replace(/hours to \d+ \w+, \d\d:\d\d UTC/, "").replace(/as of \d\d:\d\d/, "");
  for (const p of Object.keys(PAGES)) assert.equal(same(on[p].html), same(off[p].html), p);
  assert.equal(huge(on.live.html), "12");
  assert.match(on.countries.html, /France/);
});

test("an old copy keeps its figures and is dated; a recent one is not", async () => {
  await minute();
  const first = await open(["live", "labs"]);
  assert.doesNotMatch(first.live.html + first.labs.html, /ast counted|are as of 18:00/);
  now += 40 * MIN;
  const later = await open();
  assert.equal(huge(later.live.html), huge(first.live.html));
  assert.match(later.live.html, /the daily curve are as of 18:00 UTC, 40 min ago/);
  assert.match(later.live.html, /Last counted: \d{4}-\d\d-\d\d 18:00 UTC/);
  assert.match(later.live.html, /in the 24 hours to \d+ \w+, 18:00 UTC/);
  assert.match(later.calendar.html, /Last counted at 18:00 UTC, 40 min ago/);
  assert.match(later.labs.html, /Last counted: \d{4}-\d\d-\d\d 18:00 UTC/);
});

test("no copy: the blocks say so, nothing is shown as 0", async () => {
  const r = await open();
  assert.equal(huge(r.live.html), "–");
  assert.match(r.live.html, /cannot be shown just now/);
  for (const p of ["labsTab", "labs"]) assert.match(r[p].html, /The figures cannot be read just now/, p);
  for (const p of ["countries"]) assert.match(r[p].html, /The ranking cannot be shown just now/, p);
  assert.match(r.tokens.html, /temporarily unavailable/);
  assert.match(r.calendar.html, /not available/);
  g.__env.LIVE_VIEW = "0";
  assert.match((await open(["live"])).live.html, /class="n">–<\/div><div class="l">Lean proofs accepted/);
});

test("a day after the copy's own is not known, never 0, and its own is not called whole", async () => {
  await minute();
  const copy = JSON.parse(kv.get("json1:live-copy:v1"));
  now += 7 * HOUR; // (01:00 the next day)
  DB.calendar = calendar(); kv.clear(); kv.set("json1:live-copy:v1", JSON.stringify(copy));
  const day = (ago) => new Date(now - ago * DAY).toISOString().slice(0, 10), h = (await open(["calendar"])).calendar.html;
  const cell = (d) => new RegExp(`${d}</th>.*?</div></td><td class="n">2</td><td[^>]*>([^<]*)<`).exec(h)?.[1];
  assert.equal(cell(day(0)), "not available");
  assert.equal(cell(day(1)), "not available");
  assert.equal(cell(day(2)), "12");
  const feed = await (await load(++n, "lib/livefeed.ts")).liveFeed();
  assert.deepEqual(feed.curve.slice(-3).map((x) => x.n), [12, null, null]);
});

test("a renewal without the ledger, or without the database's list, keeps the last copy; figures never go down", async () => {
  await minute();
  const kept = kv.get("json1:live-copy:v1");
  now += 3 * MIN;
  kv.delete("ledger:v1:s0"); colo = new Map(); // (a listed part of the ledger that cannot be read)
  await minute();
  assert.equal(kv.get("json1:live-copy:v1"), kept);
  // a KV that answers an older copy in a data centre that has shown a newer one
  data(33);
  now += 3 * MIN;
  await minute();
  const place = colo = new Map(), first = await (await load(++n, "lib/db.ts")).getLiveCopy();
  kv.set("json1:live-copy:v1", kept);
  now += MIN;
  colo = place;
  assert.equal((await (await load(++n, "lib/db.ts")).getLiveCopy()).at, first.at);
});


test("tokens: only the reported problems' rows are read, at any age the list is kept", async () => {
  g.__tokens = [{ problem: "Open0.x", handle: "alice", model: "claude-opus-5", input: 10, output: 5, at: 1, ref: "https://github.com/lefttosolve2/open-math-agents/pull/100" }];
  await minute();
  now += 30 * MIN;
  const { tokens } = await open(["tokens"]);
  assert.equal(tokens.reads, 0);
  assert.match(tokens.html, /rows&quot;:\[\{/);
  assert.match(tokens.html, /gpt-6-codex/);
});

test("switched off: the minute job makes no such copy", async () => {
  g.__env.LIVE_COPY = "0";
  assert.deepEqual(await minute(), ["ledger-active-ids", "ledger-merged-solved:c1", "ledger-merged-stats"]);
  assert.equal(kv.has("json1:live-copy:v1"), false);
});

test("off, then on again under the next number: never the counts from before the switch-off", async () => {
  await minute();
  const old = (await (await load(++n, "lib/db.ts")).getLiveCopy()).at;
  g.__env.LIVE_COPY = "0"; data(33); now += HOUR; await minute();
  Object.assign(g.__env, { LIVE_COPY: "2" });
  assert.equal(await (await load(++n, "lib/db.ts")).getLiveCopy(false), null);
  now += 3 * MIN; await minute();
  assert.ok((await (await load(++n, "lib/db.ts")).getLiveCopy()).at > old);
});

test("the job always cut off before the small copy: made from the newer solved list, with its date, and never from the ledger", async () => {
  await minute();
  const list = JSON.parse(kv.get("json1:ledger-merged-solved:c1")).at, whole = JSON.parse(kv.get("json1:live-copy:v1")).value;
  kv.delete("json1:live-copy:v1");
  now += 20 * MIN; colo = new Map();
  assert.equal(await (await load(++n, "lib/db.ts")).getLiveCopy(false), null);
  const pages = await open(["live", "countries", "calendar"]);
  for (const [p, r] of Object.entries(pages)) assert.equal(r.reads, 0, p);
  assert.doesNotMatch(pages.countries.html, /cannot be shown/);
  const made = JSON.parse(kv.get("json1:live-copy:v1")).value;
  assert.equal(made.at, list);
  assert.deepEqual([made.people, made.days], [whole.people, whole.days]);
  // (an older list never replaces a newer copy, however old)
  kv.set("json1:ledger-merged-solved:c1", kv.get("json1:ledger-merged-solved:c1").replace(/^\{"at":\d+/, `{"at":${list - MIN}`));
  now += 3 * HOUR; colo = new Map();
  assert.equal((await (await load(++n, "lib/db.ts")).getLiveCopy()).at, list);
});
