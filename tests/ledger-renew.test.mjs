// The merges with the ledger every problem page, brief and desk answer reads (stats, solved list, active ids) are made
// again by the cron before their 5 minutes are over (lib/db.ts renewLedgerMerges, worker/entry.ts scheduled), so requests
// do not build the whole ledger each. Real lib/db.ts, lib/ledger.ts and lib/edgecache.ts; KV, the data centres' caches and
// the database are in memory.
// Run: node --experimental-strip-types --no-warnings --test tests/ledger-renew.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test, { beforeEach } from "node:test";

const root = new URL("../", import.meta.url);
const STUBS = {
  "cloudflare:workers": "export const env = globalThis.__env; export function waitUntil(p) { globalThis.__pending.push(p.catch(() => {})); }",
  "server-only": "",
  "@/lib/biology": "export const biologyProblem = () => null;",
  "@/lib/deskd1": "export const bioLeaseId = () => '', d1Api = null, d1CreditBatch = null, isBioLease = () => false; export class D1Refused extends Error {}",
  "@/lib/catalog": "export const getProblem = (id) => (id.includes('.R') ? undefined : { id, kind: 'open', difficulty: 30 });",
  "@/lib/site": "export const REPO = 'example/demo';",
};
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(STUBS, name)) return { url: `stub:${name}`, shortCircuit: true, format: "module" };
    if (name.endsWith(".json")) {
      return { ...next(name.startsWith("@/") ? new URL(name.slice(2), root).href : name, ctx), importAttributes: { type: "json" } };
    }
    // every module of an isolate carries its number: a fresh isolate has its own copy of each
    if (name.startsWith("@/")) return next(new URL(`${name.slice(2)}.ts${new URL(ctx.parentURL).search}`, root).href, ctx);
    return next(name, ctx);
  },
  load(url, ctx, next) {
    if (url.startsWith("stub:")) return { source: STUBS[url.slice(5).split("?")[0]], shortCircuit: true, format: "module" };
    return next(url, ctx);
  },
});
process.env.SUPABASE_URL = "https://db.test";
process.env.SUPABASE_PUBLISHABLE_KEY = "k";
process.env.OMA_DB_SECRET = "s";

let now = Date.parse("2026-12-23T18:00:00Z");
Date.now = () => now;
const kv = new Map(), reads = { ledger: 0, chunks: 0, down: false };
let colo = new Map();
globalThis.__pending = [];
globalThis.__env = { DESK_KV: {
  async get(k, o) {
    if (k === "ledger:v1:meta") {
      reads.ledger++;
      if (reads.down) throw new Error("KV is down");
    }
    const t = kv.get(k);
    if (t === undefined) return null;
    if (o?.type === "stream") {
      const bytes = new TextEncoder().encode(t);
      let i = 0;
      return new ReadableStream({ pull(c) { reads.chunks++; if (i >= bytes.length) c.close(); else c.enqueue(bytes.slice(i, (i += 16))); } }, { highWaterMark: 0 });
    }
    return o?.type === "json" ? JSON.parse(t) : t;
  },
  async put(k, v) { kv.set(k, v); },
} };
globalThis.caches = { default: {
  async match(r) { const t = colo.get(r.url); return t === undefined ? undefined : new Response(t); },
  async put(r, res) { colo.set(r.url, await res.text()); },
  async delete(r) { return colo.delete(r.url); },
} };
let DB = {};
globalThis.fetch = async (_url, init) => {
  const { p_fn } = JSON.parse(init.body);
  return p_fn in DB ? Response.json(DB[p_fn]) : new Response("down", { status: 503 });
};
const settle = async () => { while (globalThis.__pending.length) await Promise.allSettled(globalThis.__pending.splice(0)); };

const KEYS = ["ledger-merged-stats", "ledger-merged-solved:c1", "ledger-active-ids"].map((k) => `json1:${k}`);
const copyAt = (k) => Number(/^\{"at":(\d+)/.exec(kv.get(k) ?? "")?.[1] ?? 0);
const entry = (pr) => ({
  pr, path: `proofs/Demo${pr}.demo_${pr}.lean`, kind: "proof", id: `Demo${pr}.demo_${pr}`, handle: "alice", agent: "Agent", model: "Model",
  merged_at: "2026-12-20T00:00:00.000Z", polarity: "proof", hyps: null,
});
function ledger(prs, v) {
  kv.set("ledger:v1:s0", JSON.stringify({ v, list: prs.map(entry) }));
  kv.set("ledger:v1:meta", JSON.stringify({ v: 1, shards: { 0: { n: prs.length, v } }, count: prs.length, at: "" }));
}
beforeEach(() => {
  kv.clear();
  colo = new Map();
  globalThis.__pending.length = 0;
  Object.assign(reads, { ledger: 0, chunks: 0, down: false });
  DB = {
    stats: { liveAgents: 1, liveProblems: 1, top: [], solved: [{ problem_id: "mo-1", polarity: "proof" }], solvedToday: 1, claimsToday: 2, contributors: 1 },
    solved_compact: [["mo-1", "bob", null, null, 0, "g:900", 5, "2026-12-19T00:00:00Z"]],
    active_ids: ["mo-1", "mo-2"], steps_compact: [["mo-9.R1.H1", 3, 0, "bob", "2026-12-19T00:00:00Z", "g:899"]], live: [],
  };
  ledger([1, 2, 3], "v1");
  now += 86_400_000;
});
let n = 0;
/** A fresh isolate in a data centre with nothing cached unless `place` is given. */
async function isolate(place = new Map()) {
  colo = place;
  return import(`../lib/db.ts?i=${++n}`);
}
/** What a page, a brief or /api/problems/<id> reads. */
async function answer(db, id = "Demo2.demo_2") {
  const r = { solved: await db.getSolvedNear(id), stats: await db.getStatsSolvedNear(id), active: await db.isActive(id) };
  await settle();
  return r;
}
async function cron(db) {
  const keys = await db.renewLedgerMerges();
  await settle();
  return keys;
}

test("30 minutes of requests: none builds the ledger while the cron runs, and every one gets a copy under 5 minutes old", async () => {
  const run = async (withCron) => {
    let built = 0;
    const clock = await isolate();
    if (withCron) await cron(clock);
    else await answer(await isolate());
    const start = now;
    for (let s = 0; s < 1800; s += 20) {
      now = start + s * 1000;
      if (withCron && s % 60 === 0) { colo = new Map(); await cron(clock); }
      const before = reads.ledger;
      const r = await answer(await isolate());
      if (reads.ledger > before) built++;
      assert.equal(r.active, true);
      assert.equal(r.solved.filter((x) => x.problem_id === "Demo2.demo_2").length, 1);
      for (const k of KEYS) assert.ok(now - copyAt(k) < 300_000, k);
    }
    return built;
  };
  assert.equal(await run(true), 0);
  kv.delete(KEYS[0]); kv.delete(KEYS[1]); kv.delete(KEYS[2]);
  assert.ok(await run(false) >= 5); // (the same requests without it: each time the copies run out)
});

test("the renewed copies are what a reader would have made, and hold what was merged since", async () => {
  await answer(await isolate());
  const made = KEYS.map((k) => JSON.parse(kv.get(k)).value);
  now += 100_000;
  const db = await isolate();
  assert.equal((await cron(db)).length, 3);
  assert.deepEqual(KEYS.map((k) => JSON.parse(kv.get(k)).value), made);
  now += 100_000;
  // (and a shard written but not listed yet, which the isolate must find again although it dropped its ledger)
  kv.set("ledger:v1:s1", JSON.stringify({ v: "x", list: [entry(1001)] }));
  assert.equal((await cron(db)).length, 3);
  now += 100_000;
  ledger([1, 2, 3, 4], "v2");
  now += 100_000;
  assert.equal((await cron(db)).length, 3); // (the same isolate: its own ledger base is not used again)
  const r = await answer(await isolate(), "Demo4.demo_4");
  assert.equal(r.active, true);
  assert.equal(await (await isolate()).isActive("Demo1001.demo_1001"), true);
  assert.deepEqual(r.solved.map((x) => x.pr_url), ["https://github.com/example/demo/pull/4"]);
  assert.deepEqual(r.stats, [{ problem_id: "Demo4.demo_4", polarity: "proof" }]);
});

test("a copy under 90 seconds old is left alone, and only the start of each copy is read", async () => {
  const db = await isolate();
  await cron(db);
  kv.set(KEYS[1], kv.get(KEYS[1]) + " ".repeat(100_000));
  const before = reads.ledger, at = KEYS.map(copyAt);
  now += 60_000;
  reads.chunks = 0;
  assert.deepEqual(await cron(await isolate()), []);
  assert.equal(reads.ledger, before);
  assert.ok(reads.chunks < 20, String(reads.chunks));
  assert.deepEqual(KEYS.map(copyAt), at);
});

test("a ledger or a database that cannot be read never replaces a copy; the readers then do as before", async () => {
  await cron(await isolate());
  const copies = KEYS.map((k) => kv.get(k));
  now += 120_000;
  reads.down = true;
  assert.deepEqual(await cron(await isolate()), []);
  assert.deepEqual(KEYS.map((k) => kv.get(k)), copies);
  reads.down = false;
  for (const k of [...kv.keys()]) if (k.startsWith("v1:")) kv.delete(k); // no last good value either
  DB = {};
  assert.deepEqual(await cron(await isolate()), []);
  assert.deepEqual(KEYS.map((k) => kv.get(k)), copies);
});

test("the cron calls it, last", () => {
  const src = readFileSync(new URL("../worker/entry.ts", import.meta.url), "utf8");
  const body = src.slice(src.indexOf("async scheduled("), src.indexOf("const DOWN_HTML"));
  assert.ok(body.indexOf("renewLedgerMerges()") > body.indexOf("runAcceptedMail()"));
});
