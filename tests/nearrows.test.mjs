// One problem's rows out of the shared lists kept as text (lib/nearrows.ts, lib/edgecache.ts sharedCopy, lib/db.ts
// getSolvedNear, getStatsSolvedNear, getStepsNear, isActive): the same rows, in the same order, as reading the whole list
// and filtering it; the whole list is still read when no copy within its time is at hand.
// Run: node --experimental-strip-types --no-warnings --test tests/nearrows.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

const root = new URL("../", import.meta.url);
const STUBS = {
  "cloudflare:workers": "export const env = globalThis.__env; export function waitUntil(p) { globalThis.__pending.push(p.catch(() => {})); }",
  "server-only": "",
  "@/lib/biology": "export const biologyProblem = () => null;",
  "@/lib/deskd1": "export const bioLeaseId = () => '', d1Api = null, d1CreditBatch = null, isBioLease = () => false; export class D1Refused extends Error {}",
  "@/lib/ledger": "globalThis.__ledger++; throw new Error('the ledger is not read in this test');",
};
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(STUBS, name)) return { url: `stub:${name}`, shortCircuit: true, format: "module" };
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
globalThis.__pending = [];
globalThis.__ledger = 0;
const kv = new Map(), colo = new Map(), reads = { kv: 0, colo: 0, db: [] };
globalThis.__env = { DESK_KV: {
  async get(k) { reads.kv++; return kv.get(k) ?? null; },
  async put(k, v) { kv.set(k, v); },
} };
globalThis.caches = { default: {
  async match(r) { reads.colo++; const t = colo.get(r.url); return t === undefined ? undefined : new Response(t); },
  async put(r, res) { colo.set(r.url, await res.text()); },
  async delete(r) { return colo.delete(r.url); },
} };
const DB = {};
globalThis.fetch = async (_url, init) => {
  const { p_fn, p_args } = JSON.parse(init.body);
  reads.db.push(p_fn);
  return Response.json(p_fn === "steps" ? (DB.subtree ?? []).filter((s) => s.id === p_args.parent || s.id.startsWith(`${p_args.parent}.R`)) : DB[p_fn] ?? []);
};
let now = Date.parse("2026-12-23T08:00:00Z");
Date.now = () => now;

let n = 0;
/** A fresh isolate: its own copy of every module, the shared stores as they are. */
const isolate = () => import(`../lib/db.ts?i=${++n}`);
const { nearRows, nearObjects, holdsId, nearKey, isNear, INDEX_AT } = await import("../lib/nearrows.ts");
const { sharedText } = await import("../lib/edgecache.ts");
const text = (value, at = now) => JSON.stringify({ at, value });
const T = (value) => sharedText(text(value));

// Ids that share a beginning without being near, and values made of the characters the search looks for.
const IDS = ["mo-1", "mo-12", "mo-1.R1.H1", "mo-1.R1.H2", "mo-1.R1.H1.R2.H1", "mo-12.R1.H1", "Mo-1", "Erdos1", "Erdos1.erdos_1", "Erdos1.erdos_1.variants.x",
  "Erdos1.erdos_1.variants.x.R1.H2", "Erdos10.erdos_10", "Erdos10.erdos_10.R1.H3", "A'b.c", "A'b.c.R1.H1", "x"];
const ODD = ["plain", '],["mo-1', '","mo-1"', '\\"],[\\"mo-1.R1.H1', "]]}", "é中", "\\", '{"problem_id":"mo-1"', null];
let seed = 7;
/** A number from 0 to 2^32 - 1, the same ones on every run (mulberry32). */
const rnd = () => {
  let t = (seed = (seed + 0x6d2b79f5) | 0);
  t = Math.imul(t ^ (t >>> 15), t | 1);
  t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return (t ^ (t >>> 14)) >>> 0;
};
const pick = (a) => a[rnd() % a.length];
const solvedRow = () => {
  const r = [pick(IDS), pick(["mo-1", "alice", "Erdos1"]), pick(ODD), pick(ODD), pick([0, 1, "other"]), `g:${rnd() % 999}`, rnd() % 90, `2026-12-0${1 + (rnd() % 9)}T00:00:00Z`];
  if (rnd() % 3 === 0) r.push(pick([["mo-1", "bob"], ["Erdos1"], [], ["mo-1"]]));
  return r;
};
const stepRow = () => [`${pick(IDS)}.R${1 + (rnd() % 12)}.H${1 + (rnd() % 4)}`, rnd() % 40, rnd() % 2, pick([null, "mo-1", "carol"]), "2026-12-23T07:49:14+00:00", pick([null, "s:97#*", "g:5"])];

test("the rows near an id are those of the whole list, in its order", () => {
  for (let round = 0; round < 300; round++) {
    const list = Array.from({ length: 1 + (round % 40) }, round % 2 ? solvedRow : stepRow);
    for (const id of [...IDS, "missing", "mo"]) {
      const key = nearKey(id);
      assert.deepEqual(nearRows(T(list), key), { rows: list.filter((r) => isNear(r[0], key)), empty: false });
    }
  }
  assert.deepEqual(nearRows(T([]), "mo-1"), { rows: [], empty: true });
});

test("the stats' solved list, and the list of active ids", () => {
  for (let round = 0; round < 100; round++) {
    const solved = Array.from({ length: round % 30 }, () => ({ problem_id: pick(IDS), polarity: pick(["proof", "disproof"]) }));
    const t = T({ liveAgents: 1, top: [{ problem_id: "mo-1", agents: 3 }], solved, contributors: 2 });
    for (const id of IDS) assert.deepEqual(nearObjects(t, "solved", nearKey(id)), solved.filter((s) => isNear(s.problem_id, nearKey(id))));
    const ids = solved.map((s) => s.problem_id);
    for (const id of [...IDS, "missing", "mo", 'mo-1","mo-12']) assert.equal(holdsId(T(ids), id), ids.includes(id), id);
  }
});

test("a text used often is read through its index: the same rows, for every id", () => {
  for (let round = 0; round < 60; round++) {
    const list = Array.from({ length: 1 + (round % 40) }, round % 2 ? solvedRow : stepRow), solved = list.map((x) => ({ problem_id: x[0], polarity: "proof" })), ids = list.map((x) => x[0]);
    const rows = T(list), stats = T({ top: [{ problem_id: "mo-1", agents: 3 }], solved, contributors: 2 }), active = T(ids);
    for (let use = 0; use < INDEX_AT + 1; use++) for (const id of [...IDS, "missing", "mo", 'mo-1","mo-12']) {
      const key = nearKey(id);
      assert.deepEqual(nearRows(rows, key), { rows: list.filter((x) => isNear(x[0], key)), empty: false });
      assert.deepEqual(nearObjects(stats, "solved", key), solved.filter((x) => isNear(x.problem_id, key)));
      assert.equal(holdsId(active, id), ids.includes(id), id);
    }
    assert.ok(rows.index && stats.index && active.index);
  }
});

test("a row that cannot be read gives null, not the rows before it, searched or through the index", () => {
  // The value "],[" ends a row too early for the search: its text is then no JSON.
  const list = [["mo-1", 1], ["mo-1.R1.H1", "],[", "x"], ["mo-1.R1.H2", 3], ["x", 1]], t = T(list);
  for (let use = 0; use < INDEX_AT + 2; use++) assert.equal(nearRows(t, "mo-1"), null);
  assert.ok(t.index);
  assert.deepEqual(nearRows(t, "x"), { rows: [["x", 1]], empty: false });
  const cut = sharedText('{"at":1,"value":{"solved":[{"problem_id":"mo-1"},{"problem_id":"mo-1",},{"problem_id":"x"}]}}');
  for (let use = 0; use < INDEX_AT + 2; use++) assert.equal(nearObjects(cut, "solved", "mo-1"), null);
});

test("anything unexpected gives null, never a part of the list", () => {
  assert.equal(sharedText('{"value":[],"at":1}'), null);
  assert.equal(sharedText(null), null);
  assert.equal(nearRows(T([{ id: "mo-1" }]), "mo-1"), null);
  assert.equal(nearRows(T({ a: 1 }), "mo-1"), null);
  assert.equal(nearRows(sharedText(`{"at":1,"value":[["mo-1",1}`), "mo-1"), null);
  assert.equal(nearRows(T([["x"]]), ""), null);
  assert.equal(nearObjects(T({ solved: [{ polarity: "proof", problem_id: "mo-1" }] }), "solved", "mo-1"), null);
  assert.equal(nearObjects(T({}), "solved", "mo-1"), null);
  assert.equal(holdsId(T([1]), "mo-1"), null);
});

const SOLVED = "json1:ledger-merged-solved:c1", STATS = "json1:ledger-merged-stats", ACTIVE = "json1:ledger-active-ids", STEPS = "v1:steps_compact?{}";
function store() {
  kv.clear(); colo.clear(); globalThis.__pending.length = 0;
  Object.assign(reads, { kv: 0, colo: 0, db: [] });
  const solved = Array.from({ length: 60 }, solvedRow), steps = [...new Map(Array.from({ length: 60 }, stepRow).map((r) => [r[0], r])).values()];
  const stats = { liveAgents: 0, liveProblems: 0, top: [], solved: solved.map((r) => ({ problem_id: r[0], polarity: r[4] === 1 ? "disproof" : "proof" })), solvedToday: 0, claimsToday: 0, contributors: 1 };
  kv.set(SOLVED, text(solved)); kv.set(STATS, text(stats)); kv.set(ACTIVE, text(IDS.slice(0, 9))); kv.set(STEPS, text(steps));
  DB.subtree = steps.slice(0, 20).map((r) => ({ id: r[0], parent: r[0].replace(/\.R\d+\.H\d$/, ""), statement: "True" }));
}

test("a page's reads give what the whole lists give, from KV and then from the data centre", async () => {
  for (let round = 0; round < 10; round++) {
    store();
    const near = await isolate(), whole = await isolate();
    const all = await whole.getSolved(), stats = await whole.getStats(), active = await whole.getActiveIds(), steps = await whole.getSteps();
    colo.clear();
    for (const id of IDS) {
      const of = (l, k) => l.filter((x) => isNear(x[k], nearKey(id)));
      assert.deepEqual(await near.getSolvedNear(id), of(all, "problem_id"));
      assert.deepEqual(await near.getSolution(id), all.find((s) => s.problem_id === id) ?? null);
      assert.deepEqual(await near.getStatsSolvedNear(id), of(stats.solved, "problem_id"));
      assert.deepEqual(await near.getStepsNear(id), of(steps, "id"));
      assert.equal(await near.isActive(id), active.has(id));
      assert.deepEqual(await near.getSteps(id), await whole.getSteps(id));
    }
    await Promise.all(globalThis.__pending.splice(0));
    const before = reads.kv;
    const other = await isolate();
    assert.deepEqual(await other.getSolvedNear("mo-1"), all.filter((s) => isNear(s.problem_id, "mo-1")));
    assert.equal(await other.isActive("mo-1"), true);
    assert.deepEqual(await other.getStepsNear("mo-1"), steps.filter((s) => isNear(s.id, "mo-1")));
    assert.equal(reads.kv, before, "another isolate of the data centre finds the copies there");
  }
  assert.equal(globalThis.__ledger, 0);
});

test("one isolate reads each shared copy once, also for requests at the same time", async () => {
  store();
  const db = await isolate();
  await Promise.all(IDS.map((id) => db.getSolvedNear(id)));
  await db.getSolvedNear("mo-1");
  assert.equal(reads.kv, 1);
});

test("an isolate that parsed a list uses it, and does not read or keep its text as well", async () => {
  store();
  const db = await isolate();
  await db.getSolvedNear("mo-1");
  const all = await db.getSolved(), steps = await db.getSteps(), count = { ...reads };
  assert.deepEqual(await db.getSolvedNear("mo-1"), all, "the parsed list is handed over whole");
  assert.deepEqual(await db.getStepsNear("mo-1"), steps);
  assert.deepEqual([reads.kv, reads.colo], [count.kv, count.colo]);
});

test("a copy past its time is not used: the whole list is read as before", async () => {
  store();
  DB.solved_compact = [["mo-1", "new", null, null, 0, "g:1", 1, "2026-12-23T09:00:00Z"]];
  now += 301_000;
  const db = await isolate();
  assert.deepEqual((await db.getSolvedNear("mo-1")).map((s) => s.handle), ["new"]);
  assert.ok(reads.db.includes("solved_compact"));
  now += 1_900_000; // (past three times its 10 minutes: until then the whole read may still use the copy while it is redone)
  DB.steps_compact = [["mo-1.R9.H1", 1, 0, null, "t", null]];
  const later = await isolate();
  assert.deepEqual((await later.getStepsNear("mo-1")).map((s) => s.id), ["mo-1.R9.H1"]);
  assert.ok(reads.db.includes("steps_compact"), "a steps list past its time is read again");
});

test("a list of steps with a row that replaces its own id is read whole", async () => {
  store();
  kv.set(STEPS, text([["Hidden.R1.H1", 1, 0, null, "t", null, { id: "mo-1.R1.H1", parent: "mo-1" }]]));
  const db = await isolate();
  assert.deepEqual((await db.getStepsNear("mo-1")).map((s) => s.id), ["mo-1.R1.H1"]);
});

test("an isolate does not use its own text past its time: it reads the newer copy", async () => {
  store();
  const db = await isolate();
  const first = await db.getSolvedNear("mo-1");
  assert.ok(first.length);
  assert.equal(await db.isActive("mo-1"), true);
  await db.getStepsNear("mo-1");
  now += 601_000;
  colo.clear();
  kv.set(SOLVED, text([["mo-1", "newer", null, null, 0, "g:9", 1, "2026-12-23T09:00:00Z"]]));
  kv.set(ACTIVE, text(["x"]));
  kv.set(STEPS, text([["mo-1.R8.H1", 1, 0, null, "t", null]]));
  assert.deepEqual((await db.getSolvedNear("mo-1")).map((s) => s.handle), ["newer"]);
  assert.equal(await db.isActive("mo-1"), false);
  assert.deepEqual((await db.getStepsNear("mo-1")).map((s) => s.id), ["mo-1.R8.H1"]);
});

test("an empty list of steps is no answer about one problem: the database is asked", async () => {
  store();
  kv.set(STEPS, text([]));
  DB.subtree = [{ id: "mo-1.R1.H1", parent: "mo-1", statement: "True" }];
  const db = await isolate();
  assert.deepEqual((await db.getSteps("mo-1")).map((s) => s.id), ["mo-1.R1.H1"]);
  assert.ok(reads.db.includes("steps"));
  // With steps in the list, none of them of this problem: no question to the database.
  store();
  kv.set(STEPS, text([["mo-12.R1.H1", 1, 0, null, "t", null]]));
  assert.deepEqual(await (await isolate()).getSteps("mo-1"), []);
  assert.deepEqual(reads.db, []);
});

test("the texts count in this isolate's bound for large values, two bytes a character where they take two", async () => {
  store();
  const wide = "\u4e2d".repeat(8_500_000);   // (17M each: two fit in 48M, three do not)
  kv.set(SOLVED, text([["mo-1", "a", wide, null, 0, "g:1", 1, "t"]]));
  kv.set(STATS, text({ solved: [{ problem_id: "mo-1", polarity: "proof" }], wide }));
  kv.set(ACTIVE, text(["mo-1", wide]));
  globalThis.caches.default.match = async () => undefined;
  const db = await isolate();
  await db.getSolvedNear("x"); await db.getStatsSolvedNear("x"); await db.getSolvedNear("x");
  assert.equal(reads.kv, 2, "two fit");
  await db.isActive("mo-1");
  await db.getSolvedNear("x");
  assert.equal(reads.kv, 3, "the one used last stays");
  await db.getStatsSolvedNear("x");
  assert.equal(reads.kv, 4, "the least recently used one went");
});
