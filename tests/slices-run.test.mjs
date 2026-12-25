// The profile slices that no complete sweep writes (24 Dec 2026: one band of 128 had none, and every profile in it answered 503) are made by a light
// run of the cron (lib/slicesmake.ts), which reads the ledger a few shards at a time. Real lib/; KV, caches and the database are in memory.
// Run: node --experimental-strip-types --no-warnings --test tests/slices-run.test.mjs   (Node 22.6+)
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
  "@/lib/catalog": "export const SETTLED = []; export const getProblem = (id) => (id.includes('.R') || id.startsWith('Unknown') ? undefined : { id, kind: id.startsWith('Informal') ? 'unformalized' : 'open', difficulty: 30 });",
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
const kv = new Map(), reads = { ledger: 0, chunks: 0, down: false, dead: false };
let colo = new Map();
let slicePuts = Infinity; // (a sweep of the profile slices is cut off after this many buckets)
const kvMeta = new Map();
globalThis.__pending = [];
globalThis.__env = { DESK_KV: {
  async get(k, o) {
    if (k === "ledger:v1:meta") {
      reads.ledger++;
      // (a run that holds the whole ledger is cut off in memory: here, it never ends well)
      if (reads.dead && !new Error().stack.includes("ledgerInParts")) throw new Error("exceeded memory");
    }
    const t = kv.get(k);
    if (t === undefined) return null;
    if (o?.type === "arrayBuffer") return new TextEncoder().encode(t).buffer;
    if (o?.type === "stream") {
      const bytes = new TextEncoder().encode(t);
      let i = 0;
      return new ReadableStream({ pull(c) { reads.chunks++; if (i >= bytes.length) c.close(); else c.enqueue(bytes.slice(i, (i += 16))); } }, { highWaterMark: 0 });
    }
    return o?.type === "json" ? JSON.parse(t) : t;
  },
  async put(k, v, o) {
    if (k.startsWith("pslice:v1:b") && slicePuts-- <= 0) throw new Error("cut off");
    kv.set(k, typeof v === "string" ? v : await new Response(v).text()); // (the solved list comes as bytes)
    kvMeta.set(k, o?.metadata);
  },
  async list({ prefix }) { return { keys: [...kv.keys()].filter((k) => k.startsWith(prefix)).map((name) => ({ name, metadata: kvMeta.get(name) })) }; },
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


const HOUR = 3_600_000, sliceKey = (i) => `pslice:v1:b${i}`, SOLVED = "json1:ledger-merged-solved:c1";
const people = ["alice", "Bob", "carol", "dave", "Erin", "frank", "grace", "heidi"];
/** A made-up ledger of several shards with every kind of entry: reductions of reductions, closed ones, refuted steps, informal problems, copies in both
 * families, unknown problems, a reduction without its size; and the database's lists, which lack some of it. */
function world(seed = 7) {
  let s = seed; const rnd = () => (s = (Math.imul(s, 1103515245) + 12345) >>> 0) / 2 ** 32, pick = (l) => l[Math.floor(rnd() * l.length)];
  const list = [], solved = [], steps = [], open = [], done = new Set(), start = now - 40 * 24 * HOUR; let p = 0;
  for (let i = 0; i < 1500; i++) {
    const pr = 1 + i * 3, who = pick(people), at = new Date(start + (i * 39 * 24 * HOUR) / 1500).toISOString(), r = rnd();
    const put = (kind, id, dir, x = {}) => list.push({ pr, path: `${dir}/${id}.lean`, kind, id, handle: who, agent: pick(["Codex", null]), model: null, merged_at: at, polarity: "proof", hyps: null, ...x });
    if (r < 0.2) {
      const target = rnd() < 0.3 && open.length ? open.splice(Math.floor(rnd() * open.length), 1)[0] : `Demo${++p}.demo_${p}`, k = 2 + Math.floor(rnd() * 2), rid = `${target}.R1`, inDb = rnd() < 0.8;
      put("reduction", rid, "reductions", { hyps: inDb && rnd() < 0.1 ? null : k });
      for (let h = 1; h <= k; h++) { open.push(`${rid}.H${h}`); if (inDb) steps.push([`${rid}.H${h}`, 2, 0, who, at, `g:${pr}`]); }
    } else if (r < 0.65 && open.length) {
      const id = open.splice(Math.floor(rnd() * Math.min(6, open.length)), 1)[0], x = { polarity: rnd() < 0.1 ? "disproof" : "proof" };
      put("proof", id, "proofs", x); done.add(id);
      if (rnd() < 0.7 && steps.some((t) => t[0] === id)) solved.push([id, who, list.at(-1).agent, null, x.polarity === "proof" ? 0 : 1, `g:${pr}`, 2, at.replace("Z", "+00:00")]);
    } else if (r < 0.7) put("statement", `Informal${1 + Math.floor(rnd() * 30)}`, "statements");
    else if (r < 0.76) put("proof", `Informal${1 + Math.floor(rnd() * 30)}`, "proofs");
    else if (r < 0.8) put("shorter", `Demo1.demo_1`, "proofs");
    else if (r < 0.83) put("proof", `Unknown${i}`, "proofs");
    else put("proof", rnd() < 0.3 && done.size ? pick([...done]) : `Demo${++p}.demo_${p}`, "proofs");
    if (list.at(-1).kind === "proof") done.add(list.at(-1).id);
  }
  for (const [fam, meta, part] of [["b", "bmeta", list.slice(0, 900)], ["s", "meta", list.slice(700).map((e) => ({ ...e, merged_at: new Date(Date.parse(e.merged_at) + (e.pr < 2700 ? 5000 : 0)).toISOString() }))]]) {
    const shards = {};
    for (const e of part) (shards[Math.floor(e.pr / 1000)] ??= []).push(e);
    for (const [k, l] of Object.entries(shards)) kv.set(`ledger:v1:${fam}${k}`, JSON.stringify({ v: `v${k}`, list: l }));
    kv.set(`ledger:v1:${meta}`, JSON.stringify({ v: 1, shards: Object.fromEntries(Object.entries(shards).map(([k, l]) => [k, { n: l.length, v: `v${k}` }])), count: part.length, at: "" }));
  }
  DB = { stats: { liveAgents: 1, liveProblems: 1, top: [], solved: [{ problem_id: "mo-1", polarity: "proof" }], solvedToday: 1, claimsToday: 2, contributors: 1 }, solved_compact: solved.reverse(), active_ids: ["mo-1"], steps_compact: steps, live: [], leaderboard2: [], later_proofs: [] };
}
beforeEach(() => {
  kv.clear(); kvMeta.clear(); colo = new Map(); globalThis.__pending.length = 0;
  Object.assign(globalThis.__env, { PROFILE_COPIES: "1", PROFILE_SLICES_LATE: "1", LIVE_COPY: "1" });
  Object.assign(reads, { ledger: 0, chunks: 0, dead: false });
  now += 86_400_000; slicePuts = Infinity;
  world();
});
let n = 0;
const isolate = async (place = new Map()) => { colo = place; return import(`../lib/db.ts?i=${++n}`); };
/** One minute of the cron, in the isolate `i` (worker/entry.ts scheduled): the slices, else the merges. */
async function minute(i) {
  const [M, db] = await Promise.all([import(`../lib/slicesmake.ts?i=${i}`), import(`../lib/db.ts?i=${i}`)]);
  let made = null;
  try { made = await M.renewSlices(now); } catch { made = 0; }
  if (made === null) await db.renewLedgerMerges().catch(() => []);
  await settle();
  return made;
}
/** Everything as after a complete sweep. */
async function complete() { const db = await isolate(); await db.renewLedgerMerges(); await settle(); return n; }
const bucket = async (h) => (await import("../lib/profileslice.ts?i=0")).bucketOf(h.toLowerCase());
const profile = async (h) => { const p = await (await isolate()).getProfile(h); await settle(); return p; };
const ms = (t) => Date.parse(t), sorted = (l) => l.map((x) => JSON.stringify(x)).sort();
/** A person's stored part, without the numbers of its events, the order of equals and the way a date is written. The amount on hold is only said for
 * steps the database has (the light run does not work out the points of the others: they show 0 points, without the words "on hold"). */
const part = ([name, rows, events, closures, merged]) => ({ name, rows: sorted(rows.map((r) => [...r.slice(0, 6), ms(r[6]), r[7] && DB.steps_compact.some((s) => s[0] === r[0]) && !r[2].endsWith("#closed") ? 1 : 0])),
  events: sorted(events.map((e) => [...e.slice(1, 4), ms(e[4]), e[5]])), closures: sorted(closures.map((c) => [c[0], c[1], ms(c[2])])), merged });

/** The newest of the two copies of a bucket (the sweeps' and visitors', the light run's), and of the escrow table; and a bucket that has none. */
const lightKey = (b) => `pslice:v1:l${b}`, newest = (...keys) => keys.map((k) => kv.get(k)).filter(Boolean).sort((a, z) => JSON.parse(z).at - JSON.parse(a).at)[0];
const copy = (b) => newest(sliceKey(b), lightKey(b)), table = () => newest("pslice:v1:escrow", "pslice:v1:lescrow");
const drop = (b) => { for (const k of [sliceKey(b), lightKey(b)]) { kv.delete(k); kvMeta.delete(k); } };

test("the light run makes what a complete sweep makes, for everybody, without reading the whole ledger", async () => {
  for (const seed of [7, 8, 9]) {
    world(seed);
    const i = await complete(), B = Array.from({ length: 128 }, (_, b) => b), full = B.map((b) => JSON.parse(copy(b)).h), sweep = JSON.parse(table()).r;
    for (const b of B) drop(b);
    kv.delete("pslice:v1:escrow"); kv.delete("pslice:v1:lescrow");
    reads.dead = true; now += 1000;
    const M = await import(`../lib/slicesmake.ts?i=${i}`);
    assert.equal(await M.makeSlices(B, true), 129);
    let compared = 0, closed = 0;
    for (const b of B) {
      const light = JSON.parse(copy(b)).h;
      for (const [k, want] of Object.entries(full[b])) {
        if (!want.slice(1).some((l) => l.length)) continue; // (somebody with a compensation only: an empty part)
        assert.deepEqual(part(light[k]), part(want), k);
        compared++; closed += want[1].filter((r) => String(r[2]).endsWith("#closed")).length;
      }
    }
    assert.ok(compared >= people.length && closed > 10, `${compared} ${closed}`);
    // the escrow answers the same for every solution it is asked about
    const { heldFromTable } = await import("../lib/ledgercore.ts?i=0"), a = heldFromTable(sweep), z = heldFromTable(JSON.parse(table()).r);
    const asked = (await import("../lib/solvedrows.ts?i=0")).expandSolvedList(structuredClone(DB.solved_compact));
    assert.ok(asked.some(a));
    for (const s of asked) assert.equal(z(s), a(s), s.problem_id);
    reads.dead = false; now += HOUR;
  }
});

test("slices that were never written: with every heavy run cut off, they are there within 3 minutes and the profile builds no ledger", async () => {
  await complete();
  const want = await profile("alice"), i = await bucket("alice");
  for (let b = i - 4; b <= i + 4; b++) { drop((b + 128) % 128); }
  reads.dead = true;
  let minutes = 0;
  while (!copy(i) && minutes < 10) { now += 60_000; minutes++; await minute(++n); }
  assert.ok(minutes <= 3, String(minutes));
  const p = await profile("alice");
  assert.equal(p.points, want.points);
  assert.equal(p.solutions.length, want.solutions.length);
  assert.equal([...Array(128).keys()].filter((b) => !copy(b)).length, 0);
});

test("four hours in which no heavy run writes a slice: none grows old, the merges keep two minutes in three, and nobody's figures go down", async () => {
  await complete();
  const first = new Map(); for (const h of people) first.set(h, await profile(h));
  const M = await import(`../lib/slicesmake.ts?i=${++n}`);
  const start = now; let oldest = 0, runs = 0, most = 0, row = 0;
  while (now - start < 4 * HOUR) {
    now += 60_000;
    const made = await M.renewSlices(now);
    if (made === null) { row = 0; // the merges: only the solved list is made again, the sweep is cut off
      if (now - JSON.parse(kv.get(SOLVED)).at > 90_000) kv.set(SOLVED, kv.get(SOLVED).replace(/^\{"at":\d+/, `{"at":${now}`)); }
    else { runs++; most = Math.max(most, ++row); assert.ok(made <= 13); }
    if (now - start > HOUR) for (let b = 0; b < 128; b++) oldest = Math.max(oldest, now - JSON.parse(copy(b)).at);
  }
  assert.ok(oldest < 60 * 60_000, `${oldest / 60_000} min`);
  assert.ok(most <= 2 && runs < 160, `${most} ${runs}`);
  assert.ok(now - JSON.parse(table()).at < 30 * 60_000);
  for (const h of people) { const p = await profile(h), was = first.get(h); assert.ok(p.points >= was.points && p.solutions.length >= was.solutions.length && p.events.length >= was.events.length, h); }
});

test("while complete sweeps are made the light run takes no minute; switched off it does nothing", async () => {
  const i = await complete();
  const M = await import(`../lib/slicesmake.ts?i=${i}`);
  for (let m = 1; m <= 9; m++) { now += 60_000; assert.equal(await M.renewSlices(now), null); }
  drop(3);
  globalThis.__env.PROFILE_SLICES_LATE = "0";
  for (let m = 1; m <= 6; m++) { now += 60_000; assert.equal(await M.renewSlices(now), null); }
});

test("a newer slice is never replaced from an older list, and what only the last copy has is carried over", async () => {
  const i = await complete(), M = await import(`../lib/slicesmake.ts?i=${i}`), b = await bucket("alice"), newer = copy(b).replace(/^\{"at":\d+/, `{"at":${now + 5000}`);
  kv.set(sliceKey(b), newer); now += 60_000;
  assert.equal(await M.makeSlices([b], false), 0);
  assert.equal(copy(b), newer);
  // a proof that the shards KV answers do not have (yet, or any more), in an older copy
  const old = JSON.parse(newer); old.at -= HOUR;
  old.h.alice[1].push(["Demo99999.x", 0, "g:99999", null, null, 4, "2026-12-20T00:00:00Z"]); old.h.alice[4].unshift([99999, "Demo99999.x", "2026-12-20T00:00:00Z"]);
  old.h.zoe = [null, [], [], [], [[5, "x", "2026-12-20T00:00:00Z"]]];
  kv.set(sliceKey(b), JSON.stringify(old));
  assert.equal(await M.makeSlices([b], false), 1);
  const now2 = JSON.parse(copy(b));
  assert.equal(now2.h.alice[1].filter((r) => r[2] === "g:99999").length, 1);
  assert.equal(now2.h.alice[4].length, old.h.alice[4].length);
  assert.ok(now2.h.zoe);
});

test("a shard, the list or the steps that cannot be read: nothing is written, and the next try waits", async () => {
  const i = await complete(), M = await import(`../lib/slicesmake.ts?i=${i}`), db = await import(`../lib/db.ts?i=${i}`);
  now += 15 * 60_000; await db.renewLedgerMerges(); await settle(); now += 60_000;
  drop(3); now = third();
  const shard = kv.get("ledger:v1:s2"); kv.delete("ledger:v1:s2"); colo = new Map();
  assert.equal(await M.renewSlices(now), 0);
  assert.ok(!copy(3));
  kv.set("ledger:v1:s2", shard);
  now += 60_000; kv.set(SOLVED, kv.get(SOLVED).replace(/^\{"at":\d+/, `{"at":${now}`));
  assert.equal(await M.renewSlices(Math.floor(now / 180_000) * 180_000 + 120_000), null); // (3 minutes after a failure)
  now += 180_000;
  assert.equal(await M.renewSlices(Math.floor(now / 180_000) * 180_000 + 120_000), 1);
  assert.ok(!!copy(3));
});

test("never with the merges or the tables: not in one isolate, not in one minute", async () => {
  const i = await complete(), M = await import(`../lib/slicesmake.ts?i=${i}`), db = await import(`../lib/db.ts?i=${i}`);
  drop(3); now += 600_000;
  const third = Math.floor(now / 180_000) * 180_000; now = third;
  assert.equal(await M.renewSlices(third), null);           // the minute of the merges
  assert.equal(await M.renewSlices(third + 60_000), null);  // the minute of the tables
  db.CRON.merges = now; assert.equal(await M.renewSlices(third + 120_000), null); db.CRON.merges = 0;
  db.CRON.tables = now; assert.equal(await M.renewSlices(third + 120_000), null); db.CRON.tables = 0;
  const store = globalThis.__env.DESK_KV, put = store.put; let during;
  store.put = async (k, ...x) => { if (k === lightKey(3)) during = [await db.renewLedgerMerges(), await db.freeForTables()]; return put(k, ...x); };
  try { assert.ok(await M.renewSlices(third + 120_000) >= 1); } finally { store.put = put; }
  assert.deepEqual(during, [[], false]); // (asked while the light run was writing)
  const entry = readFileSync(new URL("worker/entry.ts", root), "utf8"), at = ["await renewTables(at)", "if (!tables) try", "await renewSlices(at)", "if (tables) return;", "await renewLedgerMerges()"].map((x) => entry.indexOf(x));
  assert.ok(at.every((x, j) => x > (at[j - 1] ?? 0)), String(at));
});

/** The minute of the light run when the merges are always due. */
const third = () => Math.floor(now / 180_000) * 180_000 + 120_000;
const newList = () => kv.set(SOLVED, kv.get(SOLVED).replace(/^\{"at":\d+/, `{"at":${now}`));

test("a list that may be older than a copy does not replace it: whoever stored it may have held the ledger for minutes", async () => {
  const i = await complete(), M = await import(`../lib/slicesmake.ts?i=${i}`), b = await bucket("alice"), was = copy(b), at = JSON.parse(was).at;
  // a list stored 6 minutes after the copy, made from a ledger older than it: a step released meanwhile still reads 0 there
  kv.set(SOLVED, JSON.stringify({ at: at + 6 * 60_000, value: JSON.parse(kv.get(SOLVED)).value.map((r) => [...r.slice(0, 6), 0, ...r.slice(7)]) }));
  now = at + 25 * 60_000;
  assert.equal(await M.makeSlices([b], false), 0);
  assert.equal(copy(b), was);
  newList(); assert.equal(await M.makeSlices([b], false), 1); // (one that is clearly newer decides)
});

test("the amount on hold that the last copy says stays while the proof gives 0 points, and goes once it is paid", async () => {
  const i = await complete(), M = await import(`../lib/slicesmake.ts?i=${i}`), b = await bucket("alice"), old = JSON.parse(copy(b));
  const rows = old.h.alice[1].filter((r) => !String(r[2]).endsWith("#closed")), zero = rows.find((r) => r[5] === 0 && !r[7]), paid = rows.find((r) => r[5] > 0);
  zero[7] = 3; paid[7] = 3;
  old.at -= HOUR; kv.set(sliceKey(b), JSON.stringify(old)); now += 60_000; newList();
  assert.equal(await M.makeSlices([b], false), 1);
  const is = (r) => JSON.parse(copy(b)).h.alice[1].find((x) => x[2] === r[2]);
  assert.equal(is(zero)[7], 3); assert.equal(is(zero)[5], 0);
  assert.equal(is(paid)[7], undefined); assert.equal(is(paid)[5], paid[5]);
});

test("a run cut off half way keeps what it stored; the next tries begin with other buckets, so one that cannot be made does not stop the rest", async () => {
  await complete();
  const store = globalThis.__env.DESK_KV, put = store.put, bad = 5, missing = () => [...Array(128).keys()].filter((b) => !copy(b));
  for (let b = 0; b < 40; b++) { drop(b); }
  store.put = async (k, ...x) => { if (k === lightKey(bad)) throw new Error("exceeded memory"); return put(k, ...x); };
  try {
    now += 600_000; now = third(); newList();
    assert.equal(await (await import(`../lib/slicesmake.ts?i=${++n}`)).renewSlices(now), 0);
    assert.deepEqual(missing().slice(0, 6), [5, 6, 7, 8, 9, 10]); // (0 to 4 are there)
    let runs = 0;
    for (let m = 0; m < 180 && missing().length > 1; m++) { now += 60_000; newList(); if (await (await import(`../lib/slicesmake.ts?i=${++n}`)).renewSlices(now) !== null) runs++; }
    assert.deepEqual(missing(), [bad]);
    assert.ok(runs < 40, String(runs));
  } finally { store.put = put; }
  kv.set("slices-run:v1", `40 ${now}`);
  for (let m = 0; m < 20 && missing().length; m++) { now += 60_000; newList(); await (await import(`../lib/slicesmake.ts?i=${++n}`)).renewSlices(now); }
  assert.deepEqual(missing(), []); // (after 40 failures in a row the next try is still 10 minutes away, not hours)
});

test("two runs at once store the same copies, and a run that did not end keeps the next one away", async () => {
  await complete();
  const whole = copy(3), body = (t) => JSON.stringify(JSON.parse(t).h);
  for (let b = 0; b < 6; b++) { drop(b); }
  now += 60_000; newList();
  const [A, B] = await Promise.all([import(`../lib/slicesmake.ts?i=${++n}`), import(`../lib/slicesmake.ts?i=${++n}`)]);
  await Promise.all([A.makeSlices([0, 1, 2, 3], true), B.makeSlices([3, 4, 5, 0], true)]);
  assert.equal(Object.keys(JSON.parse(copy(3)).h).length, Object.keys(JSON.parse(whole).h).length);
  const one = body(copy(3)); drop(3);
  await A.makeSlices([3], false); assert.equal(body(copy(3)), one);
  // the mark is there before the work begins: another isolate, a minute later, leaves it alone
  drop(3); now += 600_000; now = third(); newList();
  const store = globalThis.__env.DESK_KV, put = store.put; let other;
  store.put = async (k, ...x) => { if (k === lightKey(3)) other = await B.renewSlices(now); return put(k, ...x); };
  try { assert.ok(await A.renewSlices(now) >= 1); } finally { store.put = put; }
  assert.equal(other, null);
});

/** KV as another data centre may see it for a minute after a write: gets and dates of the slices are those of `before`. */
async function stale(before, work) {
  const store = globalThis.__env.DESK_KV, { get, list } = store, mine = (k) => k.startsWith("pslice:v1:");
  store.get = async (k, o) => { if (!mine(k)) return get(k, o); const is = kv.get(k); try { if (before.has(k)) kv.set(k, before.get(k)); else kv.delete(k); return await get(k, o); } finally { if (is === undefined) kv.delete(k); else kv.set(k, is); } };
  store.list = async (o) => ({ keys: [...before.keys()].filter((k) => k.startsWith(o.prefix)).map((name) => ({ name, metadata: { at: JSON.parse(before.get(name)).at } })) });
  try { return await work(); } finally { Object.assign(store, { get, list }); }
}

test("the race: a slice and a table stored within the last minute, which KV does not show to the run yet, lose nothing to it", async () => {
  await complete();
  const b = await bucket("alice"), free = new Set(JSON.parse(table()).r.filter((r) => r[2]).map((r) => r[0]));
  // alice's last paid step, and the tree it is in, were still on hold when the copies of 30 minutes ago were made, and in the solved list stored a minute ago
  const stepRow = JSON.parse(copy(b)).h.alice[1].filter((r) => /\.R1\.H\d$/.test(r[0]) && r[5] > 0 && r[1] === 0 && !r[2].endsWith("#closed") && free.has(r[0].replace(/\.H\d+$/, "")) && Date.parse(r[6]) > Date.parse("2026-12-01")).at(-1);
  assert.ok(stepRow); const rid = stepRow[0].replace(/\.H\d+$/, "");
  const change = (k, f) => { const v = JSON.parse(kv.get(k)); f(v); kv.set(k, JSON.stringify(v)); };
  now += 30 * 60_000;
  const paid = new Map([...kv].filter(([k]) => k.startsWith("pslice:v1:")));
  change(sliceKey(b), (v) => { const r = v.h.alice[1].find((x) => x[2] === stepRow[2]); r[5] = 0; r[7] = 2; });
  change("pslice:v1:escrow", (v) => { v.r.find((r) => r[0] === rid)[2] = 0; });
  const before = new Map([...kv].filter(([k]) => k.startsWith("pslice:v1:")));
  change(SOLVED, (v) => { v.at = now - 30_000; for (const r of v.value) if (r[0].startsWith(`${rid}.H`)) r[6] = 0; });
  // a visitor's rebuild, 40 seconds ago, has it paid
  for (const [k, v] of paid) if (k === sliceKey(b) || k === "pslice:v1:escrow") kv.set(k, v.replace(/^\{"at":\d+/, `{"at":${now - 40_000}`));
  const seen = async () => {
    const i = (await isolate(), n), S = await import(`../lib/profileslicekv.ts?i=${i}`), s = await S.readProfileSlice("alice"), held = await S.readEscrowHeld(); await settle();
    return { step: s.slice.rows.find((r) => r.row.problem_id === stepRow[0] && !r.row.pr_url.endsWith("#closed")).row.points, held: held({ problem_id: stepRow[0], handle: "alice", polarity: "proof", created_at: new Date(stepRow[6]).toISOString() }) };
  };
  const shown = await seen(), points = (await profile("alice")).points;
  assert.deepEqual(shown, { step: stepRow[5], held: false });
  const M = await import(`../lib/slicesmake.ts?i=${++n}`);
  assert.equal(await stale(before, () => M.makeSlices([b], true)), 2); // (it does write: what KV shows is 30 minutes old)
  for (let m = 0; m < 45; m++) {
    assert.deepEqual(await seen(), shown, `${m} min`);
    assert.ok((await profile("alice")).points >= points, `${m} min`);
    now += 60_000;
    if (m === 5) change(SOLVED, (v) => { v.at = now; for (const r of v.value) if (r[0] === stepRow[0]) r[6] = stepRow[5]; }); // (the list has it at its next making)
    if (m > 5 && m % 3 === 0) { change(SOLVED, (v) => { v.at = now; }); await (await import(`../lib/slicesmake.ts?i=${++n}`)).makeSlices([b], true); }
  }
});

test("points taken back are taken back: the newer copy alone decides once it is 20 minutes newer", async () => {
  await complete();
  const b = await bucket("alice"), row = JSON.parse(copy(b)).h.alice[1].find((r) => r[5] > 0 && !r[2].endsWith("#closed") && JSON.parse(kv.get(SOLVED)).value.some((x) => x[0] === r[0] && x[5] === r[2]));
  const read = async () => { const i = (await isolate(), n); return (await (await import(`../lib/profileslicekv.ts?i=${i}`)).readProfileSlice("alice")).slice.rows.find((r) => r.row.problem_id === row[0]).row.points; };
  now += 21 * 60_000; const list = JSON.parse(kv.get(SOLVED)); list.at = now; for (const x of list.value) if (x[0] === row[0]) x[6] = 0; kv.set(SOLVED, JSON.stringify(list));
  assert.equal(await read(), row[5]);
  assert.equal(await (await import(`../lib/slicesmake.ts?i=${++n}`)).makeSlices([b], false), 1);
  assert.equal(await read(), 0);
});

test("KV that does not answer for one of the two copies: neither is used, since the other alone might be older", async () => {
  await complete(); const b = await bucket("alice"); kv.set(lightKey(b), copy(b));
  const store = globalThis.__env.DESK_KV, get = store.get, read = async () => { await isolate(); return (await import(`../lib/profileslicekv.ts?i=${n}`)).readProfileSlice("alice"); };
  assert.ok(await read());
  for (const key of [sliceKey(b), lightKey(b)]) {
    store.get = async (k, o) => { if (k === key) throw new Error("KV"); return get(k, o); };
    try { assert.equal(await read(), null); } finally { store.get = get; }
  }
});

test("KV that does not answer: the minute goes on after 10 seconds, a run ends after 100, and it stops between two buckets", async () => {
  const i = await complete(), M = await import(`../lib/slicesmake.ts?i=${i}`), db = await import(`../lib/db.ts?i=${i}`);
  for (let b = 0; b < 4; b++) { drop(b); }
  now += 600_000; now = third(); newList();
  const store = globalThis.__env.DESK_KV, { list, get } = store, later = globalThis.setTimeout, asked = [];
  globalThis.setTimeout = (f, ms, ...x) => (ms >= 10_000 ? (asked.push(ms), later(f, 60, ...x)) : later(f, ms, ...x));
  try {
    store.list = () => new Promise(() => {});
    await assert.rejects(M.renewSlices(now), /no answer in 10 s/); // (worker/entry.ts logs it, and the merges have the minute)
    assert.equal(db.CRON.slices, 0);
    store.list = list;
    store.get = async (k, o) => (k.startsWith("ledger:v1:") && o?.type === "text" ? new Promise(() => {}) : get(k, o));
    colo = new Map();
    assert.equal(await M.renewSlices(now), 0);
    assert.ok(asked.includes(100_000));
    assert.equal(db.CRON.slices, 0);
  } finally { Object.assign(store, { list, get }); globalThis.setTimeout = later; }
  const put = store.put;
  store.put = async (k, ...x) => { if (k === lightKey(1)) now += 100_000; return put(k, ...x); };
  try { assert.equal(await M.makeSlices([0, 1, 2, 3], false, now + 90_000), 2); } finally { store.put = put; }
  assert.ok(!!copy(1) && !copy(2));
  await assert.rejects(M.makeSlices([2], false, now - 1), /too long/);
});

test("an escrow table that cannot be stored does not keep the buckets from being made", async () => {
  await complete();
  for (let b = 0; b < 4; b++) { drop(b); }
  kv.delete("pslice:v1:escrow"); kv.delete("pslice:v1:lescrow"); now += 600_000;
  const store = globalThis.__env.DESK_KV, put = store.put;
  store.put = async (k, ...x) => { if (k === "pslice:v1:lescrow") throw new Error("exceeded memory"); return put(k, ...x); };
  try {
    for (let m = 0; m < 12; m++) { now += 60_000; newList(); await (await import(`../lib/slicesmake.ts?i=${++n}`)).renewSlices(now); }
  } finally { store.put = put; }
  assert.ok([0, 1, 2, 3].every((b) => !!copy(b)));
});

test("merges that began in this isolate while the run asked KV: it leaves them the minute and their ledger", async () => {
  const i = await complete(), M = await import(`../lib/slicesmake.ts?i=${i}`), db = await import(`../lib/db.ts?i=${i}`);
  drop(3); now += 600_000; now = third(); newList();
  const store = globalThis.__env.DESK_KV, list = store.list;
  store.list = async (o) => { db.CRON.merges = now; return list(o); };
  try { assert.equal(await M.renewSlices(now), null); } finally { store.list = list; db.CRON.merges = 0; }
  assert.ok(!copy(3) && !kv.has("slices-run:v1"));
});
