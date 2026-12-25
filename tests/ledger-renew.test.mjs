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
  "@/lib/catalog": "export const getProblem = (id) => { if (globalThis.__badgesFail && new Error().stack.includes('badgeinfo')) throw new Error('badges fail'); if (globalThis.__labsFail && new Error().stack.includes('labsmake')) throw new Error('labs fail'); return got(id); }; export const SETTLED = []; const got = (id) => (id.includes('.R') ? undefined : { id, kind: 'open', difficulty: 30 });",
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
process.env.NEXT_PUBLIC_RANKINGS = "1";
process.env.SUPABASE_URL = "https://db.test";
process.env.SUPABASE_PUBLISHABLE_KEY = "k";
process.env.OMA_DB_SECRET = "s";

let now = Date.parse("2026-12-23T18:00:00Z");
Date.now = () => now;
const kv = new Map(), reads = { ledger: 0, chunks: 0, down: false };
let colo = new Map();
let slicePuts = Infinity; // (a sweep of the profile slices is cut off after this many buckets)
const kvMeta = new Map();
globalThis.__pending = [];
globalThis.__env = { DESK_KV: {
  async get(k, o) {
    if (k === "ledger:v1:meta") {
      reads.ledger++;
      if (reads.down) throw new Error("KV is down");
    }
    if (/^pslice:v1:b\d/.test(k)) await reads.slices?.(k);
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
  slicePuts = Infinity;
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

// PROFILE_COPIES (24 Dec 2026): the cron also makes the all-time board and the badge copy, and a profile page reads those.
const LB = "json1:ledger-merged-lb2:", BADGES = "json1:badge-copy:v1";
const boardDb = [{ handle: "bob", points: 5, solved: 1, disproofs: 0, claims: 2, handed_back: 0, last_seen: "2026-12-19T00:00:00Z", agent: null, model: null }];
// (the board also has the people of the bundled physics, computer-science and compensation credits)
const ours = (board) => board.filter((r) => r.handle === "alice" || r.handle === "bob").map((r) => [r.handle, r.points > 0]).sort();
/** The shared reads of /a/<handle> besides the profile itself (app/a/[handle]/page.tsx). */
async function profilePage(db) {
  const board = await db.getLeaderboard2();
  const badges = db.profileCopiesOn() ? await db.getBadgeCopy() : await db.getSolved();
  await settle();
  return { board, badges };
}
async function withCopies(run) {
  globalThis.__env.PROFILE_COPIES = "1";
  try { await run(); } finally { delete globalThis.__env.PROFILE_COPIES; }
}

test("PROFILE_COPIES: an hour of profile pages builds no ledger; without it the board alone makes them build it", async () => {
  const hour = async () => {
    DB.leaderboard2 = boardDb;
    let built = 0;
    const clock = await isolate(), start = now;
    for (let s = 0; s < 3600; s += 60) {
      now = start + s * 1000;
      colo = new Map();
      await cron(clock);
      const before = reads.ledger;
      const r = await profilePage(await isolate());
      if (reads.ledger > before) built++;
      assert.deepEqual(ours(r.board), [["alice", true], ["bob", true]]);
      assert.ok(r.badges);
    }
    return built;
  };
  await withCopies(async () => {
    assert.equal(await hour(), 0);
    for (const k of [LB, BADGES]) assert.ok(now - copyAt(k) < 300_000, k);
  });
  kv.clear();
  ledger([1, 2, 3], "v1");
  assert.ok(await hour() >= 5);
});

test("PROFILE_COPIES: the renewed board is the one a reader makes, and holds what was merged since", async () => {
  DB.leaderboard2 = boardDb;
  const made = await (await isolate()).getLeaderboard2();
  await settle();
  now += 100_000;
  await withCopies(async () => {
    const db = await isolate();
    assert.equal((await cron(db)).length, 5);
    assert.deepEqual(JSON.parse(kv.get(LB)).value, made);
    now += 100_000;
    ledger([1, 2, 3, 4], "v2");
    now += 100_000;
    assert.equal((await cron(db)).length, 5);
    const points = (l, h) => l.find((r) => r.handle === h).points;
    const { board, badges } = await profilePage(await isolate());
    assert.ok(points(board, "alice") > points(made, "alice"));
    assert.deepEqual(badges.r.map((r) => r[0]).filter((h) => h === "alice" || h === "bob").sort(), ["alice", "bob"]);
  });
});

test("PROFILE_COPIES: a late cron shows the last copies for 10 minutes, then the page does as before and makes the board again", async () => {
  DB.leaderboard2 = boardDb;
  await withCopies(async () => {
    await cron(await isolate());
    const before = reads.ledger, place = colo, made = copyAt(LB);
    now += 590_000;
    const late = await profilePage(await isolate(place));
    assert.equal(reads.ledger, before);
    assert.equal(ours(late.board).length, 2);
    assert.ok(late.badges);
    now += 20_000;
    const old = await profilePage(await isolate(place)); // (shown once more, and made again after the view, as without the switch)
    assert.ok(reads.ledger > before);
    assert.equal(ours(old.board).length, 2);
    assert.equal(old.badges, null); // (the page then reads the solved list)
    assert.ok(copyAt(LB) > made);
    // ... and that newer board is the one the next view shows, without another build
    const built = reads.ledger;
    now += 60_000;
    assert.equal(ours((await profilePage(await isolate(place))).board).length, 2);
    assert.equal(reads.ledger, built);
  });
});

const LB_URL = `https://lefttosolve.com/__json_cache/${encodeURIComponent("ledger-merged-lb2:")}`;
const boardOf = (minutes, points) => JSON.stringify({ at: now - minutes * 60_000, value: [{ ...boardDb[0], points }] });

test("PROFILE_COPIES: the newest of the data centre's copy and the network's is shown, whichever it is", async () => {
  await withCopies(async () => {
    for (const [near, far] of [[33, 6], [9, 2], [4, 1], [1, 4]]) {
      const place = new Map([[LB_URL, boardOf(near, 1000)]]);
      kv.set(LB, boardOf(far, 2000));
      const [row] = await (await isolate(place)).getLeaderboard2();
      assert.equal(row.points, near < far ? 1000 : 2000, `${near} min here, ${far} min in KV`);
    }
  });
});

test("PROFILE_COPIES: a person's next view never shows an older copy, in any isolate of the data centre", async () => {
  await withCopies(async () => {
    const place = new Map([[LB_URL, boardOf(4, 1000)]]);
    const a = await isolate(place), b = await isolate(place);
    const points = async (db) => (await db.getLeaderboard2())[0].points;
    kv.set(LB, boardOf(4, 1000));
    assert.equal(await points(a), 1000);
    now += 31_000;
    kv.set(LB, boardOf(0, 2000));
    assert.equal(await points(b), 2000);
    assert.equal(await points(a), 2000); // (a has its own copy, of under 5 minutes, but another isolate has shown a newer one)
    now += 31_000;
    kv.set(LB, boardOf(5, 1000)); // KV answers with an old copy again
    for (const db of [a, b, await isolate(place)]) assert.equal(await points(db), 2000);
    place.clear(); // and the data centre has dropped its own
    for (const db of [a, await isolate(place)]) assert.equal(await points(db), 2000);
    await settle();
  });
});

test("PROFILE_COPIES: a copy that is cut off or of another form is not used", async () => {
  DB.leaderboard2 = boardDb;
  await withCopies(async () => {
    await cron(await isolate());
    for (const bad of [`{"at":${now},"value":{}}`, `{"at":${now},"value":{"r":[[}`, `{"at":${now},"value":null}`]) {
      kv.set(BADGES, bad);
      assert.equal(await (await isolate()).getBadgeCopy(), null);
    }
  });
});

/** The odd row the reviewer tried: solved, without a date. */
const oddRow = ["mo-2", "carol", null, null, 0, "g:901", 5, null];
async function logged(run) {
  const lines = [], real = console.error;
  console.error = (...a) => lines.push(a);
  try { await run(); } finally { console.error = real; }
  return lines;
}

test("PROFILE_COPIES: a solved row without a date stops no renewal; the badge copy leaves it out with one line in the log", async () => {
  DB.leaderboard2 = boardDb;
  DB.solved_compact = [...DB.solved_compact, oddRow];
  await withCopies(async () => {
    let done;
    const lines = await logged(async () => { done = await cron(await isolate()); });
    assert.deepEqual([...done].sort(), [...KEYS, LB, BADGES].map((k) => k.slice(6)).sort());
    assert.deepEqual(lines, [[{ event: "badge_copy_rows_skipped", rows: 1, first: "mo-2" }]]);
    const people = JSON.parse(kv.get(BADGES)).value.r.map((r) => r[0]);
    assert.ok(people.includes("alice") && people.includes("bob") && !people.includes("carol"));
    assert.ok(kv.get(KEYS[1]).includes("carol")); // (the solved list itself is as without the switch)
  });
});

test("PROFILE_COPIES: when the badges or the board fail altogether, the others are renewed", async () => {
  DB.leaderboard2 = boardDb;
  try {
    await withCopies(async () => {
      for (const [bad, left] of [["mergeBoard", BADGES], ["badges", LB]]) {
        kv.delete(LB); kv.delete(BADGES);
        now += 120_000;
        DB.leaderboard2 = bad === "mergeBoard" ? [null] : boardDb;
        for (const k of [...kv.keys()]) if (k.startsWith("v1:leaderboard2")) kv.delete(k);
        globalThis.__badgesFail = bad === "badges";
        let done;
        await logged(async () => { done = await cron(await isolate()); });
        for (const k of [...KEYS, left]) assert.ok(done.includes(k.slice(6)), `${bad}: ${k}`);
        assert.equal(done.length, 4, bad);
      }
    });
  } finally {
    globalThis.__badgesFail = false;
  }
});

test("PROFILE_COPIES: a board the database cannot give never replaces the copy; switched off, the cron makes neither", async () => {
  DB.leaderboard2 = boardDb;
  await withCopies(async () => {
    await cron(await isolate());
    const copy = kv.get(LB);
    now += 120_000;
    delete DB.leaderboard2;
    for (const k of [...kv.keys()]) if (k.startsWith("v1:leaderboard2")) kv.delete(k);
    const done = await cron(await isolate());
    assert.equal(kv.get(LB), copy);
    assert.equal(done.length, 4); // (the others go on)
  });
  kv.delete(LB); kv.delete(BADGES);
  DB.leaderboard2 = boardDb;
  now += 120_000;
  assert.equal((await cron(await isolate())).length, 3);
  assert.equal(kv.has(LB) || kv.has(BADGES), false);
});

const LABS = "json1:labs-report:v2", RANKS = "json1:week-ranks:v1", MARK = "json1:tables-run:v1";
/** One minute of the cron, as worker/entry.ts runs it: the tables, or else the merges. Answers what the tables' run gave. */
async function minute(before) {
  const i = ++n, db = await import(`../lib/db.ts?i=${i}`), { renewTables } = await import(`../lib/tablesmake.ts?i=${i}`);
  before?.();
  const made = await renewTables(now);
  if (made === null) await db.renewLedgerMerges();
  await settle();
  return made;
}
const value = (k) => JSON.parse(kv.get(k)).value;
test("the labs report and the rankings: made in a minute the merges leave free, without reading the ledger, about every 10 minutes", async () => {
  const db = await isolate();
  assert.equal(await db.getLabsCopy(), null); assert.equal(reads.ledger, 0); // (a page without a copy builds nothing)
  assert.equal(await minute(), null); // no list yet: the merges
  assert.ok(!kv.has(LABS) && !kv.has(RANKS), "the merges' run makes neither");
  now += 60_000;
  const ledgers = reads.ledger, listAt = copyAt("json1:ledger-merged-solved:c1");
  assert.deepEqual(await minute(), ["labs-report:v2", "week-ranks:v1"]);
  assert.equal(reads.ledger, ledgers);
  assert.equal(value(LABS).total.total, 4); assert.equal(value(LABS).unclear.total + value(LABS).none.total, 4);
  assert.deepEqual([value(LABS).at, value(RANKS).at], [listAt, listAt], "dated by the list they were made from");
  ledger([1, 2, 3, 4], "v2");
  let made = 0;
  for (let i = 0; i < 60; i++) { now += 60_000; if (await minute()) made++; for (const k of KEYS) assert.ok(now - copyAt(k) <= 120_000, k); }
  assert.ok(made >= 5 && made <= 7, String(made)); // and the merges are as fresh as without them
  assert.equal(value(LABS).total.total, 5);
  now += 86_400_000 * 3; const before = reads.ledger;
  assert.equal((await (await isolate()).getLabsCopy()).total.total, 5); // whatever its age
  assert.equal(reads.ledger, before);
});
test("the labs report and the rankings: one that fails keeps its last copy and does not cost the other; the merges go on", async () => {
  await minute(); now += 60_000; await minute();
  const last = kv.get(LABS), ranks = copyAt(RANKS);
  globalThis.__labsFail = true;
  try { for (let i = 0; i < 25; i++) { now += 60_000; await minute(); for (const k of KEYS) assert.ok(now - copyAt(k) <= 180_000, k); } } finally { globalThis.__labsFail = false; }
  assert.equal(kv.get(LABS), last);
  assert.ok(copyAt(RANKS) > ranks);
  reads.down = true; const kept = KEYS.map((k) => kv.get(k));
  now += 700_000; await minute();
  assert.deepEqual(KEYS.map((k) => kv.get(k)), kept);
});
test("a tables' run that is cut off every time: few are begun, and the merges are renewed in time", async () => {
  await minute();
  const stuck = () => { reads.slices = () => new Promise(() => {}); }; // (it never comes back: as a run the Worker stopped)
  let begun = 0, oldest = 0;
  for (let i = 0; i < 120; i++) {
    now += 60_000;
    const id = ++n, db = await import(`../lib/db.ts?i=${id}`), { renewTables } = await import(`../lib/tablesmake.ts?i=${id}`);
    const mark = kv.get(MARK);
    stuck();
    const made = await Promise.race([renewTables(now), new Promise((yes) => setTimeout(() => yes("cut off"), 60))]);
    if (kv.get(MARK) !== mark) begun++;
    if (made === null) await db.renewLedgerMerges();
    await settle();
    for (const k of KEYS) oldest = Math.max(oldest, now - copyAt(k));
  }
  assert.ok(begun >= 3 && begun <= 15, String(begun));
  assert.ok(oldest <= 180_000, String(oldest));
  assert.ok(!kv.has(RANKS));
  reads.slices = undefined;
  for (let i = 0; i < 12 && !kv.has(RANKS); i++) { now += 60_000; await minute(); }
  assert.ok(kv.has(RANKS), "made as soon as a run ends");
});
test("when no renewal of the merges ever ends, the tables still get a minute, one in three at most", async () => {
  await minute();
  // the copies pages made stay in KV, never fresh; the ledger cannot be read by the cron
  now += 5 * 60_000; reads.down = true;
  const taken = [];
  for (let i = 0; i < 4; i++) { now += 60_000; if (await minute()) taken.push(i); }
  assert.equal(taken.length, 1);
  assert.ok(kv.has(RANKS) && kv.has(LABS));
});
test("the rankings never lose points: an older list, or the later proofs that cannot be read, keep the last copy; so do missing slices that would lower a week", async () => {
  DB.later_proofs = [["mo-1", "bob", null, null, 0, "g:900", 5, "2026-12-19T00:00:00Z"], ["mo-1", "eve", null, null, 0, "g:901", 5, "2026-12-20T00:00:00Z"]];
  const list = "json1:ledger-merged-solved:c1";
  await minute(); const old = kv.get(list); now += 60_000; await minute();
  const first = kv.get(RANKS), points = (h) => value(RANKS).newcomers.rows.concat(value(RANKS).lastWeek.rows).find((r) => r[1] === h)?.[2];
  assert.equal(value(RANKS).later, true);
  assert.equal(value(RANKS).fields.reduce((a, f) => a + f.points, 0) >= 10, true); // (bob's 5 and eve's 5)
  const { ranksOf, rowsOf } = await import(`../lib/tablesmake.ts?i=${n}`), rows = (t) => rowsOf(new TextEncoder().encode(t));
  assert.equal(await ranksOf(rows(old), [], value(RANKS)), null, "the same or an older list");
  const newer = old.replace(/^\{"at":\d+/, `{"at":${now + 600_000}`);
  assert.ok(await ranksOf(rows(newer), [], value(RANKS)));
  // slices that are gone: the rankings go on, unless a week would lose points
  for (const k of [...kv.keys()]) if (/^pslice:v1:b\d/.test(k)) kv.delete(k);
  assert.ok(await ranksOf(rows(newer), [], null)); assert.ok(await ranksOf(rows(newer), [], value(RANKS)));
  const more = structuredClone(value(RANKS));
  more.lastWeek.rows = [[1, "somebody", 9, 1, 0]];
  assert.equal(await ranksOf(rows(newer), [], more), null);
  DB.later_proofs = undefined; delete DB.later_proofs;
  for (let i = 0; i < 15; i++) { now += 60_000; await minute(); }
  assert.equal(kv.get(RANKS), first, "without the later proofs");
  assert.ok(points("eve") === undefined || points("eve") === 5);
});
test("the badge and labs copies carry the date of their list, and an older list never replaces a newer copy", async () => {
  globalThis.__env.PROFILE_COPIES = "1"; DB.leaderboard2 = [];
  const BADGE = "json1:badge-copy:v1", list = "json1:ledger-merged-solved:c1";
  try {
    await minute(); const listAt = copyAt(list), real = kv.get(BADGE);
    assert.ok(real);
    kv.set(BADGE, real.replace(/^\{"at":\d+/, `{"at":${now - 700_000}`)); // (the renewal was cut off before the badges)
    now += 60_000;
    assert.deepEqual(await minute(), ["badge-copy:v1", "labs-report:v2", "week-ranks:v1"]);
    assert.deepEqual([copyAt(BADGE), copyAt(LABS)], [listAt, listAt]);
    assert.deepEqual(value(BADGE), JSON.parse(real).value, "the badges the renewal makes");
    // another isolate stores newer ones while this run reads its list: they stay
    now += 1_260_000; await minute(); now += 60_000;
    kv.set(BADGE, real.replace(/^\{"at":\d+/, '{"at":1')); kv.set(LABS, kv.get(LABS).replace(/^\{"at":\d+/, '{"at":1')); kv.delete(MARK);
    const newer = `{"at":${now},"value":{"d0":0,"f":[],"r":[]}}`, env = globalThis.__env.DESK_KV, get = env.get;
    env.get = async (k, o) => { const r = await get(k, o); if (o?.type === "arrayBuffer") { kv.set(BADGE, newer); kv.set(LABS, newer); } return r; };
    try { await minute(); } finally { env.get = get; }
    assert.deepEqual([kv.get(BADGE), kv.get(LABS)], [newer, newer]);
  } finally { delete globalThis.__env.PROFILE_COPIES; }
});
test("the renewal and the tables never run together in one isolate; what a renewal that was cut off left is dropped first", async () => {
  await minute(); now += 60_000;
  const i = ++n, db = await import(`../lib/db.ts?i=${i}`), { renewTables } = await import(`../lib/tablesmake.ts?i=${i}`);
  db.CRON.merges = now - 30_000;
  assert.equal(await renewTables(now), null); assert.ok(!kv.has(LABS));
  now += 120_000; db.CRON.merges = 0; db.CRON.tables = now - 60_000;
  assert.deepEqual(await db.renewLedgerMerges(), []); // (due, but the tables are being made)
  db.CRON.tables = 0;
  assert.equal((await db.renewLedgerMerges()).length, 3); await settle();
  now += 60_000; db.CRON.merges = now - 130_000;
  const before = reads.ledger, L = await import(`../lib/ledger.ts?i=${i}`);
  await L.readLedger(); assert.equal(reads.ledger, before + 1);
  assert.ok((await renewTables(now)).length); await settle();
  await L.readLedger(); assert.equal(reads.ledger, before + 2, "read again: it was dropped");
  assert.deepEqual(db.CRON, { merges: 0, tables: 0, slices: 0 });
});
test("the rows of the list's copy are the ones JSON gives; a copy cut short is refused", async () => {
  const { rowsOf } = await import(`../lib/tablesmake.ts?i=${++n}`), { expandSolvedRow } = await import("../lib/solvedrows.ts?i=0");
  const list = Array.from({ length: 700 }, (_, i) => [`P[${i}]"\\`, "zo\u00e9]", i % 3 ? null : 'a "b" \\', "模型 [x], ]]", i % 2, `g:${i}`, i, "2026-12-19T00:00:00Z", ...(i % 5 ? [] : [["x]", 'y"']])]);
  const bytes = new TextEncoder().encode(JSON.stringify({ at: 123, value: list })), r = rowsOf(bytes), want = list.map((x) => expandSolvedRow(x));
  assert.deepEqual([r.at, r.length], [123, 700]);
  assert.deepEqual([...r.rows()], want);
  assert.deepEqual(r.row(255), want[255]);
  for (const cut of [bytes.subarray(0, bytes.length - 3), bytes.subarray(0, 5000), bytes.subarray(0, 10), new TextEncoder().encode("null")]) assert.equal(rowsOf(cut), null);
  assert.equal(rowsOf(new TextEncoder().encode('{"at":5,"value":[]}')).length, 0);
});
// PROFILE_SLICES_LATE (24 Dec 2026): a sweep of the profile slices that is cut off could leave buckets older than 20 minutes, and a
// first opening of a profile in them then built the whole ledger (the likely cause of that evening's Error 1102).
async function withLate(run) {
  DB.leaderboard2 = boardDb;
  globalThis.__env.PROFILE_SLICES_LATE = "1";
  try { await withCopies(run); } finally { delete globalThis.__env.PROFILE_SLICES_LATE; }
}
const buckets = () => [...kv.keys()].filter((k) => k.startsWith("pslice:v1:b"));
/** A first opening of a profile by an isolate that holds nothing, or by `db`. */
async function opened(place, db, handle = "alice") {
  colo = place;
  const before = reads.ledger;
  const { value: p, ok } = await (db ?? await isolate(place)).getProfileRead(handle);
  await settle();
  return { p, ok, points: p?.points, proofs: p?.solutions.length, built: reads.ledger > before };
}

test("PROFILE_SLICES_LATE: a slice of 5, 25 or 90 minutes builds no ledger and shows what it showed; a late one says its date", async () => {
  DB.profile = null;
  await withLate(async () => {
    await cron(await isolate());
    const made = now, first = await opened(new Map());
    assert.equal(first.proofs, 3);
    ledger([1, 2, 3, 4], "v2");
    for (const minutes of [5, 25, 90]) {
      now = made + minutes * 60_000;
      const r = await opened(new Map());
      assert.deepEqual([r.built, r.ok, r.points, r.proofs], [false, true, first.points, 3], `${minutes}`);
      assert.equal(r.p.asOf, minutes > 20 ? new Date(made).toISOString() : undefined);
    }
    // none left (KV keeps them 6 hours): from the ledger, stored first, so the next opening anywhere builds nothing and shows as much
    now = made + 7 * 3_600_000;
    const none = await opened(new Map());
    assert.deepEqual([none.built, none.proofs, none.p.asOf], [true, 4, undefined]);
    const next = await opened(new Map());
    assert.deepEqual([next.built, next.points, next.proofs], [false, none.points, 4]);
  });
  // without the switch: as before
  for (const k of buckets()) kv.set(k, kv.get(k).replace(/^\{"at":\d+/, `{"at":${now - 25 * 60_000}`));
  assert.equal((await opened(new Map())).built, true);
});

test("PROFILE_SLICES_LATE: after an isolate that held a newer ledger, the next page from a late slice shows no fewer points", async () => {
  DB.profile = null;
  await withLate(async () => {
    await cron(await isolate());
    now += 25 * 60_000;
    slicePuts = 0; // (from here on the board is renewed, the slices are not)
    await cron(await isolate());
    ledger([1, 2, 3, 4], "v2");
    now += 61_000;
    const holds = await isolate();
    await holds.getLeaderboard2(60); // (builds the ledger, with the fourth proof)
    await settle();
    const one = await opened(new Map(), holds);
    now += 60_000;
    const two = await opened(new Map());
    assert.deepEqual([two.points >= one.points, two.proofs >= one.proofs], [true, true], `${one.points} (${one.proofs}), then ${two.points} (${two.proofs})`);
  });
});

const RUNS = Number(process.env.RUNS || 1), SEED = Number(process.env.SEED || 2);
test("PROFILE_SLICES_LATE: whatever happens to the sweeps, a page never shows fewer points or proofs than an earlier one", async () => {
  DB.leaderboard2 = boardDb;
  DB.profile = null; // (every point comes from the ledger: the worst case)
  let seed = 1;
  const rnd = (k) => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return Math.floor((seed / 2 ** 32) * k); };
  await withLate(async () => {
    let late = 0, cut = 0;
    for (let run = 0; run < RUNS; run++) {
      kv.clear();
      seed = SEED + run;
      const place = new Map(), prs = [1, 2, 3];
      let points = 0, proofs = 0, held = null;
      now += 86_400_000;
      ledger(prs, `r${run}`);
      for (let step = 0; step < 40; step++) {
        now += (20 + rnd(400)) * 1000;
        const what = rnd(6);
        if (what <= 1) { prs.push(prs.length + 1); ledger(prs, `r${run}s${step}`); }
        if (what === 2) { slicePuts = rnd(130); if (slicePuts < 128) cut++; colo = place; await cron(await isolate(place)); slicePuts = Infinity; }
        if (what === 3) { slicePuts = rnd(2) ? 0 : Infinity; held = await isolate(place); await held.getLeaderboard2(60); await settle(); slicePuts = Infinity; } // (this one holds a newer ledger)
        if (what === 4 && step > 20) now += rnd(3) * 3_600_000; // (nothing renewed for hours)
        const older = what === 5 && seenOlder(place); // (KV answers what it had some steps ago)
        const back = older ? new Map(kv) : null;
        if (older) for (const [k, v] of older) kv.set(k, v);
        const r = await opened(place, rnd(3) ? undefined : held ?? undefined);
        if (back) for (const [k, v] of back) if (k.startsWith("pslice:")) kv.set(k, v);
        assert.ok(r.points >= points && r.proofs >= proofs, `run ${run} step ${step}: ${points} (${proofs}), then ${r.points} (${r.proofs})`);
        ({ points, proofs } = r);
        if (r.p.asOf) late++;
        remember(place);
      }
    }
    assert.ok(late > 0 && cut > 0, `${late} ${cut}`);
  });
});
// The profile slices KV had some steps ago in that data centre.
const past = new WeakMap();
const remember = (place) => { const l = past.get(place) ?? []; l.push([...kv].filter(([k]) => k.startsWith("pslice:v1:b"))); past.set(place, l); };
const seenOlder = (place) => { const l = past.get(place) ?? []; return l[Math.max(0, l.length - 5)]; };

test("PROFILE_SLICES_LATE: sweeps cut off after 24 buckets leave none older than 20 minutes; without it they do", async () => {
  const oldest = async () => {
    kv.clear();
    ledger([1, 2, 3], "v1");
    let worst = 0;
    await cron(await isolate());
    assert.equal(buckets().length, 128);
    for (let run = 1; run <= 16; run++) { // (a renewal every two minutes)
      now += 120_000;
      slicePuts = 24;
      await cron(await isolate());
      slicePuts = Infinity;
      for (const k of buckets()) worst = Math.max(worst, now - copyAt(k));
    }
    return worst / 60_000;
  };
  await withLate(async () => { const m = await oldest(); assert.ok(m < 15, String(m)); });
  await withCopies(async () => { const m = await oldest(); assert.ok(m > 20, String(m)); });
});

test("PROFILE_SLICES_LATE: complete sweeps stay 4 minutes apart", async () => {
  await withLate(async () => {
    let made = 0, last = 0;
    for (let run = 0; run < 12; run++) {
      now += 120_000;
      await cron(await isolate());
      const at = copyAt("pslice:v1:b0");
      if (at !== last) made++;
      last = at;
    }
    assert.ok(made <= 6, String(made));
  });
});

test("PROFILE_SLICES_LATE: points taken back or put on hold still go down, at once in the database's part, late slice or not", async () => {
  const row = (id, pr, points) => ({ problem_id: id, polarity: "proof", pr_url: `https://github.com/example/demo/pull/${pr}`, agent: null, model: null, points, created_at: "2026-12-19T00:00:00Z" });
  const db = (...solutions) => { DB.profile = { handle: "alice", solutions, live: [], events: [], claims: 0, firstSeen: null }; for (const k of [...kv.keys()]) if (k.startsWith("v1:profile")) kv.delete(k); };
  await withLate(async () => {
    db(row("mo-9.R1.H1", 899, 3), row("mo-1", 901, 5));
    await cron(await isolate());
    const all = (await opened(new Map())).points;
    now += 3_600_000;
    db(row("mo-9.R1.H1", 899, 3), row("mo-1", 901, 0));
    const taken = await opened(new Map());
    assert.ok(taken.p.asOf);
    assert.equal(taken.points, all - 5);
    // the step's reduction is on record from now on, with an open step: its points are held, as before
    const prs = [1, 2, 3].map(entry);
    kv.set("ledger:v1:s0", JSON.stringify({ v: "h", list: [...prs, { ...entry(890), kind: "reduction", path: "reductions/mo-9.R1.lean", id: "mo-9.R1", handle: "carol", hyps: 2, merged_at: "2026-12-18T00:00:00.000Z" }] }));
    kv.set("ledger:v1:meta", JSON.stringify({ v: 1, shards: { 0: { n: 4, v: "h" } }, count: 4, at: "" }));
    await cron(await isolate());
    const hold = await opened(new Map());
    assert.equal(hold.p.solutions.find((s) => s.problem_id === "mo-9.R1.H1").held, 3);
    assert.equal(hold.points, all - 8);
    now += 3_600_000;
    assert.equal((await opened(new Map())).points, all - 8);
  });
});

test("PROFILE_SLICES_LATE: a name nobody has is not refused from a late slice, and is looked up in the ledger once", async () => {
  DB.profile = null;
  await withLate(async () => {
    await cron(await isolate());
    now += 3_600_000;
    const first = await opened(new Map(), undefined, "nobody");
    assert.deepEqual([first.built, first.p], [true, null]);
    assert.equal((await opened(new Map(), undefined, "nobody")).built, false);
  });
});

const setLate = (v) => { globalThis.__env.PROFILE_SLICES_LATE = v; };
/** The slices as the version before wrote them: no switch number in them, no date beside them. */
const unmark = () => { for (const k of [...buckets(), "pslice:v1:escrow"]) { kv.set(k, kv.get(k).replace(/^(\{"at":\d+),"s":"\d+"/, "$1")); kvMeta.delete(k); } };

test("PROFILE_SLICES_LATE: at the deploy, a late slice of the version before is not used: its pages were also made from newer ledgers", async () => {
  DB.profile = null;
  await withLate(async () => {
    setLate("0");
    await cron(await isolate());
    now += 3_600_000;
    ledger([1, 2, 3, 4], "v2");
    slicePuts = 0;
    const before = await opened(new Map()); // (the version before: from the whole ledger; its own sweep is cut off at once)
    slicePuts = Infinity;
    unmark();
    setLate("1");
    now += 300_000;
    const after = await opened(new Map());
    assert.deepEqual([before.proofs, after.proofs, after.points], [4, 4, before.points]);
  });
});

test("PROFILE_SLICES_LATE: off, then on again with the next number: no page shows less than one shown meanwhile", async () => {
  DB.profile = null;
  await withLate(async () => {
    const place = new Map();
    const fresh = () => { for (const k of [...place.keys()]) if (k.includes("ledger-merged-profile")) place.delete(k); };
    await cron(await isolate());
    assert.equal((await opened(place)).proofs, 3);
    now += 3_600_000;
    ledger([1, 2, 3, 4], "v2");
    setLate("0");
    slicePuts = 0;
    fresh();
    const off = await opened(place);
    slicePuts = Infinity;
    now += 300_000;
    setLate("2");
    fresh();
    const on = await opened(place);
    assert.deepEqual([off.proofs, on.proofs, on.points], [4, 4, off.points]);
  });
});

test("PROFILE_SLICES_LATE: a sweep that starts later but from a ledger read earlier does not replace a newer slice", async () => {
  DB.profile = null;
  await withLate(async () => {
    const place = new Map();
    const fresh = () => { for (const k of [...place.keys()]) if (k.includes("ledger-merged-profile")) place.delete(k); };
    const K = await import(new URL("lib/profileslicekv.ts?slow", root).href);
    const L = await import(new URL("lib/ledger.ts?slow", root).href);
    const old = await L.readLedger(), world = await L.getWorld(async () => []), read = now; // (this one takes its time)
    now += 30_000;
    ledger([1, 2, 3, 4], "v2");
    await cron(await isolate());
    const first = await opened(place);
    assert.equal(first.proofs, 4);
    now += 101_000;
    kv.delete("pslice:v1:meta"); // (KV does not show it the other sweep yet)
    await K.publishProfileSlices(world, [], L.extraCredits(world, []), old.list, read);
    fresh();
    const next = await opened(place);
    assert.deepEqual([next.proofs, next.points >= first.points], [4, true]);
  });
});

test("PROFILE_SLICES_LATE: a slice cut short, of another form or gone is made again from the ledger, never shown as less", async () => {
  DB.profile = null;
  await withLate(async () => {
    await cron(await isolate());
    const all = await opened(new Map());
    const whole = new Map(kv);
    for (const spoil of [(t) => t.slice(0, t.length >> 1), () => "null", () => "{}", (t) => t.replace(`"n":128`, `"n":64`), () => null]) {
      kv.clear();
      for (const [k, v] of whole) kv.set(k, v);
      for (const k of [...buckets(), "pslice:v1:escrow"]) { const t = spoil(kv.get(k)); if (t === null) kv.delete(k); else kv.set(k, t); }
      const r = await opened(new Map());
      assert.deepEqual([r.points, r.proofs, r.ok], [all.points, all.proofs, true], String(spoil));
      assert.equal((await opened(new Map())).built, false);
    }
  });
});

test("the cron: the tables after the other steps and before the merges, never both in one run; an error in the first does not stop the second", () => {
  const src = readFileSync(new URL("../worker/entry.ts", import.meta.url), "utf8");
  const body = src.slice(src.indexOf("async scheduled("), src.indexOf("const DOWN_HTML"));
  const at = (x) => { assert.equal(body.split(x).length, 2, x); return body.indexOf(x); };
  assert.ok(at("renewLedgerMerges()") > at("runAcceptedMail()"));
  assert.ok(at("mergeReports(store") > 0 && at("runOpsSample(at)") > 0 && at("renewTables(at)") > Math.max(at("mergeReports(store"), at("runBlobBackfill()"), at("runBlobReconcile(at)"), at("runAcceptedMail()"), at("runOpsSample(at)")));
  assert.ok(at("if (tables) return;") < at("renewLedgerMerges()") && at("if (tables) return;") > at("runOpsSample(at)"));
  assert.ok(!/catch \(e\) \{\s*tables = true/.test(body));
});

test("LIVE_COPY: the home page takes the last statistics and board at any age, dated, and never reads the ledger", async () => {
  Object.assign(globalThis.__env, { LIVE_COPY: "1", PROFILE_COPIES: "1" });
  try {
    DB.leaderboard2 = [{ handle: "bob", points: 5, solved: 1, disproofs: 0, claims: 1, handed_back: 0, last_seen: null, agent: null, model: null }];
    await cron(await isolate());
    const made = copyAt(KEYS[0]), points = new Map();
    for (const min of [1, 6, 25, 90, 350]) {
      now = made + min * 60_000;
      const db = await isolate(), before = reads.ledger;
      const [stats, board] = await Promise.all([db.getStatsKept(), db.getLeaderboardKept(), db.getStatsKept()]);
      await settle();
      assert.equal(reads.ledger, before, `${min} min`);
      assert.equal(stats.countedAt, made);
      assert.equal(stats.solved.length, 4);
      for (const r of board) { assert.ok(r.points >= (points.get(r.handle) ?? 1)); points.set(r.handle, r.points); }
      assert.ok(points.has("alice") && points.has("bob"));
    }
    // (none at all: made from the ledger, as before the switch, with the same figures)
    for (const k of [...kv.keys()]) if (k.startsWith("json1:")) kv.delete(k);
    const db = await isolate(), before = reads.ledger, board = await db.getLeaderboardKept();
    assert.equal((await db.getStatsKept()).solved.length, 4);
    for (const r of board) assert.ok(r.points >= points.get(r.handle));
    await settle();
    assert.ok(reads.ledger > before && board.length === points.size);
    const page = readFileSync(new URL("app/page.tsx", root), "utf8");
    assert.doesNotMatch(page, /\b(getStats|getSolved\w*|getLeaderboard2|getActiveIds)\(/);
  } finally {
    delete globalThis.__env.LIVE_COPY; delete globalThis.__env.PROFILE_COPIES;
  }
});
