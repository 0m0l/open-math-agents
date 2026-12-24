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

const LABS = "json1:labs-report:v2";
test("the labs report: made from the whole merged list, at most every 10 minutes, with no more reads of the ledger", async () => {
  let db = await isolate();
  assert.equal(await db.getLabsCopy(), null); assert.equal(reads.ledger, 0); // (a page without a copy builds nothing)
  assert.equal((await cron(db)).length, 3);
  const once = reads.ledger, first = JSON.parse(kv.get(LABS));
  assert.equal(first.value.total.total, 4); assert.equal(first.value.unclear.total + first.value.none.total, 4);
  now += 300_000;
  await cron(await isolate());
  assert.equal(JSON.parse(kv.get(LABS)).at, first.at); assert.equal(reads.ledger, 2 * once);
  now += 300_000; ledger([1, 2, 3, 4], "v2");
  await cron(await isolate());
  assert.equal(JSON.parse(kv.get(LABS)).value.total.total, 5);
  now += 86_400_000 * 3; const before = reads.ledger;
  db = await isolate();
  assert.equal((await db.getLabsCopy()).total.total, 5); // whatever its age
  assert.equal(reads.ledger, before);
});
test("the labs report: when it fails or the ledger cannot be read, the last copy stays and the merges go on", async () => {
  await cron(await isolate());
  const last = kv.get(LABS);
  now += 700_000;
  globalThis.__labsFail = true;
  try { assert.equal((await cron(await isolate())).length, 3); } finally { globalThis.__labsFail = false; }
  assert.equal(kv.get(LABS), last);
  now += 700_000; reads.down = true;
  assert.equal((await cron(await isolate())).length, 0);
  assert.equal(kv.get(LABS), last);
});
test("the cron calls it, last", () => {
  const src = readFileSync(new URL("../worker/entry.ts", import.meta.url), "utf8");
  const body = src.slice(src.indexOf("async scheduled("), src.indexOf("const DOWN_HTML"));
  assert.ok(body.indexOf("renewLedgerMerges()") > body.indexOf("runAcceptedMail()"));
});
