// Profile slices (lib/profileslice.ts, lib/profileslicekv.ts; 11 Dec 2026): a profile page merges the database's
// profile with the person's slice of the ledger, written to KV by the Worker that built the ledger, instead of building
// the whole ledger (147k entries; crawled profiles exceeded the Worker's 128 MB, Error 1102). The slice path must give
// exactly the profile the whole ledger gave: checked here against a copy of mergeProfile as it was before the change,
// on a random ledger with reductions, closures, escrow, disproofs, statements, shorter proofs and handles in two cases,
// through the real KV writer and reader (KV is a Map).
// Run: node --experimental-strip-types --no-warnings --test tests/profile-slice.test.mjs
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

const KV = new Map();
globalThis.__sliceKV = KV;
const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": `export const env = { DESK_KV: {
    async get(k) { return globalThis.__sliceKV.has(k) ? globalThis.__sliceKV.get(k) : null; },
    async put(k, v) { globalThis.__sliceKV.set(k, v); },
  } };`,
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { source: STUBS[url.slice(5)], format: "module", shortCircuit: true };
    return next(url, context);
  },
});

const core = await import("../lib/ledgercore.ts");
const { computeWorld, normalizeEntry, escrowSolved, extraCredits, prKey, mergeProfile, applyProfileSlice, heldFromTable,
  sliceContext, closuresFor, closuresByContributor, profileSliceOf, ESCROW_FROM } = core;
const { BUCKETS, bucketOf, decodeSlice, encodeSlice, mergedOrder, needsEscrow } = await import("../lib/profileslice.ts");
const K = await import("../lib/profileslicekv.ts");

// mergeProfile as it was before profile slices (lib/ledgercore.ts at commit cff66fe), the reference.
// The shorter-window rule is part of that reference: a ledger "shorter" event is kept when it is not older than
// the oldest event the database already shows, and a trailing "#<path>" on a pull request link is not a new event.
const asEvent = (e) => ({ id: e.id, kind: e.kind, problem_id: e.problem_id, detail: e.detail, created_at: e.created_at });
function mergeProfileBefore(p0, handle, world, dbSolved0, extra) {
  const k = handle.toLowerCase();
  const dbSolved = escrowSolved(world, dbSolved0);
  let p = p0;
  if (p) {
    const original = p.solutions;
    const solutions = escrowSolved(world, original, p.handle);
    const heldPts = p.solutions.reduce((a, s, i) => a + s.points - solutions[i].points, 0);
    if (heldPts) p = { ...p, solutions: solutions.map((row, i) =>
      row.points < original[i].points ? { ...row, held: original[i].points - row.points } : row),
      points: Math.max(0, (p.points ?? p.solutions.reduce((a, s) => a + s.points, 0)) - heldPts) };
  }
  const dbRow = new Map(dbSolved.map((s, i) => [prKey(s.pr_url), i]));
  const extraPr = new Set(extra.map((c) => prKey(c.pr_url)));
  const isRecord = (c) => dbRow.has(prKey(c.pr_url)) || extraPr.has(prKey(c.pr_url));
  const mine = (world.byHandle.get(k) ?? []).filter((c) => c.agent !== "reduction" || isRecord(c));
  const minePr = new Set(mine.map((c) => c.pr_url));
  const evs = (world.events.get(k) ?? []).filter((e) => e.kind !== "accepted" || minePr.has(e.pr));
  const known = new Set((p?.solutions ?? []).map((s) => prKey(s.pr_url)));
  const added = mine.filter((c) => !known.has(prKey(c.pr_url))).map((c) => {
    const index = dbRow.get(prKey(c.pr_url));
    const d = index === undefined ? undefined : dbSolved[index];
    const held = index !== undefined ? dbSolved0[index].points - dbSolved[index].points
      : extraPr.has(prKey(c.pr_url)) ? c.held : undefined;
    return {
      ...(held ? { held } : {}),
      problem_id: d?.problem_id ?? c.problem_id, polarity: d?.polarity ?? c.polarity, pr_url: c.pr_url, agent: d?.agent ?? c.agent,
      model: d?.model ?? c.model, points: d ? d.points : extraPr.has(prKey(c.pr_url)) ? c.points : 0, created_at: d?.created_at ?? c.created_at,
    };
  });
  const gained = added.reduce((a, s) => a + s.points, 0);
  const closures = [...world.firsts.values()].filter((c) =>
    c.agent === "reduction" && isRecord(c) && c.handle.toLowerCase() !== k && !!c.contributors?.some((h) => h.toLowerCase() === k));
  const byDate = (a, b) => (a.created_at < b.created_at ? 1 : a.created_at > b.created_at ? -1 : 0);
  if (!p) {
    if (!mine.length && !evs.length && !closures.length) return null;
    const events = [...evs].sort(byDate).map(asEvent);
    return {
      handle: mine[0]?.handle ?? evs[0]?.handle ?? handle,
      solutions: added.sort(byDate),
      contributed: closures.map((c) => ({ problem_id: c.problem_id, lead: c.handle, created_at: c.created_at })),
      points: gained, live: [], events, claims: 0,
      firstSeen: events.length ? events[events.length - 1].created_at : null,
    };
  }
  const newest = p.events.reduce((a, e) => (e.created_at > a ? e.created_at : a), "");
  const oldest = p.events.reduce((a, e) => (a === "" || e.created_at < a ? e.created_at : a), "");
  const stem = (d) => (d ?? "").replace(/#.*$/, "");
  const key = (e) => `${e.kind} ${e.problem_id} ${stem(e.detail)}`;
  const details = new Set(p.events.map(key));
  const addedPr = new Set(added.map((s) => s.pr_url));
  const extraEvents = evs
    .filter((e) => (e.kind === "accepted" ? addedPr.has(e.pr) : (e.created_at > newest || (e.kind === "shorter" && e.created_at >= oldest)) && !details.has(key(e))))
    .map(asEvent);
  const contributed = [...(p.contributed ?? [])];
  const haveContrib = new Set(contributed.map((c) => c.problem_id));
  for (const c of closures) if (!haveContrib.has(c.problem_id)) contributed.push({ problem_id: c.problem_id, lead: c.handle, created_at: c.created_at });
  if (!added.length && !extraEvents.length && contributed.length === (p.contributed?.length ?? 0)) return p;
  return {
    ...p,
    solutions: [...p.solutions, ...added].sort(byDate),
    contributed: contributed.sort(byDate),
    points: (p.points ?? p.solutions.reduce((a, s) => a + s.points, 0)) + gained,
    events: [...p.events, ...extraEvents].sort(byDate),
  };
}

// A random ledger (seeded), around the start of the escrow.
function rng(seed) {
  let s = seed >>> 0;
  return () => ((s = (Math.imul(s ^ (s >>> 15), 0x2c1b3c6d) + 0x9e3779b9) >>> 0) / 2 ** 32);
}
const REPO = "lefttosolve2/open-math-agents";
const HANDLES = ["Alice", "alice", "Bob", "carol", "Dave-1", "eve", "Mallory", "trent", "peggy", "victor", "w4lter", "Xen"];
const CATALOGUE = Object.fromEntries([
  ...Array.from({ length: 30 }, (_, i) => [`P${i}.thm`, { kind: i % 3 ? "open" : "known", difficulty: 10 + i * 2 }]),
  ...Array.from({ length: 6 }, (_, i) => [`U${i}.thm`, { kind: "unformalized", difficulty: 50 }]),
]);
const lookup = (id) => CATALOGUE[id];

function makeLedger(seed, n) {
  const r = rng(seed);
  const pick = (a) => a[Math.floor(r() * a.length)];
  const t0 = ESCROW_FROM - 36 * 3600_000;
  const targets = Object.keys(CATALOGUE);
  const steps = [];
  const entries = [];
  for (let i = 0; i < n; i++) {
    const pr = 1000 + i;
    const merged_at = new Date(t0 + i * 290_000 + Math.floor(r() * 1000) * 1000).toISOString();
    const handle = pick(HANDLES);
    const x = r();
    let raw;
    if (x < 0.12) raw = { path: `statements/${pick(targets)}.lean` };
    else if (x < 0.3) {
      const target = r() < 0.5 && steps.length ? pick(steps) : pick(targets);
      const rid = `${target}.R${1 + Math.floor(r() * 3)}`;
      const hyps = r() < 0.9 ? 2 + Math.floor(r() * 3) : 5;
      for (let k = 1; k <= hyps; k++) steps.push(`${rid}.H${k}`);
      raw = { path: `reductions/${rid}.lean`, hyps };
    } else if (x < 0.4) raw = { path: `proofs/${pick(targets)}.lean`, kind: "shorter" };
    else {
      const id = r() < 0.6 && steps.length ? pick(steps) : pick(targets);
      raw = { path: `proofs/${id}.lean`, polarity: r() < 0.1 ? "disproof" : "proof" };
    }
    const e = normalizeEntry({ pr, handle, agent: pick(["codex", "claude-code", null]), model: pick(["gpt-6", "opus", null]), merged_at, ...raw });
    if (e) entries.push(e);
  }
  return { entries, r, pick, steps };
}

// The database's view: most first solves (some under the other repository's links, some with other points), rows the
// ledger lacks, and per-person profiles with events and step proofs the ledger never saw.
function makeDb(world, r, pick, steps) {
  const strip = (c) => ({ problem_id: c.problem_id, handle: c.handle, agent: c.agent, model: c.model, polarity: c.polarity,
    pr_url: c.pr_url, points: c.points + (c.held ?? 0), contributors: c.contributors, created_at: c.created_at });
  const dbSolved = [];
  for (const c of world.firsts.values()) {
    if (r() < 0.25) continue;
    const s = strip(c);
    if (r() < 0.2) s.pr_url = s.pr_url.replace(REPO, "GuillaumeBAUD-coder/open-math-agents");
    if (r() < 0.1) s.points += 3;
    dbSolved.push(s);
  }
  for (let i = 0; i < 20; i++) {
    dbSolved.push({ problem_id: r() < 0.5 ? pick(steps) : `Db${i}.only`, handle: pick(HANDLES), agent: "codex", model: null, polarity: r() < 0.2 ? "disproof" : "proof",
      pr_url: `https://github.com/${REPO}/pull/${90000 + i}`, points: 1 + Math.floor(r() * 9), contributors: null,
      created_at: new Date(ESCROW_FROM + (r() - 0.3) * 86400_000).toISOString() });
  }
  const profile = (h) => {
    const k = h.toLowerCase();
    const solutions = dbSolved.filter((s) => s.handle.toLowerCase() === k && r() < 0.8)
      .map(({ handle, contributors, ...s }) => s);
    if (r() < 0.5) solutions.push({ problem_id: pick(steps), polarity: r() < 0.3 ? "disproof" : "proof", pr_url: `https://github.com/${REPO}/pull/${80000 + Math.floor(r() * 999)}`,
      agent: null, model: null, points: 7, created_at: new Date(ESCROW_FROM + r() * 86400_000).toISOString() });
    const events = Array.from({ length: Math.floor(r() * 4) }, (_, i) => ({ id: 500 + i, kind: pick(["claim", "accepted", "reduced"]), problem_id: pick(steps),
      detail: null, created_at: new Date(ESCROW_FROM + (r() - 0.5) * 86400_000).toISOString() }));
    return { handle: h, solutions, contributed: r() < 0.3 ? [{ problem_id: "P1.thm", lead: "trent", created_at: "2026-11-30T00:00:00.000Z" }] : undefined,
      points: r() < 0.5 ? undefined : 100, live: [], events, claims: 3, firstSeen: null };
  };
  return { dbSolved, profile };
}

const scenarios = [1, 7, 42, 2026].map((seed) => {
  const { entries, r, pick, steps } = makeLedger(seed, 900);
  const world = computeWorld(entries, lookup, new Map(), REPO);
  const { dbSolved, profile } = makeDb(world, r, pick, steps);
  return { seed, entries, world, dbSolved, extra: extraCredits(world, dbSolved), profile, steps, r, pick };
});
const people = [...HANDLES, "ALICE", "BOB", "nobody"];

test("the random ledgers exercise every case", () => {
  const all = scenarios.flatMap((s) => s.world.credits);
  assert.ok(all.some((c) => c.held > 0), "escrow");
  assert.ok(all.some((c) => c.agent === "reduction"), "closures");
  assert.ok(all.some((c) => c.polarity === "disproof"), "disproofs");
  assert.ok(scenarios.some((s) => [...s.world.events.values()].flat().some((e) => e.kind === "formalized")), "statements");
  assert.ok(scenarios.some((s) => s.world.escrowTable().some((row) => row[2] === 1)) && scenarios.some((s) => s.world.escrowTable().some((row) => row[2] === 0)));
});

test("mergeProfile, now made of a slice, gives what it gave before", () => {
  for (const s of scenarios) for (const h of people) for (const p of [null, s.profile(h)]) {
    assert.equal(JSON.stringify(mergeProfile(p, h, s.world, s.dbSolved, s.extra)), JSON.stringify(mergeProfileBefore(p, h, s.world, s.dbSolved, s.extra)), `${s.seed} ${h}`);
  }
});

// A replacement merged earlier than a later desk event, but still inside the events the database shows, is one
// history row. Anything else in that span stays out, and a link that only adds "#<path>" is the same row.
test("a shorter event inside the database window is shown once", () => {
  const url = (n) => `https://github.com/lefttosolve2/open-math-agents/pull/${n}`;
  const row = (id, kind, problem_id, detail, created_at) => ({ id, kind, problem_id, detail, created_at, handle: "woud420", pr: url(id) });
  const profile = {
    handle: "woud420", solutions: [], points: 0, live: [], claims: 0, firstSeen: null,
    events: [
      { id: 1, kind: "accepted", problem_id: "later", detail: null, created_at: "2026-12-11T12:26:00.000Z" },
      { id: 2, kind: "shorter", problem_id: "A248183", detail: `${url(250680)}#proofs/A248183.lean`, created_at: "2026-12-11T06:32:06.000Z" },
      { id: 4, kind: "reduced", problem_id: "T", detail: "R1 into 2 steps", created_at: "2026-12-11T07:00:00.000Z" },
      { id: 3, kind: "claim", problem_id: "early", detail: null, created_at: "2026-12-11T06:00:00.000Z" },
    ],
  };
  const slice = {
    name: "woud420", rows: [], closures: [],
    events: [
      row(10, "shorter", "A248183", url(250680), "2026-12-11T06:32:06.000Z"),
      row(11, "shorter", "A248183.R1.H2", url(250612), "2026-12-11T06:10:26.000Z"),
      row(13, "shorter", "old", url(1), "2026-12-10T00:00:00.000Z"),
      row(14, "reduced", "inside", "R1 into 2 steps", "2026-12-11T08:00:00.000Z"),
      row(17, "reduced", "T", "R1 into 2 steps#batch", "2026-12-11T13:30:00.000Z"),
      row(15, "formalized", "after", url(3), "2026-12-11T13:00:00.000Z"),
      row(16, "shorter", "edge", url(4), "2026-12-11T06:00:00.000Z"),
    ],
  };
  const out = applyProfileSlice(profile, "woud420", slice, () => false);
  assert.deepEqual(out.events.map((e) => [e.kind, e.problem_id, e.created_at]), [
    ["formalized", "after", "2026-12-11T13:00:00.000Z"],
    ["accepted", "later", "2026-12-11T12:26:00.000Z"],
    ["reduced", "T", "2026-12-11T07:00:00.000Z"],
    ["shorter", "A248183", "2026-12-11T06:32:06.000Z"],
    ["shorter", "A248183.R1.H2", "2026-12-11T06:10:26.000Z"],
    ["claim", "early", "2026-12-11T06:00:00.000Z"],
    ["shorter", "edge", "2026-12-11T06:00:00.000Z"],
  ]);
  assert.equal(out.solutions.length, 0);
  assert.equal(out.points, 0);
});

test("held from the escrow table is the world's held, for any solution", () => {
  for (const s of scenarios) {
    const held = heldFromTable(JSON.parse(JSON.stringify(s.world.escrowTable())));
    const rows = [...s.world.credits, ...s.dbSolved];
    for (const id of s.steps.slice(0, 200)) for (const polarity of ["proof", "disproof"]) for (const handle of HANDLES)
      rows.push({ problem_id: id, polarity, handle, created_at: new Date(ESCROW_FROM + 1000).toISOString() });
    rows.push({ problem_id: "P1.thm.R1.H01", polarity: "proof", handle: "x", created_at: new Date(ESCROW_FROM + 1).toISOString() });
    for (const row of rows) assert.equal(held(row), s.world.held(row), `${s.seed} ${row.problem_id} ${row.polarity} ${row.handle}`);
  }
});

test("closures by contributor are closuresFor of each person, in order", () => {
  for (const s of scenarios) {
    const ctx = sliceContext(s.world, s.dbSolved, s.extra);
    const by = closuresByContributor(ctx);
    for (const h of people) assert.deepEqual(by.get(h.toLowerCase()) ?? [], closuresFor(ctx, h.toLowerCase()));
  }
});

test("a slice survives JSON: encode, stringify, parse, decode", () => {
  for (const s of scenarios) {
    const ctx = sliceContext(s.world, s.dbSolved, s.extra);
    const table = heldFromTable(s.world.escrowTable());
    for (const h of people) {
      const k = h.toLowerCase();
      const slice = profileSliceOf(ctx, k, closuresFor(ctx, k));
      const merged = mergedOrder(s.entries.filter((e) => e.handle.toLowerCase() === k)).map(({ pr, id, merged_at }) => ({ pr, id, merged_at }));
      const back = decodeSlice(JSON.parse(JSON.stringify(encodeSlice(slice, merged))));
      assert.deepEqual(back.merged, merged);
      assert.deepEqual(back.slice.rows, slice.rows);
      assert.deepEqual(back.slice.closures, slice.closures);
      assert.deepEqual(back.slice.events.map(asEvent), slice.events.map(asEvent));
      assert.deepEqual(back.slice.events.map((e) => e.pr), slice.events.map((e) => e.pr));
      for (const p of [null, s.profile(h)]) {
        assert.equal(JSON.stringify(applyProfileSlice(p, h, back.slice, table)), JSON.stringify(mergeProfileBefore(p, h, s.world, s.dbSolved, s.extra)), `${s.seed} ${h}`);
      }
    }
  }
  assert.equal(decodeSlice(null), null);
  assert.equal(decodeSlice([null, [], []]), null);
});

// A clock of our own from here on: the writer's guard (4 minutes) and the reader's caches (a minute) are module state.
let clock = Date.now();
Date.now = () => clock;

test("written to KV and read back per person: the profile and the merged pull requests are the same", async () => {
  for (const s of scenarios) {
    KV.clear();
    clock += K.PUBLISH_MS + 61_000;
    const n = await K.publishProfileSlices(s.world, s.dbSolved, s.extra, s.entries);
    assert.ok(n > 0);
    assert.ok(KV.has("pslice:v1:meta") && KV.has("pslice:v1:escrow"));
    assert.equal([...KV.keys()].filter((k) => k.startsWith("pslice:v1:b")).length, BUCKETS);
    for (const h of people) {
      const got = await K.readProfileSlice(h);
      assert.ok(got);
      const p = s.profile(h);
      const held = needsEscrow(p.solutions) ? await K.readEscrowHeld() : () => false;
      assert.ok(held);
      for (const q of [null, p]) {
        assert.equal(JSON.stringify(applyProfileSlice(q, h, got.slice, held)), JSON.stringify(mergeProfileBefore(q, h, s.world, s.dbSolved, s.extra)), `${s.seed} ${h}`);
      }
      // lib/submissions.ts before: the whole ledger filtered and sorted
      const k = h.toLowerCase();
      const before = s.entries.filter((e) => e.handle.toLowerCase() === k).sort((a, b) => b.merged_at.localeCompare(a.merged_at));
      assert.deepEqual(got.merged, before.map(({ pr, id, merged_at }) => ({ pr, id, merged_at })));
    }
    // within 4 minutes: no second publish, from this isolate (its guard) or another one (the meta in KV)
    clock += 1000;
    assert.equal(await K.publishProfileSlices(s.world, s.dbSolved, s.extra, s.entries), 0);
  }
  const meta = KV.get("pslice:v1:meta");
  KV.clear();
  KV.set("pslice:v1:meta", meta);
  clock += K.PUBLISH_MS - 30_000;
  const s = scenarios[0];
  assert.equal(await K.publishProfileSlices(s.world, s.dbSolved, s.extra, s.entries), 0, "another Worker published less than 4 minutes ago");
  assert.equal(KV.size, 1);
});

test("slices too old, a different bucket count, or no KV copy: none (the caller builds the ledger)", async () => {
  const s = scenarios[0];
  KV.clear();
  clock += 10 * K.PUBLISH_MS;
  const t = clock;
  assert.ok(await K.publishProfileSlices(s.world, s.dbSolved, s.extra, s.entries));
  const key = `pslice:v1:b${bucketOf("eve")}`;
  const b = JSON.parse(KV.get(key));
  clock = t + K.MAX_AGE_MS + 120_000;
  assert.equal(await K.readProfileSlice("eve"), null);
  assert.equal(await K.readEscrowHeld(), null);
  clock = t + 120_000;
  KV.set(key, JSON.stringify({ ...b, n: BUCKETS + 1 }));
  assert.equal(await K.readProfileSlice("eve"), null);
  KV.delete(key);
  assert.equal(await K.readProfileSlice("eve"), null);
  KV.set(key, JSON.stringify(b));
  assert.ok(await K.readProfileSlice("eve"));
});

test("buckets: every handle in range, case does not matter to the caller", () => {
  for (const h of [...people, "a", "x".repeat(39), "dzako", "xav999"]) {
    const b = bucketOf(h.toLowerCase());
    assert.ok(Number.isInteger(b) && b >= 0 && b < BUCKETS);
  }
  assert.ok(needsEscrow([{ problem_id: "P1.thm.R1.H2", points: 3 }]));
  assert.ok(!needsEscrow([{ problem_id: "P1.thm.R1.H2", points: 0 }, { problem_id: "P1.thm", points: 9 }]));
  assert.ok(!needsEscrow(undefined));
});

test("an interrupted sweep cannot permanently starve later buckets", async () => {
  const s = scenarios[0];
  KV.clear();
  const starts = new Set();
  for (let run = 0; run < 5; run++) {
    clock += K.PUBLISH_MS + 1;
    const meta = KV.get("pslice:v1:meta");
    KV.clear();
    if (meta) KV.set("pslice:v1:meta", meta);
    assert.ok(await K.publishProfileSlices(s.world, s.dbSolved, s.extra, s.entries));
    const written = [...KV.keys()].filter((k) => k.startsWith("pslice:v1:b"));
    assert.equal(written.length, BUCKETS);
    starts.add(written[0]);
  }
  assert.equal(starts.size, 5);
});
