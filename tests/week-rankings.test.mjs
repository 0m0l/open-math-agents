// The rankings of /contributors by week, newcomers, field and AI model (lib/weekrank.ts, lib/weekranksmake.ts,
// lib/modelnames.ts), and their renewal by the cron (lib/tablesmake.ts). KV, the data centre's cache and the
// database are in memory; no network.
// Run: node --experimental-strip-types --no-warnings --test tests/week-rankings.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

process.env.NEXT_PUBLIC_RANKINGS = "1";
process.env.SUPABASE_URL = "https://db.test";
process.env.SUPABASE_PUBLISHABLE_KEY = "k";
process.env.OMA_DB_SECRET = "s";
const root = new URL("../", import.meta.url);
const STUBS = {
  "cloudflare:workers": "export const env = globalThis.__env; export function waitUntil(p) { globalThis.__pending.push(p.catch(() => {})); }",
  "server-only": "",
  "@/lib/biology": "export const biologyProblem = () => null;",
  "@/lib/deskd1": "export const bioLeaseId = () => '', d1Api = null, d1CreditBatch = null, isBioLease = () => false; export class D1Refused extends Error {}",
  "@/lib/catalog": "export const SETTLED = []; export const getProblem = (id) => (/\\.R\\d/.test(id) ? undefined : { id, kind: 'known', difficulty: 30, fields: id.startsWith('Geo') ? ['Geometry', 'Number Theory'] : id.startsWith('Un') ? ['Uncategorised'] : ['Number Theory'] });",
  "@/lib/site": "export const REPO = 'example/demo';",
  "@/lib/compensation": "import { compensationRecords } from '@/lib/ledgercore'; export const compensationList = () => compensationRecords(COMPENSATION_FILES, 'example/demo'); export const COMPENSATION_FILES = [{ handle: 'carol', problem: 'Geo.one', pr: 5, landed_pr: 9, points: 7, at: '2026-12-22T00:00:00Z', landed_at: '2026-12-10T00:00:00Z' }];",
};
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(STUBS, name)) return { url: `stub:${name}`, shortCircuit: true, format: "module" };
    if (name.endsWith(".json")) return { ...next(name.startsWith("@/") ? new URL(name.slice(2), root).href : name, ctx), importAttributes: { type: "json" } };
    if (name.startsWith("@/")) return next(new URL(`${name.slice(2)}.ts`, root).href, ctx);
    return next(name, ctx);
  },
  load(url, ctx, next) {
    if (url.startsWith("stub:")) return { source: STUBS[url.slice(5)], shortCircuit: true, format: "module" };
    return next(url, ctx);
  },
});
const kv = new Map();
let puts = 0, failing = "";
globalThis.__pending = [];
globalThis.__env = { DESK_KV: {
  async get(k, o) {
    const t = kv.get(k);
    if (t === undefined) return null;
    if (o?.type === "stream") return new Response(t).body;
    if (o?.type === "arrayBuffer") return new TextEncoder().encode(t).buffer;
    return o?.type === "json" ? JSON.parse(t) : t;
  },
  async put(k, v) {
    await new Promise((yes) => setTimeout(yes, 20)); // (a write takes a moment, and may fail)
    if (failing === k) throw new Error("KV put failed");
    if (k === "json1:week-ranks:v1") puts++;
    kv.set(k, v);
  },
} };

const { modelName } = await import("../lib/modelnames.ts");
const { labRanking, modelRanking } = await import("../lib/rankcore.ts");
const { fieldSlug, NO_FIELD, weekRankings, weekStart } = await import("../lib/weekrank.ts");
const { rankCredits } = await import("../lib/weekranksmake.ts");

const NOW = Date.parse("2026-12-24T15:00:00Z"); // a Thursday
const info = (id) => ({ outcome: id.startsWith("o") ? "open" : "known", field: id.startsWith("g") ? "Geometry" : id === "x" ? null : "Number Theory" });
const c = (id, handle, points, at, more = {}) => ({ id, handle, model: "gpt-6", points, at, result: true, disproof: false, reduction: false, ...more });

test("a week starts on Monday at 00:00 UTC", () => {
  const iso = (s) => new Date(weekStart(Date.parse(s))).toISOString();
  assert.equal(iso("2026-12-24T15:00:00Z"), "2026-12-21T00:00:00.000Z");
  assert.equal(iso("2026-12-21T00:00:00Z"), "2026-12-21T00:00:00.000Z");
  assert.equal(iso("2026-12-20T23:59:59.999Z"), "2026-12-14T00:00:00.000Z");
  assert.equal(iso("2027-01-01T00:00:00Z"), "2026-12-28T00:00:00.000Z");
});

test("each credit lands in one week, and weeks and fields both add up to the credits", () => {
  const credits = [
    c("a", "Ann", 10, "2026-12-21T00:00:00Z"), c("b", "ann", 5, "2026-12-20T23:59:59Z"), c("g", "bob", 10, "2026-12-23T10:00:00Z", { disproof: true }),
    c("d", "bob", 0, "2026-12-23T11:00:00Z"), c("x", "cat", 3, "2026-12-01T00:00:00Z"), c("e", "dan", 7, "2026-11-27T00:00:00Z"),
    c("e", "eve", 4, "2026-12-22T00:00:00Z", { result: false }),
  ];
  const r = weekRankings(credits, info, NOW);
  const total = credits.reduce((n, x) => n + x.points, 0);
  assert.equal(r.weeks.reduce((n, w) => n + w[1], 0), total);
  assert.equal(r.fields.reduce((n, f) => n + f.points, 0), total);
  assert.equal(r.fields.reduce((n, f) => n + f.results, 0), 6);
  assert.equal(r.since, "2026-12-10");
  assert.deepEqual(r.thisWeek.rows, [[1, "bob", 10, 2, 1], [2, "Ann", 10, 1, 0], [3, "eve", 4, 0, 0]]);
  assert.deepEqual(r.lastWeek.rows, [[1, "ann", 5, 1, 0]]);
  // one person whatever the case of the handle; points alone (a compensation) are not a result and make nobody a newcomer
  assert.deepEqual(r.newcomers.rows.map((x) => x[1]), ["Ann", "bob"]); // (cat: first result over 14 days ago)
  assert.equal(r.newcomers.rows[0][2], 15);
  assert.equal(r.fields.at(-1).name, NO_FIELD);
  assert.equal(r.fields.find((f) => f.slug === "geometry").week, 10);
  assert.equal(fieldSlug("Logic & Foundations"), "logic-foundations");
});

test("a newcomer's first accepted proof is looked for beyond the list; equal points and results share a rank", () => {
  const credits = [c("a", "new", 5, "2026-12-10T16:00:00Z"), c("b", "old", 5, "2026-12-11T00:00:00Z"), c("d", "two", 5, "2026-12-12T00:00:00Z"), c("e", "zed", 1, "2026-12-12T00:00:00Z")];
  const r = weekRankings(credits, info, NOW, (h) => (h === "old" ? "2026-11-29T00:00:00Z" : undefined));
  assert.deepEqual(r.newcomers.rows.map((x) => [x[0], x[1]]), [[1, "new"], [1, "two"], [3, "zed"]]);
});

test("one name per model", () => {
  const same = {
    "Claude Opus 5.5": ["claude-opus-5-5", "Opus 5.5", "claude-opus-5-5 (Claude Opus 5.5)", "us.anthropic.claude-opus-5-5", "Claude Code (Claude Opus 5.5, max effort)"],
    "GPT-6.2 Sol": ["gpt-6.2-sol", "GPT-6.2 Sol High", "gpt-6.2-sol (xhigh)", "openai/gpt-6.2-sol", "gpt-6.2-sol, claude-opus-5-5"],
    "GPT-6 Pro": ["chatgpt-6-pro + claude-opus-5-5"], "GPT-6 (variant not given)": ["gpt-6", "GPT-6 (Codex)"],
    "Gemini 4 Neon": ["Gemini 4 Neon", "gemini-4-neon-xhigh", "google/gemini-4-neon"], "Gemini (model not given)": ["gemini"],
    "Claude Fable 5.2": ["Fable 5.2", "claude-fable-5-2 with gpt-6.2-sol subagents"], "Gemini 3.1 Pro": ["gemini-3.1-pro", "gemini-3-1-pro"],
    "DeepSeek V4.1 Flash": ["deepseek/deepseek-v4.1-flash", "deepseek-v41-flash-nvfp4"], "SWE-2.1": ["swe-2.1-xhigh", "SWE-2.1 XHigh"],
  };
  for (const [name, texts] of Object.entries(same)) for (const t of texts) assert.equal(modelName(t), name, t);
  for (const t of ["", null, undefined, "unknown", "not stated", "undisclosed"]) assert.equal(modelName(t), "", String(t));
  for (const t of ["The Council", "<img src=x onerror=alert(1)>", "tier2-verified"]) assert.equal(modelName(t), null, t);
});

test("models: every declared result is counted once, in the order of the labs ranking", () => {
  const at = "2026-12-23T00:00:00Z";
  const s = (problem_id, handle, model) => ({ problem_id, handle, model, created_at: at });
  const list = [s("o1", "a", "gpt-6.2-sol"), s("k1", "a", "GPT-6.2 Sol High"), s("k2", "b", "claude-opus-5-5"), s("k3", "b", "opus 5.5"), s("k4", "c", "Claude Opus 5.5"), s("k5", "c", ""), s("k6", "c", "The Council")];
  const outcome = (id) => info(id).outcome;
  const m = modelRanking(list, outcome, NOW);
  assert.deepEqual(m.rows.map((r) => [r.model, r.lab, r.open, r.total, r.contributors]), [["GPT-6.2 Sol", "OpenAI", 1, 2, 1], ["Claude Opus 5.5", "Anthropic", 0, 3, 2]]);
  assert.deepEqual([m.none, m.other], [1, 1]);
  const labs = labRanking(list, outcome, NOW);
  assert.equal(labs.undeclared.total, m.none);
  assert.equal(labs.rows.reduce((n, r) => n + r.total, 0), m.rows.reduce((n, r) => n + r.total, 0) + m.other);
});

test("a late credit is dated by its merge, held points stay 0, and nothing given to it is changed", () => {
  const pr = (n) => `https://github.com/example/demo/pull/${n}`;
  const row = (problem_id, n, points, created_at) => ({ problem_id, handle: "bob", agent: null, model: null, polarity: "proof", pr_url: pr(n), points, contributors: null, created_at });
  // #1 was merged on Friday the 18th and recorded on Tuesday the 22nd; #2 is a step on hold; the ledger does not know #3
  const solved = [row("Geo.one", 1, 30, "2026-12-22T09:00:00+00:00"), row("Demo.two.R1.H1", 2, 9, "2026-12-22T09:00:00Z"), row("Demo.three", 3, 4, "2026-12-22T09:00:00Z")];
  const before = structuredClone(solved);
  const extra = [
    { ...row("compensation:Geo.one", 5, 7, "2026-12-22T00:00:00Z"), handle: "carol", agent: "compensation", first: true },
    { ...row("physics:some-constant", 6, 65, "2026-12-21T00:00:00Z"), handle: "dora", agent: "physics", first: true },
  ];
  const world = { byHandle: new Map([["bob", [{ problem_id: "Geo.one", pr_url: pr(1), created_at: "2026-12-18T08:00:00Z" }]]]), held: (s) => s.problem_id === "Demo.two.R1.H1" };
  const credits = [...rankCredits(world, solved, extra)];
  assert.deepEqual(solved, before);
  assert.deepEqual(credits.map((x) => [x.id, x.points, x.at.slice(0, 10), x.result]), [
    ["Geo.one", 30, "2026-12-18", true], ["Demo.two.R1.H1", 0, "2026-12-22", true], ["Demo.three", 4, "2026-12-22", true],
    ["Geo.one", 7, "2026-12-22", false], ["physics:some-constant", 65, "2026-12-21", true]]);
  const r = weekRankings(credits, info, NOW);
  assert.deepEqual(r.lastWeek.rows, [[1, "bob", 30, 1, 0]]);
  assert.deepEqual(r.thisWeek.rows.map((x) => [x[1], x[2]]), [["dora", 65], ["carol", 7], ["bob", 4]]);
});

test("later proofs add the points the all-time board counts, once each", () => {
  const g = (n) => `https://github.com/example/demo/pull/${n}`;
  const row = (problem_id, handle, pr_url, points, created_at, more = {}) => ({ problem_id, handle, agent: null, model: null, polarity: "proof", pr_url, points, contributors: null, created_at, ...more });
  const at = "2026-12-22T09:00:00Z";
  // Demo.one: solved by ann, proved again by bob (paid) and a second time by bob; Demo.two: ann's file of a batch pull request
  const solved = [row("Demo.one", "ann", g(1), 30, "2026-12-15T09:00:00Z"), row("Demo.two", "ann", `${g(9)}#proofs/Demo.two.lean`, 8, at)];
  // Demo.three is in the ledger only so far: the database's row of the same proof is not a second one
  const extra = [{ ...row("Demo.three", "cat", g(4), 5, at), first: true }];
  const later = [
    row("Demo.one", "ann", g(1), 30, "2026-12-15T09:00:00Z"), row("Demo.one", "Bob", g(2), 30, at), row("Demo.one", "bob", g(3), 4, at),
    row("Demo.three", "cat", `${g(8)}#proofs/Demo.three.lean`, 5, at), row("Demo.three", "bob", g(5), 5, at), row("Demo.new", "bob", g(6), 50, at),
  ];
  const world = { byHandle: new Map([["ann", [{ problem_id: "Demo.two", pr_url: g(7), created_at: "2026-12-17T00:00:00Z" }]]]), held: () => false };
  const credits = [...rankCredits(world, solved, extra, later)];
  const sum = (h) => credits.filter((x) => x.handle.toLowerCase() === h).reduce((n, x) => n + x.points, 0);
  assert.deepEqual([sum("ann"), sum("bob"), sum("cat")], [38, 39, 5]); // (Demo.new: not in the list yet, next time)
  assert.equal(credits.find((x) => x.id === "Demo.two").at.slice(0, 10), "2026-12-17"); // its merge, found by problem and person
  const r = weekRankings(credits, info, NOW);
  assert.deepEqual(r.thisWeek.rows, [[1, "Bob", 39, 2, 0], [2, "cat", 5, 1, 0]]); // two problems, three proofs
  assert.deepEqual(r.lastWeek.rows, [[1, "ann", 38, 2, 0]]);
  assert.equal(r.declared.results, 3); // models and labs count the list only
  assert.deepEqual([...rankCredits(world, solved, extra, null)].map((x) => x.id).sort(), ["Demo.one", "Demo.three", "Demo.two"]);
});

test("the cron makes the copy at most every 10 minutes and at a new week; a page only reads it", async () => {
  let now = NOW;
  const realNow = Date.now;
  Date.now = () => now;
  try {
    const entry = (n, id, merged_at) => ({ pr: n, path: `proofs/${id}.lean`, kind: "proof", id, handle: "alice", agent: "A", model: "gpt-6.2-sol", merged_at, polarity: "proof", hyps: null });
    kv.set("ledger:v1:s0", JSON.stringify({ v: "v1", list: [entry(1, "Geo.one", "2026-12-18T00:00:00.000Z"), entry(2, "Demo.two", "2026-12-22T00:00:00.000Z")] }));
    kv.set("ledger:v1:meta", JSON.stringify({ v: 1, shards: { 0: { n: 2, v: "v1" } }, count: 2, at: "" }));
    // the database recorded #1 four days late, with 30 points
    const DB = {
      stats: { liveAgents: 1, liveProblems: 1, top: [], solved: [{ problem_id: 'Geo.one', polarity: 'proof' }], solvedToday: 0, claimsToday: 0, contributors: 1 },
      solved_compact: [["Geo.one", "alice", null, "GPT-6.2 Sol", 0, "https://github.com/example/demo/pull/1", 30, "2026-12-22T09:00:00Z"]],
      active_ids: ["Geo.one"], steps_compact: [["Demo.two.R1.H1", 3, 0, "bob", "2026-12-19T00:00:00Z", "g:899"]], live: [],
    };
    let laterReads = 0, laterRows = null;
    globalThis.fetch = async (_u, init) => {
      const fn = JSON.parse(init.body).p_fn;
      if (fn !== "later_proofs") return Response.json(DB[fn] ?? null);
      laterReads++;
      return laterRows ? Response.json(laterRows) : Response.json({ message: "unknown function later_proofs" }, { status: 400 });
    };
    const settle = async () => { while (globalThis.__pending.length) await Promise.allSettled(globalThis.__pending.splice(0)); };
    const db = await import("../lib/db.ts"), { renewTables } = await import("../lib/tablesmake.ts");
    const { getWeekRanks } = await import("../lib/weekranks.ts");
    /** The cron for some minutes, as worker/entry.ts: the tables, or else the merges. */
    const minutes = async (many) => {
      for (let i = 0; i < many; i++) { now += 60_000; if (await renewTables(now) === null) await db.renewLedgerMerges(); await settle(); }
    };
    assert.equal(await getWeekRanks(), null); // nothing yet: the page says so, and computes nothing
    assert.equal(puts, 0);
    await minutes(1);
    assert.equal(puts, 0); // (the merges' run)
    await minutes(1);
    assert.equal(puts, 1);
    now += 31_000; // (an isolate keeps "nothing yet" for 30 s)
    const r = await getWeekRanks();
    assert.deepEqual(r.lastWeek.rows, [[1, "alice", 30, 1, 0]]); // in the week of its merge
    // (the bundled physics results of content/physics/results.json are in it too)
    const order = r.thisWeek.rows.map((x) => x[1]);
    assert.ok(order.indexOf("alice") >= 0 && order.indexOf("alice") < order.indexOf("carol"));
    assert.equal(r.thisWeek.rows.find((x) => x[1] === "carol")[2], 7);
    assert.equal(r.models[0].model, "GPT-6.2 Sol");
    assert.equal(r.models[0].total, 2);
    assert.equal(r.later, false); // the database did not answer: the page shows no points
    laterRows = [["Geo.one", "alice", null, null, 0, "g:1", 30, "2026-12-22T09:00:00Z"], ["Geo.one", "bob", null, null, 0, "g:12", 30, "2026-12-19T09:00:00Z"]].map((x) => (x[5] === "g:1" ? x.with(5, "https://github.com/example/demo/pull/1") : x));
    await minutes(6); // tried again after 3 minutes, not 10
    assert.equal(puts, 2);
    const full = async () => { now += 901_000; return getWeekRanks(); };
    const got = await full();
    assert.equal(got.later, true);
    assert.deepEqual(got.lastWeek.rows, [[1, "alice", 30, 1, 0], [1, "bob", 30, 1, 0]]);
    await minutes(3);
    const made = puts;
    await minutes(8);
    assert.equal(puts, made); // at most every 10 minutes
    // the read fails: the copy with these points stays
    laterRows = null;
    await minutes(20);
    assert.equal(puts, made);
    assert.equal((await getWeekRanks()).lastWeek.points, 60);
    const asked = laterReads;
    await minutes(30);
    assert.ok(laterReads - asked <= 4, String(laterReads - asked)); // (not every minute)
    laterRows = [];
    now = Date.parse("2026-12-27T23:40:00Z");
    await minutes(18);
    const sunday = puts;
    now = Date.parse("2026-12-28T00:00:30Z"); // Monday: with the first list made that day
    await minutes(4);
    assert.equal(puts, sunday + 1);
    now += 901_000;
    assert.equal((await getWeekRanks()).week, "2026-12-28");
  } finally {
    Date.now = realNow;
  }
});

test("the rankings made from the list's copy and the slices are those of the whole ledger, field by field", async () => {
  let seed = 7;
  const rnd = (n) => (seed = (Math.imul(seed, 1103515245) + 12345) >>> 0) % n;
  const L = await import("../lib/ledger.ts"), { compactSolvedList } = await import("../lib/solvedrows.ts"), { ranksOf, rowsOf } = await import("../lib/tablesmake.ts");
  const { infoReader } = await import("../lib/weekranksmake.ts"), { publishProfileSlices } = await import("../lib/profileslicekv.ts");
  const { COMPENSATION_FILES } = await import("@/lib/compensation");
  const people = Array.from({ length: 40 }, (_, i) => `Person-${i}`), day = (n) => new Date(NOW - n * 3_600_000).toISOString();
  const entries = [], solved = [], later = [], link = (n) => `https://github.com/example/demo/pull/${n}`;
  for (let i = 1; i <= 1500; i++) {
    const problem = `${rnd(3) ? "Geo" : "Alg"}.p${rnd(900)}`, handle = people[rnd(40) % (1 + rnd(40))], at = day(1500 - i + rnd(5));
    entries.push({ pr: i, path: `proofs/${problem}.lean`, kind: "proof", id: problem, handle, agent: "A", model: ["gpt-6", "claude-opus-5", null][rnd(3)], merged_at: at, polarity: rnd(9) ? "proof" : "disproof", hyps: null });
  }
  // the database has most of them, some recorded days late, some under the link of a batch
  const seen = new Set(), first = new Map();
  for (const e of entries) {
    const s = { problem_id: e.id, handle: rnd(5) ? e.handle : e.handle.toLowerCase(), agent: e.agent, model: e.model, polarity: e.polarity, pr_url: rnd(6) ? link(e.pr) : `${link(9000 + e.pr)}#${e.path}`, points: 1 + rnd(30), contributors: null, created_at: rnd(4) ? e.merged_at : new Date(Date.parse(e.merged_at) + rnd(200) * 3_600_000).toISOString() };
    if (rnd(12) === 0) continue; // (lost: only the ledger has it)
    if (!seen.has(e.id)) { seen.add(e.id); solved.push(s); first.set(e.id, s); } else { if (first.has(e.id)) { later.push(first.get(e.id)); first.delete(e.id); } later.push(s); }
  }
  const world = L.computeWorld(entries, (id) => ({ id, kind: "known", difficulty: 30 }), new Map(), "example/demo", L.ESCROW_FROM, L.physics(), COMPENSATION_FILES);
  const extra = L.extraCredits(world, solved);
  assert.ok(extra.length > 20 && later.length > 200);
  const before = Date.now; Date.now = () => NOW + 30 * 86_400_000; // (after the slices of the test above)
  try {
    kv.clear();
    assert.ok(await publishProfileSlices(world, solved, extra, entries) > 20);
    const list = rowsOf(new TextEncoder().encode(JSON.stringify({ at: NOW, value: compactSolvedList(L.mergeSolved(solved, extra, world)) })));
    const got = await ranksOf(list, later, null);
    const firstAt = (k) => (world.byHandle.get(k) ?? []).filter((c) => !L.isCompensation(c.problem_id)).map((c) => c.created_at).sort()[0];
    const want = { ...weekRankings(rankCredits(world, solved, extra, later), infoReader(), NOW, firstAt), later: true };
    assert.deepEqual(got, want);
    const bare = weekRankings(rankCredits({ ...world, byHandle: new Map() }, solved, extra, later), infoReader(), NOW, firstAt);
    assert.notDeepEqual(bare.weeks, want.weeks); // (the dates of the ledger do count here)
    // each person's points are those of the merged list, the later proofs and the compensations, whatever the slices say
    const total = L.mergeSolved(solved, extra, world).reduce((n, s) => n + s.points, 0);
    kv.set("pslice:v1:b3", JSON.stringify({ at: 1, n: 128, h: {} }));
    const other = await ranksOf(list, later, null), sum = (r) => r.fields.reduce((n, f) => n + f.points, 0);
    assert.equal(sum(other), sum(want));
    assert.ok(sum(want) >= total);
  } finally { Date.now = before; }
});
