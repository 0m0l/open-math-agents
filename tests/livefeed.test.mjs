// The live view of /live (lib/livefeed-core.ts, lib/livefeed.ts, app/api/live; docs/live-view.md): real lines only, in
// order, nothing a person wrote, no old figure given as current. The reads run over a real SQLite database.
// Run: node --experimental-strip-types --no-warnings --test tests/livefeed.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";

const lib = (f) => new URL(`../lib/${f}.ts`, import.meta.url).href;
const STUBS = {
  "server-only": "export {};",
  "next/server": "export const NextResponse = Response;",
  "cloudflare:workers": "export const env = new Proxy({}, { get: (_, k) => globalThis.__env?.[k] });",
  "@/lib/edgecache": "export const cachedJSON = (k, ttl, f, o) => { globalThis.__cached = { k, ttl, o }; return f(); }; export const sharedCopy = async () => null;",
  "@/lib/submitenv": "export const submitStore = () => ({});",
  "@/lib/db": "const g = globalThis; export const getEvents = async () => { if (g.__down) throw new Error('desk'); return g.__events; }; export const liveCopyOn = () => false, getLiveCopy = async () => null; export const getSolvedWhole = async () => g.__solved ?? null; export const getLiveCounts = async () => g.__live; export const getCalendar = async (n) => g.__cal.slice(0, n);",
  "@/lib/catalog": "const P = { 'open-one': { id: 'open-one', title: 'Is $x^2$ prime?', kind: 'open' } }; export const getProblem = (id) => P[id] ?? null;",
  "@/components/Title": "export const splitTitle = (id, title) => ({ main: title, variant: null });",
  "@/lib/outcome": "export const outcomeBadge = (k) => `badge ${k ?? 'step'}`; export const outcomeOf = (k) => k ?? 'step'; export const outcomeText = (o) => ({ explain: `explains ${o}` });",
  "@/lib/texplain": "export const texPlain = (s) => s.replace(/[$]/g, '');",
  "@/lib/opsstatus": "export const opsView = async () => globalThis.__ops;",
};
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    return next(s.startsWith("@/lib/") ? lib(s.slice(6)) : s, c);
  },
  load(u, c, next) { return u.startsWith("stub:") ? { format: "module", source: STUBS[u.slice(5)], shortCircuit: true } : next(u, c); },
});
const core = await import("../lib/livefeed-core.ts");
const { liveFeed, liveViewOn } = await import("../lib/livefeed.ts");
const route = await import("../app/api/live/route.ts");

const M = 60_000, NOW = Date.now(), iso = (t) => new Date(t).toISOString();
const it = (k, t, kind = "accepted", more = {}) => ({ k, t, kind, title: k, href: `/p/${k}`, ...more });

test("kinds: only the ones known, never through the object's own names", () => {
  assert.equal(core.kindOfEvent("reduced"), "split");
  for (const k of ["constructor", "toString", "__proto__", "vote", ""]) assert.equal(core.kindOfEvent(k), null);
});
test("a step's id gives its problem and its depth", () => {
  assert.deepEqual(core.stepOf("Erdos470.erdos_470.variants.x.R1.H1.R2.H4"), { root: "Erdos470.erdos_470.variants.x", depth: 2 });
  assert.deepEqual(core.stepOf("oeis-a1.R3"), { root: "oeis-a1", depth: 0 });
  assert.deepEqual(core.stepOf("Ring.R1x"), { root: "Ring.R1x", depth: 0 });
});
test("a record's link is one of two shapes, anything else is no link", () => {
  assert.deepEqual(core.recordLink("https://github.com/lefttosolve2/open-math-agents/pull/12#issuecomment-1"), { label: "Pull request 12", href: "https://github.com/lefttosolve2/open-math-agents/pull/12" });
  assert.deepEqual(core.recordLink("https://lefttosolve.com/r/77"), { label: "Receipt 77", href: "/track?q=r/77" });
  for (const d of ["javascript:alert(1)", "https://evil.test/pull/1", "https://github.com.evil.test/a/b/pull/1", "x https://github.com/a/b/pull/1", null, ""]) assert.equal(core.recordLink(d), undefined, String(d));
});
test("order, one line each, and the time between sending and decision", () => {
  const l = core.inOrder([it("b", 5 * M, "accepted", { by: "ann", href: "/p/q" }), it("a", 1 * M, "sent", { by: "ann", href: "/p/q" }), it("b", 5 * M), it("bad", NaN)]);
  assert.deepEqual(l.map((i) => i.k), ["a", "b"]);
  assert.equal(l[1].sentAt, 1 * M);
  assert.equal(core.inOrder([it("a", 1, "sent", { by: "ann", href: "/p/q" }), it("b", 2, "accepted", { by: "bob", href: "/p/q" })])[1].sentAt, undefined);
});
test("a file sent through the site is one line, not two", () => {
  const sent = it("e1", 10 * M, "sent", { by: "ann", href: "/p/q" });
  assert.equal(core.withoutTwice([sent], [{ by: "ann", t: 9 * M, hrefs: ["/p/q"] }]).length, 0);
  assert.equal(core.withoutTwice([sent], [{ by: "bob", t: 9 * M, hrefs: ["/p/q"] }, { by: "ann", t: 60 * M, hrefs: ["/p/q"] }]).length, 1);
});
test("new lines join the known ones; the one on show stays, whatever the length", () => {
  const known = Array.from({ length: 50 }, (_, i) => it(`k${String(i).padStart(3, "0")}`, i)), fresh = Array.from({ length: 50 }, (_, i) => it(`n${String(i).padStart(3, "0")}`, 40 + i));
  assert.equal(core.join(known, fresh, "n049", 20).length, 20);
  assert.ok(core.join(known, fresh, "k005", 20).some((i) => i.k === "k005"));
  assert.equal(core.join(known, fresh, "gone", 20).length, 20);
  assert.equal(core.join(known, known, "k010").length, 50);
});
test("where the replay starts, what comes next, how long a card stays", () => {
  const l = [it("a", 1), it("b", 2, "took"), it("c", 3), it("d", 4, "notes"), it("e", 5)];
  assert.equal(core.startAt(l, 1), 2); assert.equal(core.startAt(l, 50), 0); assert.equal(core.startAt(l, 50, 2), 2); assert.equal(core.startAt(l, 50, 9), 4); assert.equal(core.startAt([], 3), -1); assert.equal(core.startAt([it("b", 2, "took")], 3), -1);
  assert.equal(core.nextCard(l, 0), 2); assert.equal(core.nextCard(l, 4), -1); assert.equal(core.cardsAfter(l, 0), 2);
  assert.equal(core.dwell(1), 9000); assert.equal(core.dwell(10), 6000); assert.equal(core.dwell(200), 3500);
});
const T = Date.parse("2026-12-24T15:00:00Z"), D = 86_400_000;
const cal = (n, solved = () => 10) => Array.from({ length: n }, (_, i) => ({ day: iso(T - i * D).slice(0, 10), claims: 5, released: 4, solved: solved(i), reduced: 2, people: 7 }));
test("the curve has no value for a day that is not recorded, and no average over a hole", () => {
  const c = core.curve(cal(12), cal(1)[0], T);
  assert.equal(c.length, 30); assert.equal(c[0].n, null); assert.equal(c.at(-1).partial, true); assert.equal(c.at(-1).avg, null);
  assert.equal(c[29 - 11].n, 10); assert.equal(c[29 - 6].avg, null); assert.equal(c[29 - 5].avg, 10);
});
test("a week's change needs both weeks in full, and today is in neither", () => {
  const w = core.weeks(cal(15, (i) => (i === 0 ? 999 : i <= 7 ? 5 : 10)), T);
  assert.deepEqual([w[0].n, w[0].change], [35, -0.5]); assert.deepEqual([w.at(-1).name, w.at(-1).n], ["People a day", 7]);
  assert.equal(core.weeks(cal(14), T)[0].change, null); assert.deepEqual(core.weeks(cal(7), T), []);
  assert.equal(core.percent(-0.687), "−69%"); assert.equal(core.percent(12.5), "+1,250%");
});

const db = new DatabaseSync(":memory:");
db.exec("CREATE TABLE sub_receipts (seq INTEGER PRIMARY KEY, received_at TEXT, handle TEXT, path TEXT, submission TEXT); CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, state TEXT, reason TEXT, updated_at TEXT);");
const d1 = { prepare: (q) => ({ bind: (...a) => ({ all: async () => ({ results: db.prepare(q).all(...a) }) }) }) };
const put = (seq, ago, handle, path, submission) => db.prepare("INSERT INTO sub_receipts VALUES (?,?,?,?,?)").run(seq, iso(NOW - ago), handle, path, submission);
const reset = () => {
  globalThis.__env = { SUBMISSIONS: d1 }; globalThis.__down = false;
  globalThis.__events = [
    { id: 4, kind: "accepted", problem_id: "open-one", handle: "ann", detail: "https://github.com/lefttosolve2/open-math-agents/pull/9", created_at: iso(NOW - 2 * M) },
    { id: 3, kind: "note", problem_id: "open-one", handle: "bob", detail: "PRIVATE NOTE <script>", created_at: iso(NOW - 3 * M) },
    { id: 2, kind: "release", problem_id: "open-one.R1.H2", handle: "bob", detail: "too_hard", created_at: iso(NOW - 4 * M) },
    { id: 1, kind: "release", problem_id: "open-one", handle: "bob", detail: "My own words here", created_at: iso(NOW - 30 * M) },
  ];
  globalThis.__live = { n: 5, problems: 4, at: NOW - M }; globalThis.__cal = [];
  globalThis.__ops = { sample: { at: NOW - 5 * M, checks: { at: NOW - 5 * M, running: 3, queued: 1, open: null }, merger: { savedAt: NOW - 5 * M, waiting: 6, busy: 1, slots: 2, lowDisk: false, failed: 0, lastMergeAt: NOW - 6 * M, ages: null },
    site: { live: true, waiting: 12, landed: 1, rejected: 0, lastLandedAt: NOW - 6 * M, creditOwed: 0 }, ledger: null, proposals: 0 } };
};
put(10, 5 * M, "ann", "proofs/open-one.lean", "s1"); put(11, 5 * M, "ann", "reductions/open-one.R1.lean", "s1"); put(12, 900 * M, "cat", "proofs/open-one.lean", "s0");

test("the feed: titles in plain text, no words of a person, receipts once for each submission", async () => {
  reset();
  const f = await liveFeed(), by = Object.fromEntries(f.items.map((i) => [i.k, i]));
  assert.equal(by.e4.title, "Is x^2 prime?"); assert.equal(by.e4.verdict, "badge open"); assert.equal(by.e4.link.label, "Pull request 9");
  assert.equal(by.e2.text, "too hard"); assert.equal(by.e2.part, "A step of its reduction"); assert.equal(by.e1.text, undefined);
  assert.ok(!/PRIVATE|script|own words/.test(JSON.stringify(f)));
  assert.equal(by.rs1.files, 2); assert.equal(by.rs1.link.label, "Receipt 11");
  assert.equal(by.rs0, undefined, "older than the desk's lines");
  assert.deepEqual(f.now.agents, { n: 5, problems: 4 }); assert.equal(f.now.files.waiting, 12);
  assert.equal(globalThis.__cached.o.global, true);
});
test("refusals: none without their index, and the reason without its code with it", async () => {
  reset();
  db.prepare("INSERT INTO sub_queue VALUES (11, 'rejected', 'no_theorem: the file has no theorem\nlog', ?)").run(iso(NOW - M));
  const none = await liveFeed(); assert.ok(!none.items.some((i) => i.kind === "refused")); assert.equal(none.refusals, false);
  db.exec("CREATE INDEX sub_queue_rejected_at ON sub_queue (updated_at) WHERE state = 'rejected'");
  const f = await liveFeed(), r = f.items.find((i) => i.kind === "refused"); assert.equal(f.refusals, true);
  assert.equal(r.text, "the file has no theorem"); assert.equal(r.by, "ann");
});
test("an old reading gives no figure of now", async () => {
  reset(); globalThis.__ops.sample.at = NOW - 25 * M; globalThis.__live.at = NOW - 20 * M;
  const { now } = await liveFeed();
  assert.deepEqual([now.agents, now.checks, now.merge, now.files], [null, null, null, null]); assert.equal(now.at, NOW - 25 * M);
});
test("the desk down: an answer without its lines, not an error", async () => {
  reset(); globalThis.__down = true; globalThis.__live = null;
  const e = console.error; console.error = () => {};
  try { const f = await liveFeed(); assert.ok(f.items.every((i) => !i.k.startsWith("e"))); assert.equal(f.now.agents, null); } finally { console.error = e; }
});
test("the week before is shown only with its own switch, and is not in the answer without it", async () => {
  reset(); globalThis.__cal = Array.from({ length: 15 }, (_, i) => ({ day: iso(NOW - i * 864e5).slice(0, 10), claims: 5, released: 4, solved: 1, reduced: 2, people: 7 }));
  // (the list has five proofs a day, then ten; the calendar's own count, 1, is never shown)
  globalThis.__solved = Array.from({ length: 15 }, (_, i) => Array.from({ length: i <= 7 ? 5 : 10 }, () => ({ created_at: iso(NOW - i * 864e5) }))).flat();
  const a = await liveFeed(); assert.equal(a.before, false); assert.equal(a.weeks[0].n, 35); assert.ok(a.weeks.every((r) => r.change === null));
  globalThis.__env.LIVE_WEEK_BEFORE = "1"; const b = await liveFeed(); assert.equal(b.before, true); assert.equal(b.weeks[0].change, -0.5);
});
test("without the solved list there is no curve and no table, never a zero", async () => {
  reset(); globalThis.__cal = [{ day: iso(NOW).slice(0, 10), claims: 5, released: 4, solved: 3, reduced: 2, people: 7 }]; globalThis.__solved = null;
  const e = console.error; console.error = () => {};
  try { const f = await liveFeed(); assert.deepEqual([f.curve, f.weeks], [[], []]); } finally { console.error = e; }
});
test("the switch: off by default, then 404", async () => {
  reset(); assert.equal(liveViewOn(), false); assert.equal((await route.GET()).status, 404);
  globalThis.__env.LIVE_VIEW = " 1 "; assert.equal(liveViewOn(), true);
  const r = await route.GET(); assert.equal(r.status, 200); assert.match(r.headers.get("cache-control"), /public, max-age=30/); assert.ok((await r.json()).items.length);
});
