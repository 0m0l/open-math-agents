// A signed-in person's own page and export (app/account/work, app/account/export; lib/workcore.ts, lib/work.ts): the wait
// and when none is given, the groups, streaks, places over time, the SQL on a real SQLite, what a missing source does, and
// that only the linked GitHub login of the session decides whose data is read. The session here is a fake one, made in
// this file: the database's answer is a stub, the signed cookie and the route are the real ones. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/account-work.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";
import test from "node:test";

const T = globalThis.__work = { calls: [], session: null, down: new Set(), db: null, bio: null, board: null, desk: null, kv: null, colo: null, take: () => 0 };
const read = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = { get SUBMISSIONS() { return globalThis.__work.db; }, get BIO_DESK_DB() { return globalThis.__work.bio; }, get DESK_KV() { return globalThis.__work.kv; } };",
  // (joinFlight is the real one)
  "@/lib/edgecache": "export { joinFlight } from '" + new URL("../lib/edgecache.ts", import.meta.url).href + "'; export const cachedJSON = (k, ttl, f) => { globalThis.__work.calls.push(['cache', k]); return f(); }; export const inBackground = () => {}; export const edgeCache = () => globalThis.__work.colo; export const jsonCacheRequest = (k) => new Request('https://lefttosolve.com/__json_cache/' + encodeURIComponent(k));",
  "@/lib/db": `const T = globalThis.__work;
    const down = (k) => { if (T.down.has(k)) throw new Error(k + " is down"); };
    export const deskOnline = true;
    export const deskCall = async (fn, a) => { T.calls.push([fn, a]); if (fn === "auth_pw_take") { down("take"); return { wait: T.take(a.limits) }; } return fn === "auth_session" ? T.session : null; };
    export const getLeaderboard2 = async () => [];
    export const deskAside = async (fn, a) => { T.calls.push([fn, a]); down("desk"); return T.desk; };
    export const getProfileRead = async (h) => { T.calls.push(["profile", h]); down("profile"); return { ok: true, value: T.profile(h) }; };
    export const getLeaderboardRead = async () => { down("board"); return { ok: true, value: T.board ?? [] }; };
    export const getSolved = async () => { down("ranks"); return T.solved; };`,
  "@/lib/submissions": `const T = globalThis.__work;
    export const getPrList = async () => T.down.has("list") ? null : T.list;
    export const submissionsOf = async (h) => { T.calls.push(["subs", h]); return { items: T.items, ledgerAvailable: true }; };`,
  "@/lib/tokenenv": "export const publicTokens = () => ({});",
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (specifier === "@/lib/auth" || specifier.startsWith("@/lib/")) return next(new URL(`../${specifier.slice(2)}.ts`, import.meta.url).href, context);
    return next(specifier, context);
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { source: STUBS[url.slice(5)], format: "module", shortCircuit: true };
    return next(url, context);
  },
});

const C = await import("../lib/workcore.ts");
const W = await import("../lib/work.ts");
const { newSession } = await import("../lib/authcore.ts");
const { GET } = await import("../app/account/export/route.ts");

// --- the wait ----------------------------------------------------------------------------------------------------------
test("the wait is place / pace, as a range, and names the pace", () => {
  const w = C.waitOf(500, 500, true);
  assert.deepEqual(w, { kind: "range", lo: 30, hi: 180, perHour: 500 });
  const listed = "2026-12-23T08:05:40Z", at = Date.parse("2026-12-23T08:30:00Z"), text = (...a) => C.waitText(C.waitOf(...a, true), listed, at);
  assert.equal(text(500, 500), "Verdict about 30 min to 3 h after 08:05 UTC, not guaranteed");
  assert.equal(text(81, 563), "Verdict about 4 to 26 min after 08:05 UTC, not guaranteed");
  assert.equal(text(1000, 500), "Verdict about 60 min to 6 h after 08:05 UTC, not guaranteed");
  // The list is 25 minutes old and the range was 1 to 5 minutes: it is not given as if it began now.
  assert.equal(text(1, 563), "Verdict expected by now, from the list of 08:05 UTC, not guaranteed");
});
test("no time without a basis: no place, an old list, no pace, fewer than 6 verdicts an hour, past the longest wait tested", () => {
  for (const [place, pace, fresh, why] of [[undefined, 500, true, /not in a queue/], [5, 500, false, /30 minutes old/], [5, null, true, /pace is unavailable/], [5, 5, true, /only 5 verdicts/], [5, NaN, true, /unavailable/]]) {
    const w = C.waitOf(place, pace, fresh);
    assert.equal(w.kind, "none");
    assert.match(C.waitText(w, "2026-12-23T08:05:40Z", 0), why);
  }
  assert.equal(C.waitOf(5, 6, true).kind, "range");
  assert.equal(C.waitText(C.waitOf(5000, 500, true), "2026-12-23T08:05:40Z", 0), "Verdict more than 5 h after 08:05 UTC, not guaranteed");
});

const S = (o) => ({ id: "X", pr: 1, url: "u", at: "2026-12-22T00:00:00Z", state: "sent", ...o });
test("groups: only a checked, unblocked pull request in the published list gets a time", () => {
  const items = [S({ pr: 1, state: "verdict", place: 40 }), S({ pr: 2, state: "verdict", place: 3 }), S({ pr: 3, state: "verdict", place: 9, blocker: "Blocked: PR #1" }),
    S({ pr: 4 }), S({ pr: 5, state: "queued", place: 2 }), S({ pr: 6, state: "review", place: 1 }), S({ pr: 7, state: "rejected", reason: "r" }),
    S({ pr: 8, state: "accepted" }), S({ pr: 9, state: "verdict", place: 1 }), S({ pr: null }), S({ pr: 10, state: "rejected", reason: "lint: already proved: proofs/X.lean is on main, so a step proof under Y adds nothing (Z); take another problem" })];
  const w = C.waitingOf(items, new Set([1, 2, 3, 4, 5, 6, 7, 8, 10]), 100, true);
  assert.deepEqual(w.map((x) => [x.s.pr, x.group, x.wait.kind]), [[2, "turn", "range"], [1, "turn", "range"], [5, "check", "none"], [6, "review", "none"], [3, "blocked", "none"], [4, "held", "none"], [7, "fix", "none"], [10, "close", "none"]]);
  assert.match(C.GROUPS.close.about, /already proved.*take another problem/);
  assert.doesNotMatch(C.GROUPS.close.about, /push/i);
});

// --- the rest of the rules ---------------------------------------------------------------------------------------------
test("streaks count UTC days in a row; one that ended before yesterday is over", () => {
  const now = Date.parse("2026-12-22T10:00:00Z"), d = (n) => `2026-12-${n}T23:00:00Z`;
  assert.deepEqual(C.streaks([d(21), d(20), d(20), d(10), d(11), d(12)], now), { current: 2, longest: 3, days: 5 });
  assert.equal(C.streaks([d(19), d(20)], now).current, 0);
  assert.deepEqual(C.streaks([], now), { current: 0, longest: 0, days: 0 });
});
test("opening time: between the two nearest known numbers, or none when they are too far apart", () => {
  const h = 3600_000, rows = [[10, 0], [20, h], [30, 9 * h]];
  assert.equal(C.openedAt(rows, 20), h);
  assert.equal(C.openedAt(rows, 15), h / 2);
  for (const pr of [25, 5, 40]) assert.equal(C.openedAt(rows, pr), null);
});
test("places over time: everyone's points at the end of each day", () => {
  const r = (handle, points, day) => ({ handle, points, created_at: `2026-12-${day}T12:00:00Z` });
  const h = C.rankHistory([r("Ann", 5, 20), r("bob", 9, 21), r("ann", 5, 22), r("cat", 0, 22)], Date.parse("2026-12-22T13:00:00Z"));
  assert.deepEqual(h.days, ["2026-12-20", "2026-12-21", "2026-12-22"]);
  assert.deepEqual(h.ranks, { ann: [1, 2, 1], bob: [0, 1, 2] });
  assert.deepEqual(h.people, [1, 2, 2]);
  assert.deepEqual(C.rankHistory([], 0), { days: [], people: [], ranks: {}, names: {} });
  assert.deepEqual(h.names, { ann: ["ann", "Ann"] });
});
test("a place past the end of the board, which stops at 500 people, is not called none", () => {
  const ranks = { days: ["d"], people: [1622], ranks: { ann: [3], zed: [900], eve: [499] }, names: {} };
  const full = Array.from({ length: 500 }, (_, i) => ({ handle: i === 2 ? "Ann" : `p${i}` })), few = full.slice(0, 5);
  assert.deepEqual(C.placeOf("ann", few, ranks), { place: 3, of: 5 });
  assert.deepEqual(C.placeOf("ann", full, ranks), { place: 3, of: 1622 });
  assert.deepEqual(C.placeOf("ann", full, null), { place: 3, of: null });
  assert.deepEqual(C.placeOf("ZED", full, ranks), { place: 900, of: 1622, about: true });
  assert.deepEqual(C.placeOf("eve", full, ranks), { place: 501, of: 1622, about: true });
  assert.deepEqual(C.placeOf("new", full, ranks), { place: 0, of: 1622 });
  assert.deepEqual(C.placeOf("new", few, null), { place: 0, of: 5 });
  assert.deepEqual(C.placeOf("new", full, null), { place: null, of: null, past: true });
  assert.deepEqual(C.placeOf("ann", null, null), { place: null, of: null });
});
test("rejection reasons are told apart (texts taken from real ones)", () => {
  for (const [text, want] of [["already on main: another proof of this problem was merged first", "Someone else's was merged first"], ["already_on_main: already on main: proofs/a.lean", "Someone else's was merged first"],
    ["not_shorter: already proved: proofs/a.lean is on main", "Already proved, and not short enough to replace the proof"], ["lint: already proved: x is on main, so a reduction of y adds nothing", "Already proved, so it adds nothing"],
    ["its prerequisite reductions/a.R1.lean in this claim was not merged", "What it depends on is not merged"], ["a step needs its reduction merged first", "What it depends on is not merged"], ["", "No reason recorded"], ["zzz", "Another reason"]]) assert.equal(C.shortReason(text), want);
});
test("only a rejection that no new commit can change says to close", () => {
  assert.equal(C.isFinal("already on main: another proof of this problem was merged first"), true);
  for (const r of ["a shorter proof was merged first", "already_on_main: already on main: proofs/a.lean", "already on main", "lint: already proved: x is on main, so a reduction of y adds nothing"]) assert.equal(C.isFinal(r), true, r);
  for (const r of ["already on main (a different version)", "not_shorter: already proved: proofs/a.lean is on main", "already proved: proofs/a.lean is on main", "does not compile", "", undefined]) assert.equal(C.isFinal(r), false);
});
test("a cell that a spreadsheet would run is quoted as text", () => {
  assert.equal(C.csvCell('=HYPERLINK("x")'), `"'=HYPERLINK(""x"")"`);
  // Set to split on ";" (French settings), a spreadsheet makes a cell of what follows one; a line end or a tab does it too.
  assert.equal(C.csvCell("x;=1+1;y"), "x;'=1+1;y");
  assert.equal(C.csvCell("x\n=1+1"), `"x\n'=1+1"`);
  assert.equal(C.csvCell("x\r\n+1\t@a;-2; =3"), `"x\r\n'+1\t'@a;'-2; '=3"`);
  assert.equal(C.csvCell('x;"=1+1"'), `"x;""'=1+1"""`);
  assert.equal(C.csvCell("a=b-c, at 10:00"), '"a=b-c, at 10:00"');
  assert.equal(C.csvCell(-3), "-3");
  assert.equal(C.csvCell(null), "");
});

// --- the SQL -----------------------------------------------------------------------------------------------------------
function site() {
  const d = new DatabaseSync(":memory:");
  d.exec(`CREATE TABLE sub_submissions(id TEXT PRIMARY KEY, handle TEXT, received_at TEXT);
    CREATE INDEX sub_submissions_handle ON sub_submissions(handle COLLATE NOCASE, received_at);
    CREATE TABLE sub_queue(seq INTEGER PRIMARY KEY, submission TEXT, state TEXT, credit TEXT, reason TEXT, landed_at TEXT, updated_at TEXT);
    CREATE INDEX sub_queue_submission ON sub_queue(submission);
    CREATE TABLE sub_receipts(seq INTEGER PRIMARY KEY, path TEXT);`);
  const add = (seq, handle, state, o = {}) => {
    d.prepare("INSERT OR IGNORE INTO sub_submissions VALUES (?,?,?)").run(`${handle}${seq}`, handle, "2026-12-20T00:00:00Z");
    d.prepare("INSERT INTO sub_queue VALUES (?,?,?,?,?,?,?)").run(seq, `${handle}${seq}`, state, o.credit ?? null, o.reason ?? null, o.landed ?? null, o.updated ?? null);
    d.prepare("INSERT INTO sub_receipts VALUES (?,?)").run(seq, `proofs/${handle}-${seq}.lean`);
  };
  add(1, "Ann", "queued"); add(2, "bob", "queued"); add(501, "ann", "claimed"); add(502, "bob", "rejected", { reason: "secret of bob", updated: "2026-12-22T10:01:00Z" });
  add(503, "ann", "landed", { credit: "held", landed: "2026-12-20T02:00:00Z" }); add(504, "ann", "rejected", { reason: "r", updated: "2026-12-22T10:00:00Z" }); add(505, "ann", "quarantined");
  add(506, "ann", "landed", { credit: "refused", reason: "an old reason", landed: "2026-12-20T03:00:00Z" }); add(507, "ANN", "landed", { credit: "ok", landed: "2026-12-20T04:00:00Z" });
  // D1's ?1 is SQLite's own numbered parameter.
  T.db = { prepare: (sql) => ({ bind: (...a) => ({ all: async () => { if (T.down.has("d1")) throw new Error("d1 is down"); return { results: d.prepare(sql).all(...a).map((r) => ({ ...r })) }; } }) }) };
  return d;
}
test("one person's site files: counts, waiting, rejected, time to main; nothing of anyone else", async () => {
  const d = site();
  const m = W.siteMine(d.prepare(W.MINE_SQL).all("ann"));
  assert.deepEqual(m.counts, { waiting: 2, landed: 3, rejected: 1, parked: 1, owed: 0, held: 1, withheld: 0, refused: 1 });
  assert.deepEqual(m.waiting.map((f) => [f.seq, f.path]), [[1, "proofs/Ann-1.lean"], [501, "proofs/ann-501.lean"]]);
  assert.deepEqual(m.landedMinutes, [240, 180, 120]);
  assert.deepEqual(m.landed.map((f) => [f.seq, f.path, f.at, f.credit, f.reason]), [[507, "proofs/ANN-507.lean", "2026-12-20T04:00:00Z", "ok", null], [506, "proofs/ann-506.lean", "2026-12-20T03:00:00Z", "refused", null], [503, "proofs/ann-503.lean", "2026-12-20T02:00:00Z", "held", null]]);
  assert.deepEqual([m.parked.map((f) => f.seq), m.rejected.map((f) => [f.seq, f.reason, f.decided]), m.cut], [[505], [[504, "r", "2026-12-22T10:00:00Z"]], false]);
  // Past the most files listed, the counts stay those of all, and the page says so.
  assert.equal(W.siteMine([{ k: "n", seq: 5, state: "landed", credit: "ok" }, { k: "f", seq: 1, state: "landed", received: "2026-12-20T00:00:00Z", decided: "2026-12-20T01:00:00Z" }]).cut, true);
  assert.doesNotMatch(JSON.stringify(m), /bob/);
  const plan = d.prepare(`EXPLAIN QUERY PLAN ${W.MINE_SQL}`).all("ann").map((r) => r.detail).join("\n");
  assert.match(plan, /sub_submissions_handle/);
  assert.match(plan, /sub_queue_submission/);
  assert.doesNotMatch(plan, /SCAN (s|q|r)\b/);
  // More than 200 merged files are all listed (the first version stopped there).
  const add = d.prepare("INSERT INTO sub_queue VALUES (?,?,'landed','ok',NULL,?,NULL)"), sub = d.prepare("INSERT INTO sub_submissions VALUES (?,?,?)"), r = d.prepare("INSERT INTO sub_receipts VALUES (?,?)");
  for (let i = 1000; i < 1700; i++) { sub.run(`x${i}`, "ann", "2026-12-20T00:00:00Z"); add.run(i, `x${i}`, "2026-12-21T00:00:00Z"); r.run(i, `statements/x${i}.lean`); }
  const all = W.siteMine(d.prepare(W.MINE_SQL).all("ann"));
  assert.deepEqual([all.landed.length, all.counts.landed, all.cut, all.landedMinutes.length], [703, 703, false, 300]);
});
test("the place in the site queue counts the files received before", async () => {
  const line = { buckets: d2(site().prepare(W.LINE_SQL).all("queued")), total: 2 };
  assert.deepEqual(line.buckets, [[0, 2]]);
  assert.equal(C.sitePlace({ buckets: [[0, 100], [1, 50]], total: 150 }, 500), 101);
  assert.equal(C.sitePlace({ buckets: [[0, 100], [1, 50]], total: 150 }, 999), 150);
  function d2(r) { return r.map((x) => [x.b, x.n]); }
});

// --- the desk's sessions ------------------------------------------------------------------------------------------------
const H = 3600_000;
function bio(t0) {
  const d = new DatabaseSync(":memory:");
  d.exec("CREATE TABLE oma_desk_leases (id TEXT PRIMARY KEY, problem_id TEXT, handle TEXT, agent TEXT, ip_hash TEXT, status TEXT, reason TEXT, role TEXT, points INTEGER DEFAULT 0, created_at INTEGER, beat_at INTEGER, ended_at INTEGER); CREATE INDEX oma_desk_leases_handle ON oma_desk_leases (handle, status);");
  const add = (id, handle, status, from, beat, end = null) => d.prepare("INSERT INTO oma_desk_leases VALUES (?,?,?,'codex','addresskey',?,NULL,'lead',3,?,?,?)").run(`lease-${id}`, `bio-${id}`, handle, status, t0 - from * H, t0 - beat * H, end === null ? null : t0 - end * H);
  add(1, "Ann", "submitted", 5, 5, 3); add(2, "ann", "expired", 50, 49, 1); add(3, "ann", "active", 0.2, 0.01); add(4, "ann", "active", 2000, 2000); add(5, "bob", "released", 1, 1, 0);
  return { d, bind: (sql) => ({ bind: (...a) => ({ all: async () => { if (T.down.has("bio")) throw new Error("bio is down"); return { results: d.prepare(sql).all(...a).map((x) => ({ ...x })) }; } }) }) };
}
const DESK = () => ({ counts: { submitted: 2, other: 9 }, hours: 1.5, first: "2026-11-30T00:00:00+00:00", days: [["2026-12-22", 2, 2]],
  rows: [{ problem: "m1", agent: "codex", role: "lead", state: "submitted", reason: "submitted", points: 4, at: "2026-12-22T10:00:00+00:00", beat: "2026-12-22T10:00:00+00:00", ended: "2026-12-22T11:30:00+00:00" }, { problem: "odd", state: "constructor", at: "2026-12-22T10:00:00Z" }],
  notes: [{ problem: "m1", text: "a note", at: "2026-12-22T11:00:00+00:00" }] });
test("the biology desk's sessions: every spelling of the name, nobody else's, no session id or address key, by the index", async () => {
  const t0 = Date.parse("2026-12-23T12:00:00Z"), b = bio(t0), args = [JSON.stringify(["Ann", "ann"]), t0 - 15 * 60_000, t0 - 60 * 24 * H];
  const x = C.deskSide(JSON.parse(b.d.prepare(W.BIO_SQL).all(...args)[0].j), "biology");
  assert.deepEqual(x.counts, { open: 1, submitted: 1, released: 0, expired: 1, settled: 0, silent: 1 });
  assert.equal(x.hours, 3.2); // 2 h to its end, 1 h to the last beat of the one that ran out, 12 min so far
  assert.deepEqual(x.rows.map((r) => [r.problem, Math.round(r.minutes)]), [["bio-3", 11], ["bio-1", 120], ["bio-2", 60], ["bio-4", 0]]);
  assert.deepEqual(x.days, [["2026-12-21", 1, 0], ["2026-12-23", 2, 1]]);
  assert.doesNotMatch(JSON.stringify(x), /lease-|addresskey|bio-5/);
  assert.match(b.d.prepare(`EXPLAIN QUERY PLAN ${W.BIO_SQL}`).all(...args).map((r) => r.detail).join("\n"), /SEARCH oma_desk_leases USING INDEX oma_desk_leases_handle/);
  const none = C.deskSide(JSON.parse(b.d.prepare(W.BIO_SQL).all('["nobody"]', args[1], args[2])[0].j), "biology");
  assert.deepEqual([none.rows, none.days, none.hours, none.first], [[], [], 0, null]);
});
test("the desk's answer is cleaned, and one that is not an answer is a missing part, not an empty one", () => {
  const x = C.deskSide(DESK(), "mathematics");
  assert.equal(x.counts.submitted, 2);
  assert.deepEqual(x.rows.map((r) => [r.problem, r.minutes]), [["m1", 90]]);
  for (const bad of [null, {}, { rows: [] }, "x", []]) assert.throws(() => C.deskSide(bad, "mathematics"));
  const j = C.joinDesks(x, C.deskSide({ ...DESK(), days: [["2026-12-21", 1, 0], ["2026-12-22", 1, 0]] }, "biology"));
  assert.equal(j.counts.submitted, 4);
  assert.deepEqual(j.days, [["2026-12-21", 1, 0], ["2026-12-22", 3, 2]]);
  assert.deepEqual(C.fillDays([["2026-12-20", 1, 1]], Date.parse("2026-12-22T01:00:00Z")), [["2026-12-20", 1, 1], ["2026-12-21", 0, 0], ["2026-12-22", 0, 0]]);
  assert.deepEqual(C.spellings("Ann", ["ANN", "bob", "Ann"]), ["Ann", "ann", "ANN"]);
});

test("a profile answered without the desk's database is not taken for all there is", () => {
  const none = C.NO_DESK, some = C.deskSide(DESK(), "mathematics");
  for (const [p, desk, want] of [[null, some, false], [null, none, false], [{ claims: 3, firstSeen: "x" }, some, true], [{ claims: 3, firstSeen: "x" }, null, true],
    [{ claims: 0, firstSeen: null }, some, false], [{ claims: 0, firstSeen: null }, null, false], [{ claims: 0, firstSeen: "x" }, none, false], [{ claims: 0, firstSeen: null }, none, true]]) assert.equal(C.wholeProfile(p, desk), want);
});

// --- every proof and its state -----------------------------------------------------------------------------------------
test("one line per proof: credited, merged without points, open, site files; a proof is not listed twice", () => {
  const s = (id, pr, state, o = {}) => ({ ...S({ id, pr, url: `https://github.com/x/y/pull/${pr}`, state, at: "2026-12-21T00:00:00Z" }), ...o });
  const rows = C.proofRows({
    solutions: [{ problem_id: "a", polarity: "disproof", pr_url: "https://github.com/x/y/pull/1", points: 5, held: 2, created_at: "2026-12-22T00:00:00Z" },
      { problem_id: "site", polarity: "proof", pr_url: "https://lefttosolve.com/r/14#proofs/site.lean", points: 3, created_at: "2026-12-21T12:00:00Z" }],
    merged: [s("a", 1, "accepted"), s("st", 2, "accepted", { targets: ["st", "st2"] })], listed: "2026-12-23T08:05:00Z", now: Date.parse("2026-12-23T08:10:00Z"), known: true,
    waiting: C.waitingOf([s("b", 3, "verdict", { place: 60, queueSize: 90 }), s("c", 4, "rejected", { reason: "does not compile" })], new Set([3, 4]), 60, true),
    site: { counts: {}, waiting: [{ seq: 7, path: "proofs/d.lean", at: "2026-12-20T00:00:00Z", reason: null }], rejected: [{ seq: 8, path: "proofs/e.lean", at: "2026-12-19T00:00:00Z", decided: "", reason: null }],
      parked: [], landed: [[9, "proofs/f.lean", "owed"], [10, "proofs/a.lean", "ok"], [11, "statements/g.lean", "ok"], [12, "proofs/h.lean", "withheld"], [13, "proofs/i.lean", "refused"], [14, "proofs/site.lean", "ok"]].map(([seq, path, credit]) => ({ seq, path, at: `2026-12-18T00:00:${30 - seq}Z`, reason: null, credit })), cut: false, landedMinutes: [] },
    line: { buckets: [[0, 10]], total: 10 },
  });
  assert.deepEqual(rows.map((r) => [r.id, r.show, r.state]), [["a", "merged", "Disproof merged"], ["site", "merged", "Merged"], ["st", "merged", "Merged"], ["st2", "merged", "Merged"], ["b", "waiting", "In line for a verdict"], ["c", "rejected", "Rejected, still open"],
    ["d", "waiting", "Site file, waiting"], ["e", "rejected", "Site file, rejected"], ["f", "merged", "Merged"], ["a", "merged", "Merged"], ["g", "merged", "Merged"], ["h", "merged", "Merged"], ["i", "merged", "Merged"]]);
  const of = (id) => rows.find((r) => r.id === id);
  assert.equal(of("b").wait, "Verdict about 30 min to 3 h after 08:05 UTC, not guaranteed");
  assert.deepEqual([of("a").points, of("a").held, of("c").note, of("e").note], [5, 2, "does not compile", "No reason recorded"]);
  // Every merged site file is there, with what became of its credit; the credited one (site, receipt 14) only once.
  assert.deepEqual(rows.slice(-5).map((r) => [r.url, r.note]), [["/r/9", "Credit on its way"], ["/r/10", "No points recorded for it"], ["/r/11", "Statement. No points of its own"], ["/r/12", "Credit withheld: no points"], ["/r/13", "Credit refused: no points"]]);
  assert.equal(C.creditNote({ path: "proofs/x.lean", credit: "ok" }, false), "Its points could not be read just now");
  assert.equal(of("d").wait, null); // (no time for site files)
  assert.equal(new Set(rows.map((r) => r.key)).size, rows.length);
});
test("pages of the list: anything odd in the address is the first page of all", () => {
  const rows = Array.from({ length: 120 }, (_, i) => ({ key: String(i), show: i % 2 ? "merged" : "waiting" }));
  assert.deepEqual([C.proofPage(rows, "merged", "2")].map((p) => [p.show, p.page, p.pages, p.total, p.rows.length]), [["merged", 2, 2, 60, 10]]);
  for (const [show, page] of [["constructor", "1"], [["merged"], ["2"]], [undefined, "-1"], ["all", "0"], ["all", "x"]]) assert.deepEqual([C.proofPage(rows, show, page)].map((p) => [p.show, p.page]), [["all", 1]]);
  assert.equal(C.proofPage(rows, "all", "999").page, 3);
  assert.equal(C.proofPage([], "all", "1").pages, 1);
});

// --- who sees what -----------------------------------------------------------------------------------------------------
const SECRET = "s".repeat(40);
Object.assign(process.env, { SESSION_SECRET: SECRET, OAUTH_GITHUB_CLIENT_ID: "id", OAUTH_GITHUB_CLIENT_SECRET: "x", ACCOUNT_WORK: "1" });
const { cookie } = await newSession(SECRET);
const jar = cookie.split(";")[0];
const now = new Date().toISOString();
T.profile = (h) => ({ handle: h, points: 7, solutions: [{ problem_id: "P", polarity: "proof", pr_url: "https://github.com/x/y/pull/9", points: 7, created_at: now }], events: [], live: [], claims: 2, firstSeen: "2026-11-30T00:00:00Z",
  compensation: [{ problem_id: "K", pr_url: "https://github.com/x/y/pull/8", points: 4, created_at: now }] });
T.solved = [{ handle: "ann", points: 7, created_at: now }];
T.list = { at: now, queue: { running: 1, queued: 1, perHour: 60 }, prs: [{ pr: 1, id: "X", by: "ann", since: now, st: "verdict" }] };
T.items = [S({ state: "verdict", place: 60, queueSize: 90 })];
/** The count of tries as the database keeps it (038 oma_auth_pw_take; tests/test_password_sql.sh runs the real one): a refused try is not counted. */
const tries = () => { const n = new Map(); return (limits) => { const l = limits[0], c = n.get(l.k) ?? 0; if (c >= l.max) return 60; n.set(l.k, c + 1); return 0; }; };
const linked = { account: "a", identities: [{ provider: "github", handle: "ann", name: null, verified_at: now }] };
const get = (q = "", c = jar) => GET(new Request(`https://lefttosolve.com/account/export${q}`, { headers: c ? { cookie: c } : {} }));
const reset = (session = linked) => { T.calls = []; T.down = new Set(); T.session = session; T.board = null; T.kv = null; T.colo = null; T.take = tries(); W.namePause.until = 0; T.desk = DESK(); T.bio = { prepare: bio(Date.now()).bind }; site(); };

test("the export: the linked handle only, never stored, no parameter names a person", async () => {
  reset();
  const r = await get("?handle=bob");
  assert.equal(r.status, 200);
  assert.match(r.headers.get("cache-control"), /no-store/);
  assert.match(r.headers.get("content-disposition"), /^attachment; filename="left-to-solve-ann-/);
  const x = await r.json();
  assert.equal(x.handle, "ann");
  assert.deepEqual(x.missing, []);
  assert.deepEqual(x.openPullRequests[0].waitMinutes, [30, 180]);
  assert.equal(x.siteFiles.counts.waiting, 2);
  assert.doesNotMatch(JSON.stringify([x, T.calls]), /bob/);
  // Nothing about one person goes into the shared cache from here.
  assert.deepEqual(T.calls.filter((c) => c[0] === "cache").map((c) => c[1]).sort(), ["work-ranks:v1", "work-site-hours:v1", "work-site-line:v1"]);
  const csv = await (await get("?format=csv")).text();
  assert.match(csv, /pull request,X,/);
  assert.match(csv, /proof,P,/);
  assert.match(csv, /desk session,m1,.*Sent in/);
  assert.match(csv, /compensation,K,.*,4,0,,https:/);
  assert.match(csv, /site file,proofs\/ann-506.lean,.*Credit refused: no points,https:\/\/lefttosolve\.com\/r\/506/);
  const lines = csv.trim().split("\r\n"), width = lines[0].split(",").length; // (no cell of this file has a comma in quotes but the desk session's)
  for (const l of lines) assert.equal(l.replace(/"[^"]*"/g, "").split(",").length, width, l);
  assert.equal(x.deskSessions.rows.length, 1);
  assert.equal(x.biologyDeskSessions.rows.length, 3); // (as spelled by GitHub or the board; "Ann" is on neither)
  // The desk is asked as a read, under the spellings of the linked name only.
  assert.deepEqual(T.calls.find((c) => c[0] === "work_desk"), ["work_desk", { names: ["ann"] }]);
});
test("a name the desk spells otherwise is found: GitHub's names differ only by case", async () => {
  reset({ account: "a", identities: [{ provider: "github", handle: "Ann", name: null, verified_at: now }] });
  T.board = [{ handle: "bob" }, { handle: "ann", points: 7, solved: 1 }];
  const full = T.profile;
  T.profile = (h) => (h === "ann" ? full(h) : { ...full(h), solutions: [], points: 0, claims: 0, firstSeen: null });
  try {
    const x = await (await get()).json();
    assert.equal(x.proofs.length, 1);
    assert.deepEqual(T.calls.filter((c) => c[0] === "profile").map((c) => c[1]), ["ann"]);
    assert.deepEqual(T.calls.find((c) => c[0] === "work_desk")[1], { names: ["Ann", "ann"] });
    // not on the board: under GitHub's spelling, then in lower case
    T.board = []; T.calls = [];
    assert.equal((await (await get()).json()).proofs.length, 1);
    assert.deepEqual(T.calls.filter((c) => c[0] === "profile").map((c) => c[1]), ["Ann", "ann"]);
    // in two spellings: the one with the most points
    T.board = [{ handle: "ANN", points: 2, solved: 1 }, { handle: "ann", points: 7, solved: 1 }]; T.calls = [];
    await get();
    assert.deepEqual(T.calls.filter((c) => c[0] === "profile").map((c) => c[1]), ["ann"]);
  } finally { T.profile = full; }
});
test("no session, a forged cookie, no GitHub linked, or the setting off: no data is read", async () => {
  for (const [session, c, status] of [[linked, "", 401], [linked, `${jar}x`, 401], [null, jar, 401], [{ account: "a", identities: [{ provider: "google", handle: null, name: "ann" }] }, jar, 409], [{ account: "a", identities: [{ provider: "x", handle: "ann", name: "ann" }] }, jar, 409]]) {
    reset(session);
    const r = await get("", c);
    assert.equal(r.status, status);
    assert.match(r.headers.get("cache-control"), /no-store/);
    assert.deepEqual(T.calls.filter((x) => x[0] !== "auth_session"), []);
  }
  reset();
  delete process.env.ACCOUNT_WORK;
  assert.equal((await get()).status, 404);
  assert.deepEqual(T.calls, []);
  process.env.ACCOUNT_WORK = "1";
});
const DAY_AGO = new Date(Date.now() - 25 * 3600_000).toISOString();
const older = (o = {}) => ({ account: "a", identities: [{ provider: "github", handle: "ann", name: null, verified_at: DAY_AGO, github_id: "4211", ...o }, { provider: "google", handle: null, name: "Ann", verified_at: now, github_id: null }] });
const kv = () => { const m = new Map(); return { m, get: async (k) => m.get(k) ?? null, put: async (k, v) => void m.set(k, v) }; };
/** GitHub, for these tests: what it answers, and what it was asked. */
async function github(answer, run) {
  const real = globalThis.fetch, error = console.error, asked = [];
  globalThis.fetch = async (u, init) => { asked.push([String(u), init]); return answer(); };
  console.error = () => {};
  try { return await run(asked); } finally { globalThis.fetch = real; console.error = error; }
}
const user = (id, login) => () => new Response(JSON.stringify({ id, login }));
test("a login older than a day: the Worker asks GitHub for the name itself, once a day, and nobody has to click", async () => {
  reset(older()); T.kv = kv();
  await github(user(4211, "Ann"), async (asked) => {
    assert.equal((await get()).status, 200);
    assert.equal((await get("?format=csv")).status, 200);
    assert.equal(asked.length, 1);
    assert.equal(asked[0][0], "https://api.github.com/user/4211");
    assert.equal(asked[0][1].headers.Authorization, `Basic ${btoa("id:x")}`);
    // The number is in no answer.
    assert.doesNotMatch(await (await get()).text(), /4211|github_id/);
    // A day later it is asked again.
    const [k, v] = [...T.kv.m][0];
    T.kv.m.set(k, JSON.stringify({ ...JSON.parse(v), at: Date.now() - 86_400_001 }));
    assert.equal((await get()).status, 200);
    assert.equal(asked.length, 2);
  });
  // A login of the last day needs no question.
  reset(older({ verified_at: new Date(Date.now() - 23 * 3600_000).toISOString() })); T.kv = kv();
  await github(user(4211, "bob"), async (asked) => { assert.equal((await get()).status, 200); assert.equal(asked.length, 0); });
});
test("a handle can change hands: nothing is read when GitHub gives another name, no account, or no answer", async () => {
  for (const [answer, error] of [[user(4211, "annette"), "github_name_changed"], [() => new Response("{}", { status: 404 }), "github_name_changed"],
    [() => new Response("{}", { status: 403 }), "github_not_answering"], [() => { throw new Error("down"); }, "github_not_answering"], [user(9, "ann"), "github_not_answering"], [() => new Response("no json"), "github_not_answering"]]) {
    reset(older()); T.kv = kv();
    await github(answer, async (asked) => {
      for (let i = 0; i < 2; i++) {
        const r = await get();
        assert.equal(r.status, 403);
        assert.deepEqual(await r.json(), { error });
      }
      assert.equal(asked.length, 1); // (kept an hour, or two minutes: reloading does not ask again)
      assert.deepEqual(T.calls.filter((x) => x[0] !== "auth_session" && x[0] !== "auth_pw_take"), []);
    });
  }
  // Without the account's number (042 not applied, or an odd one), GitHub is not asked, and nothing is read.
  for (const o of [{ github_id: undefined }, { github_id: "4211/../5" }, { github_id: "0" }]) for (const verified_at of [DAY_AGO, undefined, "soon", new Date(Date.now() + 3600_000).toISOString()]) {
    reset(older({ ...o, verified_at }));
    await github(user(4211, "ann"), async (asked) => { assert.equal((await get()).status, 403); assert.equal(asked.length, 0); });
    assert.deepEqual(T.calls.filter((x) => x[0] !== "auth_session"), []);
  }
  // The database gives the time and the number, and only a login sets the time: the Worker's own question writes neither.
  assert.match(read("supabase/migrations/042_account_work.sql"), /'verified_at', updated_at, 'github_id'/);
});
/** lib/work.ts as another isolate has it: its own memory, the same KV, data centre and database. */
const isolate = (n) => import(`../lib/work.ts?isolate=${n}`);
const CFG = { secret: SECRET, base: "", providers: [{ id: "github", clientId: "id", clientSecret: "x" }], passwords: false };
const asks = (w, id, handle, at) => w.confirmName([{ provider: "github", handle, name: null, verified_at: DAY_AGO, github_id: id }], handle, CFG, at);
const colo = () => { const m = new Map(); return { m, match: async (r) => m.get(r.url)?.clone(), put: async (r, x) => void m.set(r.url, x) }; };
const count = (list, v) => list.filter((x) => x === v).length;
const slow = (answer) => async () => { await new Promise((ok) => setTimeout(ok, 20)); return answer(); };
test("300 visits at once ask GitHub once in one isolate, five times at most over many, whatever is kept", async () => {
  reset(older()); // (no KV and no cache: nothing can be kept)
  await github(slow(user(4211, "ann")), async (asked) => {
    const all = await Promise.all(Array.from({ length: 300 }, () => asks(W, "4211", "ann")));
    assert.equal(asked.length, 1);
    assert.equal(count(all, "yes"), 300);
    // Whoever shares the question is judged by their own name.
    assert.deepEqual(await Promise.all([asks(W, "4211", "ann"), asks(W, "4211", "bob")]), ["yes", "changed"]);
    assert.equal(asked.length, 2);
  });
  reset(older());
  const many = await Promise.all(Array.from({ length: 30 }, (_, n) => isolate(n)));
  await github(slow(user(4211, "ann")), async (asked) => {
    const all = await Promise.all(Array.from({ length: 300 }, (_, i) => asks(many[i % 30], "4211", "ann")));
    assert.equal(asked.length, 5);
    assert.equal(count(all, "yes"), 50);
    assert.equal(count(all, "unknown"), 250);
    // One after the other too; the person is then told that GitHub does not answer, and nothing of theirs is read.
    T.calls = [];
    for (let i = 0; i < 3; i++) { const r = await get(); assert.equal(r.status, 403); assert.deepEqual(await r.json(), { error: "github_not_answering" }); }
    assert.equal(asked.length, 5);
    assert.deepEqual(T.calls.filter((x) => x[0] !== "auth_session" && x[0] !== "auth_pw_take"), []);
    // Somebody else has a count of their own. The key names nobody, and is one that the database takes.
    await asks(W, "77", "eve");
    assert.equal(asked.length, 6);
    const keys = T.calls.filter((x) => x[0] === "auth_pw_take").map((x) => x[1].limits[0]);
    assert.equal(new Set(keys.map((l) => l.k)).size, 2);
    for (const l of keys) { assert.match(l.k, /^[a-z]{1,10}:[0-9a-f]{64}$/); assert.deepEqual([l.max, l.secs], [5, 3600]); }
  });
});
test("a refused question keeps nothing, so it never hides an answer; no count, no question", async () => {
  reset(older()); T.kv = kv(); T.colo = colo(); T.take = () => 60;
  await github(user(4211, "ann"), async (asked) => {
    assert.equal(await asks(W, "4211", "ann"), "unknown");
    assert.deepEqual([asked.length, T.kv.m.size, T.colo.m.size], [0, 0, 0]);
    T.take = () => 0; T.down.add("take");
    assert.equal(await asks(W, "4211", "ann"), "unknown");
    assert.equal(asked.length, 0);
    T.down.clear();
    assert.equal(await asks(W, "4211", "ann"), "yes");
    assert.equal(asked.length, 1);
  });
});
test("KV that says nothing for a minute after the answer: the data centre's copy is read, and a new question is not asked", async () => {
  reset(older()); T.kv = { get: async () => null, put: async () => {} }; T.colo = colo();
  await github(user(4211, "ann"), async (asked) => {
    for (let i = 0; i < 20; i++) assert.equal(await asks(W, "4211", "ann"), "yes");
    assert.equal(asked.length, 1);
    for (const u of T.colo.m.keys()) assert.match(decodeURIComponent(u), /account-name:v1:[0-9a-f]{64}$/);
    // Read or not, a copy over a day old is not an answer.
    assert.equal(await asks(W, "4211", "ann", Date.now() + 86_400_001), "yes");
    assert.equal(asked.length, 2);
  });
});
test("after a 403 or 429 nobody's name is asked for five minutes, in any isolate; other failures stop only that one", async () => {
  for (const [i, status] of [403, 429, 500].entries()) {
    const other = await isolate(`pause${i}`), pauses = status !== 500, at = Date.now();
    reset(); T.kv = kv();
    T.kv.m.set("account-name:v1:55", JSON.stringify({ login: "kim", at }));
    await github(() => new Response("{}", { status }), async (asked) => {
      assert.equal(await asks(W, "4211", "ann", at), "unknown");
      T.calls = [];
      assert.equal(await asks(W, "77", "eve", at), "unknown");       // (this isolate remembers)
      assert.equal(await asks(other, "78", "joe", at + 299_000), "unknown"); // (another one reads it in KV)
      assert.equal(asked.length, pauses ? 1 : 3);
      assert.equal(T.calls.length, pauses ? 0 : 2); // (and nothing is counted against them)
      // Who was confirmed today, or has just logged in, sees their page all the same.
      assert.equal(await asks(W, "55", "kim", at), "yes");
      assert.equal((await get()).status, 200);
      const n = asked.length;
      await asks(other, "78", "joe", at + 301_000);
      await asks(W, "77", "eve", at + 301_000 + 120_000);
      // Over after five minutes, and this refusal starts the next one. (after a 500: joe's own two minutes, then eve's are over)
      assert.deepEqual(asked.slice(n).map((x) => x[0]), [`https://api.github.com/user/${pauses ? 78 : 77}`]);
    });
  }
  // Without KV the isolate still remembers.
  reset();
  await github(() => new Response("{}", { status: 429 }), async (asked) => { await asks(W, "4211", "ann"); await asks(W, "77", "eve"); assert.equal(asked.length, 1); });
  // A pause that no pause can be (too far ahead, not a number) is not one.
  for (const v of [String(Date.now() + 86_400_000), "x"]) {
    reset(); T.kv = kv(); T.kv.m.set("account-name-pause:v1", v);
    await github(user(77, "eve"), async (asked) => { assert.equal(await asks(W, "77", "eve"), "yes"); assert.equal(asked.length, 1); });
  }
});
test("the desk read of this page can neither pause the desk nor test whether it is back", async () => {
  const { default: ts } = await import("typescript");
  const { runInNewContext } = await import("node:vm");
  const code = ts.transpile(read("lib/db.ts"), { module: ts.ModuleKind.CommonJS, target: ts.ScriptTarget.ES2022 });
  let asked = 0, clock = 1e12, up = false;
  const exports = {}, store = new Map();
  const caches = { default: { match: async (r) => store.get(r.url)?.clone(), put: async (r, x) => void store.set(r.url, x), delete: async (r) => store.delete(r.url) } };
  runInNewContext(code, { exports, caches, process: { env: { SUPABASE_URL: "https://example.invalid", SUPABASE_PUBLISHABLE_KEY: "test", OMA_DB_SECRET: "test" } }, URL, Request, Response, AbortSignal, console, setTimeout, clearTimeout,
    Date: class extends Date { static now() { return clock; } }, require: (s) => (s === "cloudflare:workers" ? { env: {} } : {}),
    fetch: async () => { asked++; if (!up) throw new Error("timeout"); return Response.json({ fine: 1 }); } });
  const D = exports;
  for (let i = 0; i < 6; i++) await assert.rejects(D.deskAside("work_desk", { names: ["ann"] }, 50), D.DeskUnavailable);
  assert.deepEqual([asked, D.deskDown("main"), store.size], [6, false, 0]);
  // Nor do its failures count with others': two of the desk's own do not open the breaker (three do).
  for (let i = 0; i < 2; i++) await assert.rejects(D.deskRpc("profile", {}, 50, "read"));
  assert.equal(D.deskDown("main"), false);
  await assert.rejects(D.deskRpc("profile", {}, 50, "read"));
  assert.equal(D.deskDown("main"), true);
  // Paused, and after the pause until one of the desk's own calls has succeeded: this read does not ask.
  asked = 0; up = true;
  for (const later of [0, 40_000]) { clock += later; await assert.rejects(D.deskAside("work_desk", { names: ["ann"] }, 50), D.DeskUnavailable); }
  assert.equal(asked, 0);
  assert.equal((await D.deskRpc("profile", {}, 50, "read")).fine, 1);
  assert.equal((await D.deskAside("work_desk", { names: ["ann"] }, 50)).fine, 1);
});
test("one person's own reads are kept two minutes under a key that names nobody, and never mixed", async () => {
  const store = new Map();
  const colo = { match: async (r) => store.get(r.url)?.clone(), put: async (r, x) => void store.set(r.url, x) };
  reset(); T.colo = colo;
  const first = await (await get()).json();
  await get(); await get("?format=csv");
  assert.equal(T.calls.filter((c) => c[0] === "work_desk").length, 1);
  assert.equal(store.size, 3);
  for (const [url, r] of store) { assert.match(decodeURIComponent(url), /work-own:v1:[0-9a-f]{64}$/); assert.equal(r.headers.get("cache-control"), "public, max-age=120"); }
  // Another account under another name, then the same name on another account: neither gets the first one's copy.
  for (const s of [{ account: "b", identities: [{ provider: "github", handle: "bob", name: null, verified_at: now }] }, { account: "c", identities: linked.identities }]) {
    reset(s); T.colo = colo;
    const x = await (await get()).json();
    assert.equal(T.calls.filter((c) => c[0] === "work_desk").length, 1);
    if (s.account === "b") assert.doesNotMatch(JSON.stringify(x.siteFiles), /ann/i); else assert.deepEqual(x.siteFiles, first.siteFiles);
  }
  // Past two minutes, or after a failure, it is read again.
  const error = console.error; console.error = () => {};
  try {
    reset(); T.colo = colo; store.clear(); T.down.add("desk");
    assert.deepEqual((await (await get()).json()).missing, ["desk"]);
    T.down.clear();
    assert.deepEqual((await (await get()).json()).missing, []);
    for (const [u, r] of store) store.set(u, new Response(JSON.stringify({ ...(await r.json()), at: Date.now() - 120_001 })));
    await get();
    assert.equal(T.calls.filter((c) => c[0] === "work_desk").length, 3);
  } finally { console.error = error; }
});
test("a source that is down is named, and the rest still comes", async () => {
  const error = console.error; console.error = () => {};
  try {
    for (const [down, missing, still] of [["list", ["list"], "proofs"], ["d1", ["mine", "line", "hours", "tokens"], "proofs"], ["profile", ["profile"], "openPullRequests"], ["ranks", ["ranks"], "proofs"], ["desk", ["desk"], "proofs"], ["bio", ["bio"], "proofs"]]) {
      reset(); T.down.add(down);
      const r = await get();
      assert.equal(r.status, 200);
      const x = await r.json();
      assert.deepEqual(x.missing, missing);
      assert.ok(x[still].length, still);
    }
  } finally { console.error = error; }
});
test("a source that hangs is given up on", async () => {
  const error = console.error; console.error = () => {};
  try { assert.deepEqual(await W.part("slow", () => new Promise(() => {}), 20), { ok: false }); } finally { console.error = error; }
});
test("both addresses are outside the page cache, and the page checks the setting, the session and the linked handle itself", () => {
  const skip = /const SKIP = \/(.+)\/;/.exec(read("worker/entry.ts"));
  assert.ok(skip);
  for (const p of ["/account/work", "/account/export"]) assert.match(p, new RegExp(skip[1]));
  const page = read("app/account/work/page.tsx");
  assert.match(page, /force-dynamic/);
  assert.match(page, /!workEnabled\(\) \|\| !authEnabled\(\)\) notFound\(\)/);
  assert.ok(page.indexOf('named !== "yes"') > 0 && page.indexOf('named !== "yes"') < page.indexOf("await readWork("));
  assert.match(page, /if \(!me\) redirect\("\/login"\)/);
  assert.match(page, /readWork\(handle, me\.account\.account\)/);
  // The address only turns the pages of the list: it is read once, and not by what decides whose data is read.
  assert.equal(page.match(/await searchParams/g).length, 1);
  assert.match(page, /<WorkView w=\{await readWork\(handle, me\.account\.account\)\} q=\{await searchParams\} \/>/);
});
