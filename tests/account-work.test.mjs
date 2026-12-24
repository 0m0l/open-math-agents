// A signed-in person's own page and export (app/account/work, app/account/export; lib/workcore.ts, lib/work.ts): the wait
// the groups, the reason and time of each line, streaks, places over time, the SQL on a real SQLite, what a missing source does, and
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
    export const getSolvedWhole = async () => { down("ranks"); return T.solved; };`,
  "@/lib/submissions": `const T = globalThis.__work;
    export const getPrList = async () => T.down.has("list") ? null : T.list;
    export const submissionsOf = async (h) => { T.calls.push(["subs", h]); return { items: T.items, ledgerAvailable: true }; };`,
  "@/lib/pendingprs": "export const PENDING_KEY = 'pending:v1', pendingKv = () => ({});",
  "@/lib/pending-snapshot": "export const PRS_KEY = 'pending:prs:v1', OTHERS_KEY = 'pending:others:v1'; export const readSnapshot = async (kv, key, f) => { globalThis.__work.calls.push(['desk list', key, f]); return { at: '', items: globalThis.__work.deskItems ?? [] }; };",
  "@/lib/tokenenv": "export const publicTokens = () => ({});",
  "@/lib/outcome": "export const statementUnderReview = (id) => id === 'flagged';",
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
test("the wait is place / pace, as a range", () => {
  const w = C.waitOf(500, 500, true);
  assert.deepEqual(w, { lo: 30, hi: 180, perHour: 500 });
  const listed = "2026-12-23T08:05:40Z", at = Date.parse("2026-12-23T08:30:00Z"), text = (...a) => C.waitText(C.waitOf(...a, true), listed, at);
  assert.equal(text(500, 500), "Verdict up to about 3 hours after 08:05 UTC");
  assert.equal(text(81, 563), "Verdict up to about 25 min after 08:05 UTC");
  assert.equal(text(1000, 500), "Verdict about 1 to 6 hours after 08:05 UTC");
  assert.equal(text(5000, 500), "Verdict about 5 to 30 hours after 08:05 UTC");
  // The list is 25 minutes old and the range was 1 to 5 minutes: it is not given as if it began now.
  assert.equal(text(1, 563), "Verdict expected by now, from the list of 08:05 UTC");
});
test("an old list or few verdicts: twice as far; no verdict at all: said so", () => {
  assert.deepEqual([C.waitOf(500, 500, false).hi, C.waitOf(5, 5, true).hi, C.waitOf(6, 6, true).hi], [360, 360, 180]);
  for (const [place, pace] of [[undefined, 500], [5, null], [5, NaN], [5, 0]]) assert.equal(C.waitOf(place, pace, true), null);
  assert.match(C.waitText(null, "2026-12-23T08:05:40Z", 0), /No verdict was given in the last hour/);
});

const S = (o) => ({ id: "X", pr: 1, url: "u", at: "2026-12-22T00:00:00Z", state: "sent", ...o });
const ctx = (prs, perHour = 100, o = {}) => ({ now: Date.parse("2026-12-22T12:00:00Z"), list: { at: "2026-12-22T12:00:00Z", queue: { running: 1, queued: 1, perHour }, prs }, fresh: true, recheck: null, facts: null, line: null, hours: null, flagged: () => false, ...o });
test("groups: only those in the published list, a verdict's wait only for a checked, unblocked one, and a time in words for every one", () => {
  const items = [S({ pr: 1, state: "verdict", place: 40 }), S({ pr: 2, state: "verdict", place: 3 }), S({ pr: 3, state: "verdict", place: 9, blocker: "Blocked: PR #1" }),
    S({ pr: 4 }), S({ pr: 5, state: "queued", place: 2 }), S({ pr: 6, state: "review", place: 1 }), S({ pr: 7, state: "rejected", reason: "r" }),
    S({ pr: 8, state: "accepted" }), S({ pr: 9, state: "verdict", place: 1 }), S({ pr: null }), S({ pr: 10, state: "rejected", reason: "lint: already proved: proofs/X.lean is on main, so a step proof under Y adds nothing (Z); take another problem" })];
  const w = C.waitingOf(items, ctx([1, 2, 3, 4, 5, 6, 7, 8, 10].map((pr) => ({ pr, id: `X${pr}`, by: "ann", since: "2026-12-22T09:00:00Z", ...([1, 2, 3].includes(pr) ? { st: "verdict" } : {}) }))));
  assert.deepEqual(w.map((x) => [x.s.pr, x.group, !!x.wait]), [[2, "turn", true], [1, "turn", true], [5, "check", false], [6, "review", false], [3, "blocked", false], [4, "held", false], [7, "fix", false], [10, "close", false]]);
  for (const x of w) assert.ok(x.say.time.length > 5 && (x.say.why.length || ["fix", "close"].includes(x.group)), JSON.stringify(x));
  assert.match(C.GROUPS.close.about, /merged first settles these/);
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
  assert.deepEqual(h.points, { ann: 10, bob: 9 });
  assert.deepEqual(C.rankHistory([], 0), { days: [], people: [], ranks: {}, names: {}, points: {} });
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
    CREATE TABLE sub_receipts(seq INTEGER PRIMARY KEY, path TEXT, handle TEXT, received_at TEXT);
    CREATE INDEX sub_receipts_path ON sub_receipts(path, seq);
    CREATE TABLE main_files(path TEXT PRIMARY KEY, load_gen INTEGER); CREATE TABLE main_sync(k INTEGER PRIMARY KEY, commit_sha TEXT, observed_at TEXT, pending TEXT, load_gen INTEGER);`);
  const add = (seq, handle, state, o = {}) => {
    d.prepare("INSERT OR IGNORE INTO sub_submissions VALUES (?,?,?)").run(`${handle}${seq}`, handle, "2026-12-20T00:00:00Z");
    d.prepare("INSERT INTO sub_queue VALUES (?,?,?,?,?,?,?)").run(seq, `${handle}${seq}`, state, o.credit ?? null, o.reason ?? null, o.landed ?? null, o.updated ?? null);
    d.prepare("INSERT INTO sub_receipts VALUES (?,?,?,?)").run(seq, `proofs/${handle}-${seq}.lean`, handle, "2026-12-20T00:00:00Z");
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
  const add = d.prepare("INSERT INTO sub_queue VALUES (?,?,'landed','ok',NULL,?,NULL)"), sub = d.prepare("INSERT INTO sub_submissions VALUES (?,?,?)"), r = d.prepare("INSERT INTO sub_receipts(seq, path) VALUES (?,?)");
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

test("no desk session, not on the board: the points are whole when the ledger was read whole and gives what the list of all proofs gives", () => {
  const ranks = C.rankHistory([{ handle: "Ann", points: 30, created_at: "2026-12-20T12:00:00Z" }, { handle: "ann", points: 12, created_at: "2026-12-21T12:00:00Z" }], Date.parse("2026-12-22T01:00:00Z"));
  for (const [ledger, p, r, want] of [
    [true, { points: 42 }, ranks, true], [true, { points: 50 }, ranks, true], // (credited since the list was made)
    [true, { points: 49, compensation: [{ points: 7 }] }, ranks, true], [true, { points: 42, compensation: [{ points: 7 }] }, ranks, false],
    [true, { points: 30 }, ranks, false], // one is missing: "—", never the lower sum
    [false, { points: 42 }, ranks, false], [true, null, ranks, false], [true, { points: 42 }, null, false], [true, { points: 42 }, { ...ranks, points: undefined }, false],
    [true, { points: 42 }, C.rankHistory([], 0), false]]) assert.equal(C.wholeByLedger(ledger, p, "ANN", r), want, JSON.stringify([ledger, p]));
});

// --- every proof and its state -----------------------------------------------------------------------------------------
test("one line per proof: credited, merged without points, open, site files; a proof is not listed twice", () => {
  const s = (id, pr, state, o = {}) => ({ ...S({ id, pr, url: `https://github.com/x/y/pull/${pr}`, state, at: "2026-12-21T00:00:00Z" }), ...o });
  const rows = C.proofRows({
    solutions: [{ problem_id: "a", polarity: "disproof", pr_url: "https://github.com/x/y/pull/1", points: 5, held: 2, created_at: "2026-12-22T00:00:00Z" },
      { problem_id: "site", polarity: "proof", pr_url: "https://lefttosolve.com/r/14#proofs/site.lean", points: 3, created_at: "2026-12-21T12:00:00Z" }],
    merged: [s("a", 1, "accepted"), s("st", 2, "accepted", { targets: ["st", "st2"] })], listed: "2026-12-23T08:05:00Z", now: Date.parse("2026-12-23T08:10:00Z"), known: true,
    waiting: C.waitingOf([s("b", 3, "verdict", { place: 60, queueSize: 90 }), s("c", 4, "rejected", { reason: "does not compile" })], ctx([3, 4].map((pr) => ({ pr, id: pr === 3 ? "b" : "c", by: "ann", since: "2026-12-22T09:00:00Z", st: pr === 3 ? "verdict" : "rejected" })), 60)),
    site: { counts: {}, waiting: [{ seq: 7, path: "proofs/d.lean", at: "2026-12-20T00:00:00Z", reason: null }], rejected: [{ seq: 8, path: "proofs/e.lean", at: "2026-12-19T00:00:00Z", decided: "", reason: null }],
      parked: [], landed: [[9, "proofs/f.lean", "owed"], [10, "proofs/a.lean", "ok"], [11, "statements/g.lean", "ok"], [12, "proofs/h.lean", "withheld"], [13, "proofs/i.lean", "refused"], [14, "proofs/site.lean", "ok"]].map(([seq, path, credit]) => ({ seq, path, at: `2026-12-18T00:00:${30 - seq}Z`, reason: null, credit })), cut: false, landedMinutes: [] },
    line: { buckets: [[0, 10]], total: 10 },
  });
  assert.deepEqual(rows.map((r) => [r.id, r.show, r.state]), [["a", "merged", "Disproof merged"], ["site", "merged", "Merged"], ["st", "merged", "Merged"], ["st2", "merged", "Merged"], ["b", "waiting", "In line for a verdict"], ["c", "rejected", "Rejected, still open"],
    ["d", "waiting", "Site file, waiting"], ["e", "rejected", "Site file, rejected"], ["f", "merged", "Merged"], ["a", "merged", "Merged"], ["g", "merged", "Merged"], ["h", "merged", "Merged"], ["i", "merged", "Merged"]]);
  const of = (id) => rows.find((r) => r.id === id);
  assert.equal(of("b").wait, "Verdict up to about 3 hours after 08:05 UTC");
  assert.deepEqual([of("a").points, of("a").held, of("c").note, of("e").note], [5, 2, "does not compile", "No reason recorded"]);
  // Every merged site file is there, with what became of its credit; the credited one (site, receipt 14) only once.
  assert.deepEqual(rows.slice(-5).map((r) => [r.url, r.note]), [["/r/9", "Credit on its way"], ["/r/10", "No points recorded for it"], ["/r/11", "Statement. No points of its own"], ["/r/12", "Credit withheld: no points"], ["/r/13", "Credit refused: no points"]]);
  assert.equal(C.creditNote({ path: "proofs/x.lean", credit: "ok" }, false), "Its points could not be read just now");
  assert.equal(of("d").wait, null); // (made without what the lines are made from: exportOf and the page give it)
  assert.equal(new Set(rows.map((r) => r.key)).size, rows.length);
});
test("an open physics, biology or CS result is listed as waiting, once, with its pull request", () => {
  const base = { solutions: [{ problem_id: "p", polarity: "proof", pr_url: "https://github.com/x/y/pull/5", points: 1, created_at: "2026-12-22T00:00:00Z" }],
    merged: [], waiting: [], site: null, line: null, listed: "", now: 0, known: true };
  const open = [
    { pr: 333103, title: "Physics proof: monostable-homogeneous-simplex-dimension-nine", since: "2026-12-21T19:21:06Z", url: "https://github.com/x/y/pull/333103" },
    { pr: 333047, title: "Physics result: monostable-homogeneous-simplex-dimension-nine", since: "2026-12-21T18:38:40Z", url: "https://github.com/x/y/pull/333047" },
    { pr: 5, title: "CS result: p", since: "2026-12-20T00:00:00Z", url: "https://github.com/x/y/pull/5" },
    { pr: 7, title: "Problem proposal: a new conjecture", since: "2026-12-23T00:00:00Z", url: "https://github.com/x/y/pull/7" },
    { pr: 8, title: "[batch] 2 files: a, b", since: "2026-12-23T00:00:00Z", url: "https://github.com/x/y/pull/8" },
  ];
  const rows = C.proofRows({ ...base, open });
  assert.deepEqual(rows.map((r) => [r.id, r.show, r.when, r.state, r.pr, r.url]), [
    ["p", "merged", "Merged", "Merged", 5, "https://github.com/x/y/pull/5"],
    ["monostable-homogeneous-simplex-dimension-nine", "waiting", "Opened", "Physics proof, open, awaiting review", 333103, "https://github.com/x/y/pull/333103"],
    ["monostable-homogeneous-simplex-dimension-nine", "waiting", "Opened", "Physics result, open, awaiting review", 333047, "https://github.com/x/y/pull/333047"],
  ]);
  assert.equal(new Set(rows.map((r) => r.key)).size, rows.length);
  assert.equal(C.proofRows(base).length, 1);
});
test("pages of the list: anything odd in the address is the first page of all", () => {
  const rows = Array.from({ length: 120 }, (_, i) => ({ key: String(i), show: i % 2 ? "merged" : "waiting" }));
  assert.deepEqual([C.proofPage(rows, "merged", "2")].map((p) => [p.show, p.page, p.pages, p.total, p.rows.length]), [["merged", 2, 2, 60, 10]]);
  for (const [show, page] of [["constructor", "1"], [["merged"], ["2"]], [undefined, "-1"], ["all", "0"], ["all", "x"]]) assert.deepEqual([C.proofPage(rows, show, page)].map((p) => [p.show, p.page]), [["all", 1]]);
  assert.equal(C.proofPage(rows, "all", "999").page, 3);
  assert.equal(C.proofPage([], "all", "1").pages, 1);
});

// --- the reason and the time of each line (lib/waitcore.ts) ------------------------------------------------------------
const K = await import("../lib/waitcore.ts");
const RAW = "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/.github/", H40 = "a".repeat(40);
/** The files of main that steer the re-checks. No other address may be asked from here. */
const FILES = { "batch-check-round": "120\n", "batch-check-first.tsv": `# comment\n9\t${H40}\n7\t${H40}\n`, "batch-check-large.tsv": `5\t${H40}\t0\t1798012800\t2209\n`, "batch-check-heavy.tsv": `6\t${H40}\t2\t1798012800\t300\n` };
globalThis.fetch = async (u) => { T.calls.push(["raw", String(u)]); if (T.down.has("raw")) return new Response("", { status: 429 }); const f = FILES[String(u).slice(RAW.length)]; if (!String(u).startsWith(RAW) || f === undefined) throw new Error(`asked ${u}`); return new Response(f); };
const files = (round = "120\n") => K.roundFiles(round, FILES["batch-check-first.tsv"], FILES["batch-check-large.tsv"], FILES["batch-check-heavy.tsv"]);
const P = (pr, o = {}) => ({ pr, id: `x${pr}`, by: "ann", since: "2026-12-20T00:00:00Z", ...o });
/** The line of one of these pull requests. open: the numbers of every open one, listed or not. */
const say = (pr, prs, { round = "120\n", main = [], sure = true, receipts = [], state = "sent", blocker, open = [], passed = [], ...o } = {}) => {
  const recheck = K.recheckOf({ prs, open: [...prs.map((p) => p.pr), ...open] }, files(round), new Set(passed), new Set(main));
  const c = ctx(prs, 100, { now: Date.parse("2026-12-23T12:00:00Z"), recheck, facts: K.factsOf({ onMain: main, sure, receipts }), ...o });
  const p = prs.find((x) => x.pr === pr), x = K.saysPr({ id: p.id, pr, url: "", at: p.since, state, blocker }, c);
  return { ...x, text: K.plain(x.why), links: x.why.filter((b) => typeof b !== "string").map((b) => b.href) };
};
test("spans: one unit, whole numbers, never closer than the range is", () => {
  const t = (lo, hi) => K.spanText({ lo, hi });
  assert.deepEqual([t(1, 5), t(22, 60), t(20, 200), t(240, 540), t(300, 4320), t(2600, 4320), t(4200, 4320)], ["up to about 5 min", "about 20 to 60 min", "up to about 4 hours", "about 4 to 9 hours", "up to about 3 days", "about 2 to 3 days", "about 3 days"]);
});
const CLEAN = ", if GitHub shows no conflict on it";
test("the re-check line: the listed ones first, then the oldest; not those answered, set aside, on main or already taken by the merger", () => {
  const prs = [P(1), P(2, { st: "rejected" }), P(3), P(4), P(5), P(6), P(7), P(8), P(9), P(10, { st: "checking" })];
  const r = K.recheckOf({ prs, open: [1, 3, 4, 5, 6, 7, 8, 9, 10] }, files(), new Set([4, 2]), new Set(["proofs/x3.lean"]));
  assert.deepEqual([r.order, r.unseen, r.passed], [[9, 7, 1, 8], [0, 0, 0, 0], [4]]);
  assert.deepEqual(r.aside.map((a) => [a.pr, a.memory]), [[5, false], [6, true]]);
  assert.throws(() => K.roundFiles("404: Not Found", "", "", ""));
  assert.equal(K.roundFiles("0\n# paused", "", "", "").round, 0);
});
test("review, point 4: those the list only counts ([batch]) stand in the line too, and every one set aside", () => {
  // 0 and 11 to 13 are open and not in the list; 9 and 7 are listed first in the file; 13 is after 8's number.
  const r = K.recheckOf({ prs: [P(1), P(7), P(9), P(12)], open: [0, 1, 7, 9, 11, 12, 13] }, files(), new Set(), new Set());
  assert.deepEqual([r.order, r.unseen], [[9, 7, 1, 12], [0, 0, 1, 2]]);
  // An older list has no such numbers: no place and no date is made up.
  const old = K.recheckOf({ prs: [P(1)] }, files(), new Set(), new Set());
  assert.equal(old.unseen, null);
  assert.equal(say(1, [P(1)], { recheck: old }).time, "No date is known");
  const many = say(3000, [P(3000)], { open: Array.from({ length: 2000 }, (_, i) => 100 + i) });
  assert.match(many.text, /About 400 to 1,200 are checked before it\./);
  assert.equal(many.time, `About 3 to 24 hours${CLEAN}`);
  // 473rd of those set aside, though the list shows only this one: 4 an hour at 120 an hour.
  const large = Array.from({ length: 493 }, (_, i) => `${i === 472 ? 335767 : i < 472 ? 1000 + i : 400000 + i}\t${H40}\t0\t1798012800\t2209`).join("\n");
  const far = K.recheckOf({ prs: [P(335767)], open: [335767] }, K.roundFiles("120", "", large, ""), new Set(), new Set());
  assert.equal(say(335767, [P(335767)], { recheck: far }).time, `Next try about 30 Dec to 5 Jan${CLEAN}`);
});
test("a check to run again: a time that follows the number an hour, and paused at 0", () => {
  const prs = Array.from({ length: 4801 }, (_, i) => P(1001 + i)), last = (round) => say(5801, prs, { round });
  assert.match(last("120").text, /About 3,100 to 4,800 are checked before it/);
  assert.equal(last("120").time, `About 1 to 3 days${CLEAN}`);
  assert.equal(last("60").time, `About 2 to 6 days${CLEAN}`);
  assert.equal(last("0").time, `Re-checks are paused. Once they run again: about 1 to 3 days${CLEAN}`);
  assert.equal(last("0").range, null);
  assert.equal(say(1001, prs).time, `Up to about 24 hours${CLEAN}`);
  assert.match(say(5801, prs, { recheck: null }).time, /could not be read just now/);
});
test("review, point 3: one the merger already took is promised nothing, set aside or not", () => {
  for (const pr of [5, 20]) {
    const x = say(pr, [P(pr)], { passed: [pr] });
    assert.match(x.text, /^The merger already took this version, and neither merged nor refused it\. Its last comment on PR #\d+ says what is missing/);
    assert.equal(x.time, "No date is known");
    assert.doesNotMatch(x.text, /again|Nothing for you/);
  }
  // Behind one of these there is no date either.
  assert.equal(say(20, [P(12, { id: "same" }), P(20, { id: "same" })], { passed: [12] }).time, "After PR #12: no date is known");
});
test("review, point 5: every re-check says what a conflict means, and a bare title may be a statement", () => {
  const x = say(20, [P(20)]);
  assert.match(x.text, /With a conflict on GitHub it is not checked: update it from main\./);
  assert.ok(x.time.endsWith(CLEAN));
  assert.doesNotMatch(x.text, /Nothing for you/);
  assert.ok(say(5, [P(5)]).time.endsWith(CLEAN));
  const main = ["statements/x20.lean"];
  assert.match(say(20, [P(20)], { main }).text, /If it adds the statement, that is on main already/);
  assert.doesNotMatch(say(20, [P(20, { kind: "proof" })], { main }).text, /If it adds the statement/);
  assert.deepEqual(C.factPaths([P(20)]).main, ["proofs/x20.lean", "statements/x20.lean"]);
});
test("review, point 6: open far longer than the range: late, and no time", () => {
  const v = (since) => [P(20, { st: "verdict", since })], at = (since) => say(20, v(since), { state: "verdict" });
  assert.equal(at("2026-12-22T11:00:00Z").time, "Up to about 5 min");
  const slow = at("2026-12-21T14:00:00Z");
  assert.deepEqual([slow.time, slow.range], ["Late: open for 22 hours, so no time is given", null]);
  assert.match(say(30, [P(20, { id: "same", st: "verdict" }), P(30, { id: "same" })]).time, /^After PR #20: late: open for 2 days/);
  assert.match(say(20, [P(20, { st: "checking" })], { state: "checking" }).time, /^Late: /);
  // The list on the page and the file say the same.
  const w = C.waitingOf([S({ pr: 20, id: "x20", state: "verdict", place: 1 })], ctx(v("2026-12-20T00:00:00Z")))[0];
  assert.deepEqual([w.group, w.wait], ["turn", null]);
});
test("review, point 2: nobody is told to close, and an earlier filer is told to leave it open", () => {
  for (const f of ["lib/waitcore.ts", "lib/workcore.ts", "components/WorkView.tsx"]) assert.doesNotMatch(read(f), /(can|please|Nothing to fix:|or) close (it|this)|Close them/i, f);
  for (const main of [["proofs/x20.lean"], ["reductions/x20.R1.lean"], ["proofs/x20.lean", "z"]]) {
    const id = main[0].slice(main[0].indexOf("/") + 1, -5), x = say(20, [P(20, { id })], { main });
    assert.match(x.text, /If yours was opened before that one was merged, leave it open\./);
    assert.match(x.time, /^No merge is expected/);
  }
  assert.match(C.GROUPS.close.about, /leave it open/);
  // Refused with no reason kept, and its file on main (as #180962): the same words, not "push a fix".
  const list = [P(20, { st: "rejected" }), P(21, { st: "rejected" })], c = ctx(list, 100, { facts: K.factsOf({ onMain: ["proofs/x20.lean"], sure: true, receipts: [] }) });
  const [a, b] = C.waitingOf(list.map((p) => S({ pr: p.pr, id: p.id, state: "rejected" })), c).sort((p, q) => p.s.pr - q.s.pr);
  assert.deepEqual([a.group, b.group], ["close", "fix"]);
  assert.match(K.plain(a.say.why), /leave it open/);
  assert.match(K.plain(b.say.why), /comment on PR #21 says why/);
});
test("review, points 7 and 8: what is not listed is said, on the page and in the file; one is singular", () => {
  const view = read("components/WorkView.tsx");
  assert.match(C.UNLISTED, /Only pull requests whose title is a problem id are listed.*\[batch\].*not shown here/);
  assert.match(view, /<p className="sub" \{\.\.\.fit\(UNLISTED, ABOUT\)\} \/>/);
  assert.doesNotMatch(view, /No open pull request of yours/);
  assert.match(read("lib/workcore.ts"), /openPullRequestsNote: UNLISTED/);
  assert.match(view, /list\.queue\.perHour === 1 \? "your place divided by the \{n\} verdict of/);
  assert.match(view, /aside\.length === 1 \? "\{n\} pull request is set aside/);
});
test("set aside for memory: said so, with the day of its next try", () => {
  for (const [pr, why] of [[5, /its file \(2,209 lines\) is too long for the memory of our machines/], [6, /its check ran out of memory/]]) {
    const x = say(pr, [P(5), P(6)]);
    assert.match(x.text, why);
    assert.match(x.text, /says nothing about your proof/);
    assert.equal(x.time, `Next try about 30 Dec to 31 Dec${CLEAN}`);
    assert.match(say(pr, [P(5), P(6)], { round: "0" }).time, /^Not before 30 Dec, and re-checks are paused now$/);
  }
});
test("an older pull request for the same file: linked, with its own time; a refused one does not count", () => {
  const x = say(20, [P(12, { id: "same", kind: "proof" }), P(20, { id: "Same", kind: "proof" })]);
  assert.match(x.text, /^PR #12 has the same file and was opened first.* If it is merged, yours is taken only if/);
  assert.deepEqual(x.links, ["https://github.com/lefttosolve2/open-math-agents/pull/12"]);
  assert.equal(x.time, `After PR #12: up to about 24 hours${CLEAN}`);
  // (two bare titles: a proof and a statement look the same)
  assert.match(say(20, [P(12, { id: "same" }), P(20, { id: "same" })]).text, /^PR #12 is for the same problem.* If the same file is merged/);
  assert.match(say(20, [P(12, { id: "same", st: "rejected" }), P(20, { id: "same" })]).text, /^The list has no result for it/);
});
test("proved meanwhile, a missing prerequisite, a flagged statement, a file sent through the site", () => {
  const step = P(20, { id: "p.R1.H2.R3.H1" });
  assert.deepEqual(K.above("p.R1.H2.R3.H1"), ["proofs/p.R1.H2.lean", "proofs/p.lean"]);
  assert.match(say(20, [step], { main: ["proofs/p.lean"] }).text, /^p is proved on main/);
  assert.match(say(20, [step], { main: ["proofs/p.R1.H2.R3.H1.lean"] }).text, /at least 5% shorter/);
  assert.match(say(20, [step]).text, /needs reductions\/p\.R1\.H2\.R3\.lean on main first, and nobody has sent/);
  // A copy of main that is old says nothing of what is not there.
  assert.match(say(20, [step], { sure: false }).text, /run again in turn/);
  const dep = say(20, [step], { receipts: [{ path: "reductions/p.R1.H2.R3.lean", seq: 40, at: "2026-12-19T00:00:00Z", own: false }] });
  assert.deepEqual(dep.links, ["/r/40"]);
  const b = say(20, [P(12, { id: "p.R1", st: "verdict" }), step], { blocker: "Blocked: reduction PR #12 is not merged yet" });
  assert.match(b.text, /^It needs the reduction of PR #12 on main first/);
  assert.match(b.time, /^After PR #12: /);
  assert.match(say(20, [P(20, { id: "flagged" })], { flagged: (id) => id === "flagged" }).text, /is flagged/);
  const twin = [{ path: "proofs/x20.lean", seq: 41, at: "2026-12-19T00:00:00Z", own: true }], late = [{ ...twin[0], at: "2026-12-21T00:00:00Z" }];
  assert.match(say(20, [P(20)], { receipts: twin }).text, /sent by you through the site before/);
  assert.match(say(20, [P(20)], { receipts: late }).text, /run again in turn/);
});
test("a pull request opened a moment ago is not called a fault", () => {
  assert.match(say(20, [P(20, { since: "2026-12-22T11:00:00Z" })]).text, /^Just opened: no word of its check yet/);
  assert.match(say(20, [P(20, { since: "2026-12-22T11:00:00Z" })]).time, /^When its check ends\. If we have to run it: up to about 24 hours/);
});
test("site files: a range from the files decided an hour, and the reason in plain words", () => {
  const line = { buckets: [[0, 500], [1, 23500]], total: 24000 }, hours = Array.from({ length: 24 }, (_, i) => ({ hour: `h${i}`, landed: 100, rejected: i % 2 ? 100 : 300 }));
  const c = ctx([P(12)], 100, { line, hours, recheck: K.recheckOf({ prs: [P(12)], open: [12] }, files(), new Set(), new Set()), flagged: () => false });
  const f = (reason, o = {}) => { const x = K.saysFile({ seq: 1, path: "proofs/a.lean", at: "", reason, ...o }, c); return [K.plain(x.why), x.time]; };
  assert.deepEqual(f(null), ["In line for its check, then its merge.", "About 1 to 4 days"]);
  assert.deepEqual(f(null, { busy: true })[1], "Up to about 1 hour, or it goes back in line");
  assert.match(f("an earlier open pull request from another author (#12) is waiting with this problem: it goes first").join("|"), /^PR #12 has the same file or problem.*\|After PR #12: /);
  assert.match(f("an earlier open batch from another author (#99) has this file: it goes first")[1], /^After PR #99: no date is known$/);
  assert.match(f("its prerequisite reductions/p.R1.H1.R1.lean is not on main yet: tried again once it is")[0], /^It needs reductions\/p\.R1\.H1\.R1 on main first/);
  const by = ctx([P(12, { id: "p.R1.H1.R1" })], 100, { line, hours });
  assert.match(K.plain(K.saysFile({ seq: 1, path: "proofs/a.lean", at: "", reason: "its prerequisite reductions/p.R1.H1.R1.lean is not on main yet: tried again once it is" }, by).why), /^It needs reductions\/p\.R1\.H1\.R1 on main first \(PR #12\)/);
  assert.match(f("its reductions/p.R1.lean waits")[0], /^It needs reductions\/p\.R1 on main first/);
  assert.match(f("accept lane: rejected: lint: a step needs its reduction merged first: wait for reductions/p.R1.lean on main before filing proofs/p.R1.H1")[0], /^It needs reductions\/p\.R1 on main first/);
  assert.match(f("accept lane: rejected: does not compile")[0], /^A first check refused it \(does not compile\)/);
  assert.match(f("accept lane: shadow: not credited at acceptance (x)")[0], /accepted it/);
  assert.match(f("not checked in this run: tried again")[0], /ended on our side.*Nothing for you to do/);
  assert.match(f("its statement is flagged in review")[1], /^When that review ends/);
  // Nothing decided in 24 hours, or the counts unreadable: no number is made up.
  assert.equal(K.siteRange(line, hours.map((h) => ({ ...h, landed: 0, rejected: 0 })), 1), null);
  assert.equal(K.siteRange(null, hours, 1), null);
});
test("the facts of one person's pull requests: by key and index, on a real SQLite", () => {
  const d = site();
  d.exec("INSERT INTO main_files VALUES ('proofs/a.lean', 2), ('proofs/b.lean', NULL), ('proofs/c.lean', 1), ('proofs/d.lean', 3); INSERT INTO main_sync VALUES (1, 'c', '2026-12-23T12:00:00Z', NULL, 2)");
  // Point 1 of the review: b left main, c is of an older load, d of one still going on: none of them is on main.
  const asked = '["proofs/a.lean","proofs/b.lean","proofs/c.lean","proofs/d.lean"]';
  assert.deepEqual(d.prepare(W.ON_MAIN_SQL).all(asked).map((r) => r.path), ["proofs/a.lean"]);
  const args = [asked, '["proofs/Ann-1.lean","proofs/ann-503.lean","proofs/bob-2.lean"]', "ann"];
  const f = W.factsFrom(d.prepare(W.FACTS_SQL).all(...args, "2026-12-23T11:40:00Z"));
  assert.deepEqual([f.onMain, f.sure, f.receipts.map((r) => [r.seq, r.own])], [["proofs/a.lean"], true, [[1, true], [2, false]]]);
  assert.equal(W.factsFrom(d.prepare(W.FACTS_SQL).all(...args, "2026-12-23T12:40:00Z")).sure, false);
  const plan = d.prepare(`EXPLAIN QUERY PLAN ${W.FACTS_SQL}`).all(...args, "").map((r) => r.detail).join("\n");
  assert.match(plan, /SEARCH main_files USING (COVERING )?INDEX/);
  assert.match(plan, /SEARCH r USING INDEX sub_receipts_path/);
  assert.match(plan, /SEARCH q USING INTEGER PRIMARY KEY/);
  assert.doesNotMatch(plan, /SCAN (main_files|r|q|sub_)/);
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
T.list = { at: now, queue: { running: 1, queued: 1, perHour: 60 }, prs: [{ pr: 1, id: "X", by: "ann", since: now, st: "verdict" }, { pr: 2, id: "Y", by: "ann", since: now }] };
T.items = [S({ state: "verdict", place: 60, queueSize: 90 })];
/** The count of tries as the database keeps it (038 oma_auth_pw_take; tests/test_password_sql.sh runs the real one): a refused try is not counted. */
const tries = () => { const n = new Map(); return (limits) => { const l = limits[0], c = n.get(l.k) ?? 0; if (c >= l.max) return 60; n.set(l.k, c + 1); return 0; }; };
const linked = { account: "a", identities: [{ provider: "github", handle: "ann", name: null, verified_at: now }] };
const get = (q = "", c = jar) => GET(new Request(`https://lefttosolve.com/account/export${q}`, { headers: c ? { cookie: c } : {} }));
const reset = (session = linked) => { T.calls = []; T.down = new Set(); T.session = session; T.board = null; T.kv = null; T.colo = null; T.take = tries(); W.namePause.until = 0; W.rawPause.until = 0; T.desk = DESK(); T.bio = { prepare: bio(Date.now()).bind }; site(); };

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
  assert.match(x.siteFiles.waiting[0].why, /^In line|checking server/);
  assert.equal(x.siteFiles.counts.waiting, 2);
  assert.doesNotMatch(JSON.stringify([x, T.calls]), /bob/);
  // Nothing about one person goes into the shared cache from here.
  assert.deepEqual(T.calls.filter((c) => c[0] === "cache").map((c) => c[1]).sort(), ["work-ranks:v2", "work-recheck:v1", "work-round-files:v1", "work-site-hours:v1", "work-site-line:v1"]);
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
test("the export has what the account follows, once following is on (tests/follow.test.mjs)", async () => {
  reset();
  assert.ok(!("following" in await (await get()).json()));
  process.env.ACCOUNT_FOLLOW = "1";
  const desk = T.desk;
  try {
    T.desk = { ...desk, since: null, items: [{ kind: "person", target: "bigname", shown: "BigName", at: now }] };
    let x = await (await get()).json();
    assert.deepEqual([x.following, x.missing], [[{ kind: "person", id: "BigName", since: now }], []]);
    assert.ok(/^[0-9a-f]{64}$/.test(T.calls.find((c) => c[0] === "follow_list")[1].session));
    T.desk = desk; // (an answer without a list: not read)
    x = await (await get()).json();
    assert.deepEqual([x.following, x.missing], [null, ["following"]]);
    assert.doesNotMatch(await (await get("?format=csv")).text(), /BigName|following/);
  } finally { delete process.env.ACCOUNT_FOLLOW; T.desk = desk; }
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
  globalThis.fetch = async (u, init) => { if (String(u).startsWith(RAW)) return real(u); asked.push([String(u), init]); return answer(); };
  console.error = () => {};
  try { return await run(asked); } finally { globalThis.fetch = real; console.error = error; }
}
test("GitHub refuses the files of the re-checks: asked once, then not again for 5 minutes", async () => {
  const error = console.error; console.error = () => {};
  try {
    reset(); T.down.add("raw");
    for (let i = 0; i < 3; i++) await get();
    assert.equal(T.calls.filter((c) => c[0] === "raw").length, 4);
  } finally { console.error = error; reset(); }
});
test("the header's hint: yes or nothing, readable by the page, as long as a login, cleared at logout", async () => {
  const L = await import("../lib/loginhint.ts"), { SESSION_TTL_S } = await import("../lib/authcore.ts");
  assert.equal(L.HINT_TTL_S, SESSION_TTL_S);
  assert.equal(L.hintCookie(true), "lts_in=1; Path=/; Max-Age=604800; Secure; SameSite=Lax");
  assert.equal(L.hintCookie(false), "lts_in=; Path=/; Max-Age=0; Secure; SameSite=Lax");
  const shown = (cookie) => { let on = false; new Function("document", L.HINT_SCRIPT)({ cookie, documentElement: { setAttribute: (k) => { on = k === "data-in"; } } }); return on; };
  assert.deepEqual(["lts_in=1", "a=b; lts_in=1; c=d", "", "lts_in=", "xlts_in=1", "lts_in=12"].map(shown), [true, true, false, false, false, false]);
  assert.match(read("app/api/auth/logout/route.ts"), /\[clearCookie\(SESSION_COOKIE\), hintCookie\(false\)\]/);
  // The hint decides what the header shows and nothing else: no server file reads it.
  for (const f of ["lib/auth.ts", "lib/work.ts", "app/account/page.tsx", "app/account/settings/page.tsx", "app/account/work/page.tsx", "app/account/export/route.ts", "worker/entry.ts"]) assert.doesNotMatch(read(f), /lts_in|HINT_COOKIE/);
  assert.match(read("components/Nav.tsx"), /href="\/login" className="cta nav-out">Log in<.*\n.*href=\{mine\} className="cta nav-in">My page</);
});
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
  assert.equal(store.size, 4);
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
    for (const [down, missing, still] of [["list", ["list", "recheck"], "proofs"], ["raw", ["recheck"], "openPullRequests"], ["d1", ["mine", "line", "hours", "recheck", "facts", "tokens"], "proofs"], ["profile", ["profile"], "openPullRequests"], ["ranks", ["ranks"], "proofs"], ["desk", ["desk"], "proofs"], ["bio", ["bio"], "proofs"]]) {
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
  assert.match(page, /if \(!authEnabled\(\)\) notFound\(\)/);
  assert.match(page, /work = workEnabled\(\)/);
  assert.match(page, /\{!work \? null : handle\s+\? <Otherwise/); // (off: the settings only)
  assert.ok(page.indexOf('named !== "yes"') > 0 && page.indexOf('named !== "yes"') < page.indexOf("await readWork("));
  assert.match(page, /if \(!me\) redirect\(unread \? "\/login\?error=unread" : "\/login"\)/);
  assert.match(page, /<Soon handle=\{handle\} account=\{me\.account\} /);
  // The address only turns the pages of the list: it is read once, and not by what decides whose data is read.
  assert.equal(page.match(/await searchParams/g).length, 1);
  assert.match(page, /<WorkView w=\{await readWork\(handle, account\.account\)\} q=\{await query\} \/>/);
});
