// Following a problem or a person (lib/followcore.ts, lib/follow.ts, lib/follownews.ts, app/api/account/follow): what is new and since
// when, what may be followed, the SQL on a real SQLite, and that the route believes only the signed session of the same site. The
// database's answer is a stub, the cookie and the route are the real ones. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/follow.test.mjs   (Node 22.15+)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";
import test from "node:test";
import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import ts from "typescript";

const T = globalThis.__follow = { calls: [], answer: () => null, solved: [], prs: [], steps: [{ reduction: "Y.R1", parent: "Y", created_at: "2026-12-01T00:00:00Z", reduction_by: "Dan" }], db: null };
const read = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = { get SUBMISSIONS() { return globalThis.__follow.db; } };",
  "@/lib/db": `const T = globalThis.__follow;
    export const deskOnline = true;
    export const deskCall = async (fn, a) => T.answer(fn, a);
    export const deskAside = async (fn, a) => { T.calls.push([fn, a]); const r = T.answer(fn, a); if (r instanceof Error) throw r; return r; };
    export const getSolvedWhere = async (keep) => T.solved && T.solved.filter((s) => keep(s.problem_id, s.handle));
    export const getStepsNearOrNull = async () => T.steps;`,
  // hooks without a page: one component, drawn again by hand (the test of the button)
  "follow:hooks": `const T = globalThis.__follow;
    export const useState = (v) => { const h = T.hooks, i = h.i++; if (!(i in h.kept)) h.kept[i] = v; return [h.kept[i], (x) => { h.kept[i] = typeof x === "function" ? x(h.kept[i]) : x; }]; };
    export const useRef = (v) => useState({ current: v })[0];
    export const useEffect = (f, on) => { const [o, set] = useState({ on: null }); if (JSON.stringify(o.on) !== JSON.stringify(on)) { o.end?.(); o.on = on; o.end = f(); } };`,
  "@/components/Link": "export default (p) => p.children;",
  "@/lib/catalog": "const P = { 'mo-1': { title: 'A $x^2$ problem' }, X: { title: 'X' } }; export const getProblem = (id) => P[id]; export const settledEntry = () => null; export const resolveId = (id) => (id === 'old-1' ? 'mo-1' : null);",
  "@/lib/followdomain": "const P = { 'bb84-x': { title: 'A physics problem', results: [{ by: ['Ann'], pr: 5, date: '2026-12-21', outcome: 'certified' }] } }; export const domainProblem = (id) => P[id] ?? null;",
  "@/lib/submissions": "export const getPrList = async () => globalThis.__follow.prs && { prs: globalThis.__follow.prs };",
};
registerHooks({
  resolve(s, c, next) {
    if (s === "react" && c.parentURL?.endsWith("/FollowButton.tsx")) s = "follow:hooks";
    if (s in STUBS) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    return next(s.startsWith("@/") ? new URL(`../${s.slice(2)}.ts`, import.meta.url).href : s, c);
  },
  load: (url, c, next) => (url.startsWith("stub:") ? { format: "module", shortCircuit: true, source: STUBS[url.slice(5)] }
    : url.endsWith(".tsx") ? { format: "module", shortCircuit: true, source: ts.transpile(readFileSync(new URL(url), "utf8"), { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022, jsx: ts.JsxEmit.ReactJSX }) }
      : next(url, c)),
});
Object.assign(process.env, { SESSION_SECRET: "test-only-test-only-test-only-test-only-", OAUTH_GITHUB_CLIENT_ID: "x", OAUTH_GITHUB_CLIENT_SECRET: "y", ACCOUNT_FOLLOW: "1" });
const core = await import("../lib/followcore.ts");
const lib = await import("../lib/follownews.ts");
const auth = await import("../lib/authcore.ts");
const route = await import("../app/api/account/follow/route.ts");
const { default: FollowingView } = await import("../components/FollowingView.tsx");
const { default: FollowButton } = await import("../components/FollowButton.tsx");
const { pickRows, nearRows } = await import("../lib/nearrows.ts");

const at = (h) => new Date(Date.parse("2026-12-24T12:00:00Z") + h * 3600_000).toISOString();
const P = (target, h = -100) => ({ kind: "problem", target, shown: target, at: at(h) }), H = (shown, h = -100) => ({ kind: "person", target: shown.toLowerCase(), shown, at: at(h) });
const S = (problem_id, handle, h, more = {}) => ({ problem_id, handle, polarity: "proof", pr_url: "https://github.com/x/y/pull/1", created_at: at(h), ...more });
const none = { solved: [], prs: [], steps: [], receipts: [] };
const run = (list, since, src) => core.followed(list, since, { ...none, ...src }, (id) => `<${id}>`);

test("new: from two and a half hours before the last visit, never before it was followed", () => {
  const src = { solved: [S("a", "Ada", -5), S("b", "Ada", -0.5), S("c", "ada", 1)] };
  const [f] = run([H("Ada")], at(0), src);
  assert.deepEqual(f.news.map((x) => [x.text, x.fresh]), [["Proof accepted: <c>", true], ["Proof accepted: <b>", true], ["Proof accepted: <a>", false]]);
  assert.deepEqual(f.fresh, { accepted: 2 });
  assert.deepEqual([-2.4, -2.6].map((h) => run([H("Ada")], at(0), { solved: [S("a", "Ada", h)] })[0].freshTotal), [1, 0]);
  assert.ok(core.LATE_MS > 7200_000 && /Date\.now\(\) - Date\.parse\(l\.at\) < 7200_000/.test(read("lib/submissions.ts")), "longer than the list of open pull requests may be old");
  assert.equal(run([H("Ada", 0.5)], at(0), src)[0].freshTotal, 1);
  assert.equal(run([H("Ada", -100)], null, src)[0].freshTotal, 3, "first visit: since it was followed");
  assert.equal(run([H("Ada", 2)], null, src)[0].freshTotal, 0, "what was there before is shown, not new");
});

test("a problem: received, refused, reduced, accepted; a file and its credit are one event", () => {
  const [f, other] = run([P("X"), P("mo-1")], at(0), {
    solved: [S("X", "Ada", 5, { polarity: "disproof", pr_url: "https://lefttosolve.com/r/9#proofs/X.lean" }), S("X.R1.H1", "Eve", 6)],
    prs: [{ pr: 1, id: "X", by: "Bob", since: at(1), kind: "proof" }, { pr: 1, id: "X", by: "Bob", since: at(1), kind: "proof", st: "rejected" }, { pr: 2, id: "X", by: "Cy", since: at(2), st: "checking" }, { pr: 3, id: "Y", by: "Cy", since: at(2) }],
    steps: [{ reduction: "X.R1", parent: "X", created_at: at(3), reduction_by: "Dan" }, { reduction: "X.R1", parent: "X", created_at: at(3), reduction_by: "Dan" }, { reduction: "X.R1.H1.R1", parent: "X.R1.H1", created_at: at(3), reduction_by: "Dan" }],
    receipts: [{ path: "proofs/X.lean", seq: 9, handle: "Ada", at: at(4), state: "landed", decided: at(4.5) }, { path: "proofs/X.lean", seq: 10, handle: "Flo", at: at(-9), state: "rejected", decided: at(4.2) },
      { path: "statements/X.lean", seq: 11, handle: "Gil", at: at(0.5), state: "queued", decided: at(0.5) }],
  });
  assert.deepEqual(f.news.map((x) => [x.kind, x.text, x.by, x.href, !!x.sent]), [
    ["accepted", "Disproof accepted", "Ada", "/p/X#result", false], ["refused", "Proof refused", "Flo", "/track?q=r/10", false], ["reduction", "Reduced to 2 smaller steps", "Dan", "/p/X#reductions", false],
    ["received", "Submission received", "Cy", "/track?q=2", false], ["refused", "Proof refused", "Bob", "/track?q=1", true]]);
  assert.equal(f.more, 1);
  assert.equal(core.freshText(f.fresh), "1 accepted, 2 received, 2 refused, 1 reduction");
  assert.equal(other.news.length, 0);
  assert.deepEqual([other, f].sort(core.byNews).map((x) => x.target), ["X", "mo-1"]);
});

test("only the latest are kept, the rest is counted; a source that is missing adds nothing", () => {
  const [f] = run([H("Ada")], at(0), { solved: Array.from({ length: 500 }, (_, i) => S(`p${i}`, "Ada", i / 100 + 0.01)) });
  assert.deepEqual([f.news.length, f.more, f.freshTotal, f.news[0].text], [5, 495, 500, "Proof accepted: <p499>"]);
  assert.deepEqual(core.followed([P("X")], null, { solved: null, prs: null, steps: null, receipts: null }, String)[0].news, []);
});

test("what may be followed: a problem or step of the site, a GitHub name", () => {
  assert.deepEqual(lib.followTarget("problem", "mo-1"), { kind: "problem", shown: "mo-1", target: "mo-1" });
  assert.equal(lib.followTarget("problem", "old-1").target, "mo-1");
  assert.equal(lib.followTarget("problem", "X.R1.H2").target, "X.R1.H2");
  assert.deepEqual(lib.followTarget("problem", "bb84-x"), { kind: "problem", shown: "bb84-x", target: "bb84-x" }); // (a problem of the physics pages)
  assert.deepEqual(lib.followTarget("person", "BigName"), { kind: "person", shown: "BigName", target: "bigname" });
  for (const [k, id] of [["problem", "nope"], ["problem", "a b"], ["problem", ""], ["person", "a/b"], ["problem", "bb84-x.R1.H1"], ["person", "<i>"], ["x", "mo-1"], [null, null], ["problem", ["mo-1"]]]) assert.equal(lib.followTarget(k, id), null);
});

test("the numbers and the kinds are those of the database", () => {
  const sql = read("supabase/migrations/048_account_follow.sql");
  assert.ok(sql.includes(`>= ${core.FOLLOW_MAX} then return json_build_object('error', 'full')`) && sql.includes(`v.added >= ${core.FOLLOW_HOUR} then return json_build_object('error', 'too_fast')`));
  for (const [, e] of sql.matchAll(/json_build_object\('error', '([a-z_]+)'\)/g)) assert.ok(core.isFollowError(e), e);
  for (const t of ["oma_follows", "oma_follow_visits"]) assert.match(sql, new RegExp(`alter table ${t} enable row level security`));
  assert.equal(sql.match(/references oma_accounts\(id\) on delete cascade/g).length, 2);
  assert.ok(!core.isFollowError("toString"));
});

test("the receipts: the latest 5 of each path, through the indexes only", () => {
  const db = new DatabaseSync(":memory:");
  db.exec(`CREATE TABLE sub_receipts (seq INTEGER PRIMARY KEY, received_at TEXT, handle TEXT, path TEXT); CREATE INDEX sub_receipts_path ON sub_receipts (path, seq);
    CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, state TEXT, updated_at TEXT)`);
  for (let i = 1; i <= 40; i++) db.exec(`INSERT INTO sub_receipts VALUES (${i}, 't${i}', 'h', 'proofs/${i % 2 ? "X" : "it''s"}.lean'); INSERT INTO sub_queue VALUES (${i}, 'queued', 'u')`);
  const q = db.prepare(lib.RECEIPTS_SQL), arg = JSON.stringify(["X", "it's", "none"].flatMap(core.pathsOf));
  assert.deepEqual(q.all(arg).map((r) => r.seq).sort((a, b) => a - b), [31, 32, 33, 34, 35, 36, 37, 38, 39, 40]);
  const plan = db.prepare(`EXPLAIN QUERY PLAN ${lib.RECEIPTS_SQL}`).all(arg).map((r) => r.detail);
  assert.ok(!plan.some((d) => /SCAN (r|x|q)\b/.test(d)), plan.join(" | "));
});

test("rows picked from the text are those of the list", () => {
  const list = [["X", "Ada", null, null, 0, "g:1", 1, "t"], ["X.R1", "bob", "a", "m", 0, "g:2", 1, "t", ["Ada", "x"]], ["y\"],[\"z", "Ada", null, null, 0, "g:3", 1, "t"], ["last", "Cy", null, null, 1, "s:4", 2, "t", ["q"]]];
  const text = JSON.stringify({ at: 5, value: list }), t = { at: 5, text };
  assert.deepEqual(pickRows(t, (id, h) => id === "X.R1" || h === "Cy"), [list[1], list[3]]);
  assert.deepEqual(pickRows({ at: 5, text: JSON.stringify({ at: 5, value: list.slice(0, 2) }) }, () => true), list.slice(0, 2));
  assert.equal(pickRows({ at: 5, text: '{"at":5,"value":[]}' }, () => true), null);
  assert.ok(nearRows(t, "X"));
});

const site = "https://lefttosolve.com/api/account/follow";
const { cookie, idHash } = await auth.newSession(process.env.SESSION_SECRET), signed = cookie.split(";")[0];
test("the route: the switch, the same site, the signed session, nothing else", async () => {
  const post = (body, headers = {}) => route.POST(new Request(site, { method: "POST", body: new URLSearchParams(body), headers: { Accept: "application/json", Origin: "https://lefttosolve.com", Cookie: signed, ...headers } }));
  T.answer = (fn, a) => (fn === "follow_set" ? { following: a.on } : { following: true });
  T.calls.length = 0;
  let r = await post({ do: "follow", kind: "person", id: "BigName", session: "f".repeat(64) });
  assert.deepEqual([r.status, await r.json()], [200, { following: true }]);
  assert.match(r.headers.get("cache-control"), /private, no-store/);
  assert.equal(T.calls.length, 1, "one call of the database");
  assert.deepEqual([T.calls[0][0], T.calls[0][1].shown, T.calls[0][1].on], ["follow_set", "BigName", true]);
  assert.equal(T.calls[0][1].session, idHash, "the session of the cookie, not one that the form names");
  T.calls.length = 0;
  for (const [h, status] of [[{ Origin: "https://evil.example" }, 403], [{ Origin: "null" }, 403], [{ Cookie: "" }, 401], [{ Cookie: signed.slice(0, -3) + "abc" }, 401]]) assert.equal((await post({ do: "follow", kind: "problem", id: "mo-1" }, h)).status, status);
  const noOrigin = await route.POST(new Request(site, { method: "POST", body: "do=follow&kind=problem&id=mo-1", headers: { Cookie: signed, "sec-fetch-site": "cross-site" } }));
  assert.equal(noOrigin.headers.get("location"), "https://lefttosolve.com/account/following?error=forbidden#top");
  assert.equal((await post({ do: "follow", kind: "problem", id: "nope" })).status, 400);
  assert.equal((await post({ do: "other", kind: "problem", id: "mo-1" })).status, 400);
  assert.equal((await route.GET(new Request(`${site}?kind=problem&id=mo-1`))).status, 401);
  assert.equal(T.calls.length, 0, "none of them reached the database");
  assert.equal((await post({ do: "stop", kind: "problem", id: "left-the-site" })).status, 200, "one can always stop");
  await post({ do: "stop", kind: "problem", id: "old-1" });
  assert.equal(T.calls.at(-1)[1].shown, "old-1", "under the spelling it was kept with, not today's");
  await post({ do: "follow", kind: "problem", id: "old-1" });
  assert.equal(T.calls.at(-1)[1].shown, "mo-1");
  for (const [e, status] of [["full", 409], ["too_fast", 429], ["not_signed_in", 401], ["an unexpected text", 503]]) { T.answer = () => ({ error: e }); r = await post({ do: "follow", kind: "problem", id: "mo-1" }); assert.equal(r.status, status); assert.ok(!(await r.text()).includes("unexpected")); }
  T.answer = () => new Error("down");
  assert.equal((await post({ do: "follow", kind: "problem", id: "mo-1" })).status, 503);
  process.env.ACCOUNT_FOLLOW = "0";
  assert.equal((await post({ do: "follow", kind: "problem", id: "mo-1" })).status, 404);
  assert.equal((await route.GET(new Request(`${site}?kind=problem&id=mo-1`, { headers: { Cookie: signed } }))).status, 404);
  process.env.ACCOUNT_FOLLOW = "1";
});

test("the page: a visit is recorded only when everything was read", async () => {
  T.answer = (fn) => (fn === "follow_list" ? { since: at(0), items: [P("mo-1"), H("Ada")] } : { ok: true });
  T.db = { prepare: () => ({ bind: () => ({ all: async () => ({ results: [] }) }) }) };
  T.solved = [S("mo-1", "Ada", 1)];
  T.calls.length = 0;
  let p = await lib.readFollowing("s");
  assert.deepEqual([p.missing, p.rows.map((r) => r.freshTotal), T.calls.map((c) => c[0])], [[], [1, 1], ["follow_list", "follow_visit"]]);
  assert.equal(p.rows[1].news[0].text, `Proof accepted: ${lib.followTitle("mo-1")}`);
  T.prs = null; T.calls.length = 0;
  p = await lib.readFollowing("s");
  assert.deepEqual([p.missing, T.calls.map((c) => c[0])], [["open pull requests"], ["follow_list"]]);
  const steps = T.steps;
  T.prs = []; T.steps = null; T.calls.length = 0; // (a failed read of the steps: lib/db.ts getStepsNearOrNull)
  p = await lib.readFollowing("s");
  assert.deepEqual([p.missing, T.calls.map((c) => c[0])], [["reductions"], ["follow_list"]]);
  T.db = null; T.steps = steps;
  assert.deepEqual((await lib.readFollowing("s")).missing, ["files sent through the site"]);
  T.answer = () => new Error("down");
  assert.equal(await lib.readFollowing("s"), null, "an unread list is not an empty one");
});

const visit = (over, list = [P("X"), H("Ada")], src = {}) => renderToStaticMarkup(createElement(FollowingView, { title: lib.followTitle, message: null, page: { since: at(0), rows: run(list, at(0), src), missing: [], ...over } }));
test("the page says \"Nothing new\" only when everything was read", () => {
  assert.match(visit({}), /Nothing new\.<\/span> <span[^>]*>Counted since /);
  const partly = visit({ missing: ["open pull requests"] });
  assert.doesNotMatch(partly, /Nothing new/);
  assert.match(partly, /We could not check everything\.<\/span> <span[^>]*>Counted since /);
  assert.match(partly, /Not read this time:<\/span> <span><span[^>]*>open pull requests<\/span><\/span>\./);
  assert.match(partly, /Nothing in what could be read this time\./);
  assert.match(partly, /No accepted result shown yet\./, "the list of a person was read");
  assert.doesNotMatch(visit({ missing: [core.ACCEPTED_LIST] }), /Nothing new|shown yet/);
  assert.match(visit({ missing: ["reductions"] }, undefined, { solved: [S("X", "Ada", 1)] }), /<b>2 of 2<\/b> with something new\./);
  assert.match(visit({ missing: [] }, []), /You do not follow anything yet/);
  const long = visit({}, [P("X"), P("Y"), H("Ada")]);
  for (const id of ["problem-1", "problem-2", "person-1"]) assert.match(long, new RegExp(`<section id="${id}"[\\s\\S]*?action="/api/account/follow#${id}"`), "stopping leads back to the same place of the list");
  assert.match(read("app/api/account/follow/route.ts"), /\/account\/following\$\{r\.error \? `\?error=\$\{encodeURIComponent\(r\.error\)\}#top`/, "a refusal is said at the top");
  assert.match(renderToStaticMarkup(createElement(FollowingView, { title: String, message: null, page: null })), /Your list cannot be read just now/);
});

test("a pull request received, then refused after the visit: not new, and the page says so", () => {
  const pr = { pr: 1, id: "X", by: "Bob", since: at(-5), kind: "proof" }, list = [P("X")];
  const [f] = run(list, at(0), { prs: [{ ...pr, st: "rejected" }] });
  assert.deepEqual([f.freshTotal, f.news[0].text, f.news[0].sent], [0, "Proof refused", true]);
  const html = visit({}, list, { prs: [{ ...pr, st: "rejected" }] });
  assert.match(html, /One sent before your last visit may not be marked new when it is refused, because the list does not say when that happened\./);
  assert.match(html, />sent<\/span> <span[^>]*>24 Dec</);
});

test("an id is shown as it is, a title without its TeX", () => {
  assert.equal(lib.followTitle("erdos_657.R1.H2"), "erdos_657.R1.H2");
  assert.ok(!lib.followTitle("mo-1").includes("$"));
});

/** The button without a page: `press` as a click, `sent` what it asked, each answered when the test wants. */
function button(props = { kind: "problem", id: "X", name: "X" }) {
  const sent = [], went = [];
  T.hooks = { kept: [], i: 0 };
  Object.assign(globalThis, {
    document: { documentElement: { hasAttribute: () => true } }, location: { assign: (to) => went.push(to) },
    fetch: (url, o) => new Promise((yes, no) => sent.push({ method: o.method ?? "GET", body: String(o.body ?? ""), no, answer: (status, body) => yes(new Response(JSON.stringify(body), { status })) })),
  });
  const draw = (p = props) => { props = p; T.hooks.i = 0; const [, b, say] = FollowButton(p).props.children; return b ? { on: b.props["aria-pressed"], text: b.props.children, busy: b.props.disabled, press: b.props.onClick, say: say.props.children } : { say: say.props.children }; };
  draw();
  return { sent, went, draw, settle: async () => { for (let i = 0; i < 5; i++) await new Promise(setImmediate); return draw(); } };
}
test("the button: pressed before the first answer, it stays pressed", async (t) => {
  const real = globalThis.fetch;
  t.after(() => { globalThis.fetch = real; delete globalThis.document; delete globalThis.location; });
  let b = button();
  void b.draw().press();
  assert.equal(b.draw().busy, true);
  assert.deepEqual(b.sent.map((s) => [s.method, s.body]), [["GET", ""], ["POST", "do=follow&kind=problem&id=X"]]);
  b.sent[1].answer(200, { following: true });
  let s = await b.settle();
  assert.deepEqual([s.on, s.text, s.busy, s.say], [true, "Following", false, ""]);
  b.sent[0].answer(200, { following: false }); // (asked before the press, answered after)
  s = await b.settle();
  assert.deepEqual([s.on, s.text, s.say], [true, "Following", ""]);

  // Without a press, the first answer is shown; an answer about another page never is.
  b = button();
  b.sent[0].answer(200, { following: true });
  assert.equal((await b.settle()).on, true);
  void b.draw().press();
  b.draw({ kind: "problem", id: "mo-1", name: "mo-1" });
  b.sent[2].answer(200, { following: true });
  b.sent[1].answer(200, { following: false });
  s = await b.settle();
  assert.deepEqual([b.sent[1].body, s.on, s.busy], ["do=stop&kind=problem&id=X", true, false]);
});
test("the button: a save that failed says so and changes nothing", async (t) => {
  const real = globalThis.fetch;
  t.after(() => { globalThis.fetch = real; delete globalThis.document; delete globalThis.location; });
  for (const [answer, say] of [[(r) => r.answer(503, { error: "unavailable" }), /^This could not be saved just now\./], [(r) => r.no(new Error("offline")), /^This could not be saved just now\./],
    [(r) => r.answer(502, "<html>"), /^This could not be saved just now\./], [(r) => r.answer(409, { error: "full" }), /^Not saved\. You already follow 200/], [(r) => r.answer(429, { error: "too_fast" }), /^Not saved\. At most 120/]]) {
    const b = button();
    void b.draw().press();
    answer(b.sent[1]);
    let s = await b.settle();
    assert.deepEqual([s.on, s.busy], [false, false]);
    assert.match(s.say, say);
    b.sent[0].no(new Error("offline"));
    s = await b.settle();
    assert.match(s.say, say, "the first question's own failure does not hide it");
  }
  const b = button();
  b.sent[0].answer(503, { error: "unavailable" });
  assert.equal((await b.settle()).say, "Whether you follow this could not be read just now.");
  void b.draw().press();
  b.sent[1].answer(401, { error: "not_signed_in" });
  await b.settle();
  assert.deepEqual(b.went, ["/login?error=not_signed_in"], "the login page says why");
});

test("a problem settled without Lean: its accepted results are its news, new until their day has passed", () => {
  const results = [{ id: "bb84-x", by: "Ann", pr: 5, day: "2026-12-21", outcome: "certified" }];
  const fresh = (since) => run([P("bb84-x")], since, { results })[0].news.map((x) => [x.text, x.by, x.href, x.fresh]);
  assert.deepEqual(fresh("2026-12-21T18:00:00Z"), [["Result accepted (certified)", "Ann", "/p/bb84-x", true]]);
  assert.equal(fresh("2026-12-22T03:00:00Z")[0][3], false);
  assert.equal(lib.followTitle("bb84-x"), "A physics problem");
});

test("after a login asked for by Follow: back to that page, once, in this tab, and only on this site", async (t) => {
  const { goBack, rememberPage, samePage } = await import("../lib/backto.ts"), tick = () => new Promise((r) => setTimeout(r, 5));
  const kept = new Map(), went = [], at = (pathname, search = "") => { globalThis.location = { pathname, search, hash: "", replace: (x) => went.push(x) }; };
  globalThis.sessionStorage = { getItem: (k) => kept.get(k) ?? null, setItem: (k, v) => kept.set(k, v), removeItem: (k) => kept.delete(k) };
  t.after(() => { delete globalThis.location; delete globalThis.sessionStorage; });
  at("/account/work"); goBack(); assert.deepEqual(went, []);
  at("/physics/p/bb84-x"); rememberPage();
  goBack(); at("/login"); goBack(); at("/account/settings", "?error=github"); goBack(); assert.deepEqual(went, [], "only where a login ends, with nothing to say");
  at("/account/work"); let ready; goBack(() => new Promise((r) => { ready = r; })); goBack(); await tick();
  assert.deepEqual(went, [], "not before the browser has what it must have (the account's language)"); ready(); await tick(); assert.deepEqual(went, ["/physics/p/bb84-x"]);
  kept.set("lts-back", JSON.stringify({ to: "/p/Y", at: Date.now() })); goBack(async () => { throw new Error("no answer"); }); await tick(); assert.equal(went.pop(), "/p/Y", "it goes back all the same");
  kept.set("lts-back", JSON.stringify({ to: "/p/X", at: Date.now() - 16 * 60_000 })); goBack(); await tick(); assert.equal(went.length, 1, "too old");
  for (const to of ["//evil.example", "/\\evil.example", "https://evil.example", "javascript:alert(1)", "/login", "/account/work", "/api/x", "", null, 3]) assert.equal(samePage(to), false, String(to));
});

test("public pages hold nothing personal", () => {
  for (const p of ["app/p/[id]/page.tsx", "app/a/[handle]/page.tsx", "components/ProfileView.tsx"]) assert.ok(!/readFollow|followList|readFollowing/.test(read(p)), p);
  assert.match(read("components/FollowButton.tsx"), /if \(!document\.documentElement\.hasAttribute\("data-in"\)\) return;/, "nobody asks without a login");
});

test("a login that could not be read is told apart from no login: nobody is let in on it, and the pages say so", async () => {
  const { sessionFromCookieValue, accountFromCookieValue } = await import("../lib/auth.ts"), { cookie: c } = await auth.newSession(process.env.SESSION_SECRET), cookie = c.split(";")[0].slice(auth.SESSION_COOKIE.length + 1);
  const kept = T.answer;
  try {
    T.answer = () => { throw new Error("down"); };
    assert.deepEqual(await sessionFromCookieValue(cookie), { me: null, unread: true });
    assert.equal(await accountFromCookieValue(cookie), null);
    assert.deepEqual(await sessionFromCookieValue("forged.cookie"), { me: null, unread: false }, "a cookie that is not ours is no login, whatever the database does");
    assert.deepEqual(await sessionFromCookieValue(undefined), { me: null, unread: false });
    T.answer = () => ({ error: "no_session" });
    assert.deepEqual(await sessionFromCookieValue(cookie), { me: null, unread: false });
    T.answer = () => ({ account: "a1", identities: [] });
    const r = await sessionFromCookieValue(cookie);
    assert.deepEqual([r.me.account, r.unread], [{ account: "a1", identities: [] }, false]);
  } finally { T.answer = kept; }
  const login = read("app/login/page.tsx");
  assert.match(login, /unread \? "Temporarily unavailable"[\s\S]*\{unread && <p[^>]*\{\.\.\.tx\(UNREAD\)\}[\s\S]*\{me \|\| unread \? \(\s*<div className="login-providers"><a className="login-btn" href="\/account"/, "not Log in, and no login button");
  assert.match(login, /err === "unread" \? null : err === "not_signed_in" \? me \|\| unread \? LOST : ENDED/, "opened again once it can be read, it says nothing of an outage; a form that was not taken is said");
  for (const p of ["app/account/export", "app/api/account/lang"]) assert.match(read(`${p}/route.ts`), /sessionFromCookies[\s\S]*unread \? [\s\S]*503/, "an outage is no 401");
  assert.match(login, /\{!unread && <SignedIn on=\{Boolean\(me\)\} \/>\}/, "the header keeps what it knew");
  for (const p of ["work", "following"]) assert.match(read(`app/account/${p}/page.tsx`), /if \(!me\) redirect\(unread \? "\/login\?error=unread" : "\/login"\);/);
});
