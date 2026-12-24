// The votes for the next fields (lib/votefields.ts, lib/votecore.ts, lib/vote.ts, app/api/account/votes, components/VoteBoard.tsx): the
// list, the percentages, that the route believes only the signed session of the same site, that no answer says who chose what, and what
// the page shows. The database's answer is a stub, the cookie and the route are the real ones. No network. The SQL: tests/test_vote_sql.sh.
// Run: node --experimental-strip-types --no-warnings --test tests/vote.test.mjs   (Node 22.15+)
import assert from "node:assert/strict";
import { existsSync, readdirSync, readFileSync } from "node:fs";
import { sentences, voteWords } from "../scripts/build_i18n.mjs";
import { registerHooks } from "node:module";
import test from "node:test";
import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import ts from "typescript";

const T = globalThis.__vote = { calls: [], answer: () => null, cached: [] };
const read = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = {};",
  "@/lib/db": "const T = globalThis.__vote; export const deskOnline = true; export const deskCall = async () => null; export const deskAside = async (fn, a) => { T.calls.push([fn, a]); const r = T.answer(fn, a); if (r instanceof Error) throw r; return r; };",
  "@/lib/edgecache": "export const cachedJSON = async (key, ttl, compute, o) => { globalThis.__vote.cached.push([key, ttl, o]); return compute(); };",
};
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    if (s.endsWith(".module.css")) return { url: "stub:css", shortCircuit: true, format: "module" };
    return next(s.startsWith("@/") ? new URL(`../${s.slice(2)}.ts`, import.meta.url).href : s, c);
  },
  load: (url, c, next) => (url === "stub:css" ? { format: "module", shortCircuit: true, source: "export default new Proxy({}, { get: (_, k) => String(k) });" }
    : url.startsWith("stub:") ? { format: "module", shortCircuit: true, source: STUBS[url.slice(5)] }
      : url.endsWith(".tsx") ? { format: "module", shortCircuit: true, source: ts.transpile(readFileSync(new URL(url), "utf8"), { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022, jsx: ts.JsxEmit.ReactJSX }) }
        : next(url, c)),
});
const SECRET = "test-only-test-only-test-only-test-only-";
Object.assign(process.env, { SESSION_SECRET: SECRET, OAUTH_GITHUB_CLIENT_ID: "x", OAUTH_GITHUB_CLIENT_SECRET: "y", NEXT_PUBLIC_VOTE: "1" });
const core = await import("../lib/votecore.ts");
const { VOTE_FIELDS, VOTE_GROUPS, VOTE_IDS } = await import("../lib/votefields.ts");
const lib = await import("../lib/vote.ts");
const auth = await import("../lib/authcore.ts");
const route = await import("../app/api/account/votes/route.ts");
const home = await import("../lib/votehome.ts"), client = await import("../lib/voteclient.ts"), totalsRoute = await import("../app/api/votes/route.ts");
const { default: VoteBoard } = await import("../components/VoteBoard.tsx");

test("the list: 80 to 120 fields, each once, with one short question", () => {
  assert.ok(VOTE_FIELDS.length >= 80 && VOTE_FIELDS.length <= 120);
  for (const k of ["id", "name", "ask"]) assert.equal(new Set(VOTE_FIELDS.map((f) => f[k].toLowerCase())).size, VOTE_FIELDS.length, `each ${k} once`);
  assert.equal(new Set([...VOTE_IDS, ...VOTE_GROUPS.map((g) => g.id)]).size, VOTE_IDS.length + VOTE_GROUPS.length);
  for (const f of VOTE_FIELDS) {
    assert.match(f.id, /^[a-z][a-z0-9-]{1,39}$/, "what the database takes");
    assert.match(f.ask, /^[A-Z][^.!?]{10,64}\?$/, f.ask);
  }
  assert.ok(VOTE_FIELDS.some((f) => f.hard) && VOTE_FIELDS.some((f) => !f.hard));
  assert.equal(new Set(VOTE_FIELDS.slice(0, VOTE_GROUPS.length).map((f) => f.group)).size, VOTE_GROUPS.length, "without votes, one of each group first");
});

test("no field that is already open", () => {
  const open = new Set(["mathematics", "physics", "biology", "chemistry", "computer science"]);
  const add = (path) => { const p = JSON.parse(read(path)); for (const x of Array.isArray(p) ? p : p.problems ?? [p]) if (typeof x.field === "string") open.add(x.field.toLowerCase()); };
  for (const dir of ["physics", "biology"]) for (const f of readdirSync(new URL(`../content/${dir}/problems`, import.meta.url))) if (f.endsWith(".json")) add(`content/${dir}/problems/${f}`);
  for (const f of ["content/chemistry/problems.json", "content/cs/problems.json"]) add(f);
  assert.ok(open.size > 15, `the fields of the sections are read: ${open.size}`);
  assert.deepEqual(VOTE_FIELDS.filter((f) => open.has(f.name.toLowerCase())).map((f) => f.name), []);
});

test("percentages add up to 100, whatever the votes", () => {
  const sum = (r) => r.reduce((a, x) => a + x.tenths, 0);
  assert.deepEqual(core.shares(["a", "b", "c"], { a: 1, b: 1, c: 1 }).map((r) => [r.id, r.tenths, r.rank]), [["a", 334, 1], ["b", 333, 1], ["c", 333, 1]]);
  assert.deepEqual(core.shares(["a", "b", "c", "d"], { c: 7, b: 2, d: 2 }).map((r) => [r.id, r.votes, r.rank]), [["c", 7, 1], ["b", 2, 2], ["d", 2, 2], ["a", 0, 4]]);
  for (let seed = 1; seed < 300; seed++) {
    const votes = Object.fromEntries(VOTE_IDS.map((id, i) => [id, (seed * (i + 3) * 7919) % (seed % 50 + 2)]));
    const r = core.shares(VOTE_IDS, votes), n = Object.values(votes).reduce((a, x) => a + x, 0);
    assert.equal(sum(r), n ? 1000 : 0);
    for (const x of r) assert.ok(!n || Math.abs(x.tenths - (x.votes * 1000) / n) < 1);
    for (let i = 1; i < r.length; i++) assert.ok(r[i - 1].tenths >= r[i].tenths, "never more percent for fewer votes");
  }
  assert.equal(sum(core.shares(VOTE_IDS, {})), 0);
  assert.equal(core.shares(["constructor"], { a: 1 })[0].votes, 0);
});

const cookie = async () => `${auth.SESSION_COOKIE}=${await auth.sign(SECRET, "session", "A".repeat(43))}`;
const post = async (body, headers = {}, signed = true) => {
  T.calls.length = 0;
  const r = await route.POST(new Request("https://lefttosolve.com/api/account/votes", { method: "POST", body: new URLSearchParams(body), headers: { origin: "https://lefttosolve.com", ...(signed ? { cookie: await cookie() } : {}), ...headers } }));
  return [r.status, await r.json(), r];
};

test("the route: this site only, a signed session only, a field of the list only", async () => {
  T.answer = () => ({ votes: ["music"], young: true, account: "secret" });
  const [status, body, r] = await post({ do: "vote", field: "music" });
  assert.deepEqual([status, body], [200, { votes: ["music"], young: true }], "nothing but the two");
  assert.match(r.headers.get("cache-control"), /private, no-store/);
  assert.equal(r.headers.get("vary"), "Cookie");
  const [[fn, args]] = T.calls;
  assert.deepEqual([fn, args.field, args.on, args.known, args.place], ["vote_set", "music", true, VOTE_IDS, null]);
  assert.equal(args.session, await auth.sessionIdHash(SECRET, await auth.sign(SECRET, "session", "A".repeat(43))));
  for (const [want, code, ...a] of [
    [403, "forbidden", { do: "vote", field: "music" }, { origin: "https://evil.example" }],
    [403, "forbidden", { do: "vote", field: "music" }, { origin: "", "sec-fetch-site": "cross-site" }],
    [401, "not_signed_in", { do: "vote", field: "music" }, {}, false],
    [401, "not_signed_in", { do: "vote", field: "music" }, { cookie: `${auth.SESSION_COOKIE}=${"A".repeat(43)}.forged` }],
    [400, "unknown", { do: "vote", field: "mathematics" }],
    [400, "unknown", { do: "x", field: "music" }],
    [400, "unknown", { pad: "x".repeat(3000), do: "vote", field: "music" }],
  ]) assert.deepEqual([...(await post(...a)).slice(0, 2), T.calls.length], [want, { error: code }, 0], code);
  assert.equal((await post({ do: "take-back", field: "music" }))[0], 200);
  assert.deepEqual([T.calls[0][1].on, T.calls[0][1].place], [false, null]);
  for (const [error, status] of [["full", 409], ["too_fast", 429], ["crowded", 429], ["zz", 503]]) { T.answer = () => ({ error }); assert.equal((await post({ do: "vote", field: "music" }))[0], status, error); }
  T.answer = () => new Error("down");
  const log = console.error; let said = ""; console.error = (...a) => { said += a.join(" "); };
  try { assert.deepEqual((await post({ do: "vote", field: "music" })).slice(0, 2), [503, { error: "unavailable" }]); } finally { console.error = log; }
  assert.ok(said && !said.includes("music"), "the log does not say what somebody chose");
  T.answer = () => ({ votes: [], young: false }); T.calls.length = 0;
  assert.equal((await route.GET(new Request("https://lefttosolve.com/api/account/votes"))).status, 401);
  assert.equal(T.calls.length, 0);
  assert.equal((await route.GET(new Request("https://lefttosolve.com/api/account/votes", { headers: { cookie: await cookie() } }))).status, 200);
  assert.equal(route.GET.length, 1);
});

test("a login that calls without end is stopped before the database, and only that login", async () => {
  T.answer = () => ({ votes: [], young: false }); T.calls.length = 0;
  const as = async (c) => ({ cookie: `${auth.SESSION_COOKIE}=${await auth.sign(SECRET, "session", c.repeat(43))}` }), get = async (c) => (await route.GET(new Request("https://lefttosolve.com/api/account/votes", { headers: await as(c) }))).status;
  const got = []; for (let i = 0; i < 70; i++) got.push(await get("F"));
  assert.deepEqual([got.filter((s) => s === 200).length, got.at(-1), T.calls.length], [60, 429, 60]);
  assert.deepEqual((await post({ do: "vote", field: "music" }, await as("F"))).slice(0, 2), [429, { error: "too_fast" }]);
  assert.equal(await get("G"), 200);
});

test("where a vote comes from: a code that changes each day, one for a whole IPv6 block, never the address", async () => {
  const day = Date.UTC(2026, 11, 24), of = (ip, at = day) => lib.placeOf(new Headers({ "cf-connecting-ip": ip }), SECRET, at);
  const a = await of("203.0.113.7");
  assert.match(a, /^[0-9a-f]{32}$/);
  assert.equal(a, await of("203.0.113.7", day + 23 * 3600_000));
  assert.notEqual(a, await of("203.0.113.7", day + 24 * 3600_000));
  assert.notEqual(a, await of("203.0.113.8"));
  assert.notEqual(a, await lib.placeOf(new Headers({ "cf-connecting-ip": "203.0.113.7" }), "another secret", day));
  assert.equal(await of("2001:db8:1:2::1"), await of("2001:0DB8:0001:0002:aaaa:bbbb:cccc:dddd"));
  assert.equal(await of("2001:db8::1"), await of("2001:db8:0:0:1::"));
  assert.notEqual(await of("2001:db8:1:2::1"), await of("2001:db8:1:3::1"));
  assert.equal(await of("::ffff:203.0.113.7"), a);
  assert.equal(await lib.placeOf(new Headers(), SECRET), null);
});

test("the totals: one small shared copy, only sums, never zeros in place of an answer", async () => {
  T.answer = () => ({ votes: { music: 5, chess: "3", nothere: 9, soils: -1, ice: 1.5, constructor: 2 }, voters: 4, names: ["Ann"] });
  const t = await lib.voteTotals();
  assert.deepEqual({ ...t, at: 0 }, { votes: { music: 5, chess: 3 }, voters: 4, at: 0 });
  const [key, ttl, o] = T.cached.at(-1);
  assert.ok(ttl >= 60 && o.global && ttl + o.staleFor <= 300, `${key}: at most one write a minute, at most five minutes old`);
  assert.ok(JSON.stringify({ votes: Object.fromEntries(VOTE_IDS.map((i) => [i, 99999])), voters: 99999, at: Date.now() }).length < 4000, "small");
  const log = console.error; console.error = () => {};
  try { for (const r of [null, new Error("down"), { error: "x" }, { votes: {} }]) { T.answer = () => r; assert.equal(await lib.voteTotals(), null); } } finally { console.error = log; }
  for (const f of ["worker/entry.ts", "lib/daily.ts", "lib/sitedb.ts"].filter((f) => existsSync(new URL(`../${f}`, import.meta.url)))) assert.ok(!/voteTotals|countVotes|vote_totals/.test(read(f)), `${f}: never by the minute job`);
});

const page = (totals, open = true) => renderToStaticMarkup(createElement(VoteBoard, { totals, open }));
const shownRows = (h) => [...h.matchAll(/<article id="([^"]+)"( hidden="")?/g)].filter((m) => !m[2]).map((m) => m[1]);
test("the page: percentages from 20 voters on, counts before, an open list before the first vote", () => {
  const votes = { music: 30, chess: 20, ice: 10 }, at = Date.UTC(2026, 11, 24, 12, 34);
  const many = page({ votes, voters: 20, at });
  assert.deepEqual(shownRows(many).slice(0, 3), ["music", "chess", "ice"]);
  assert.equal(shownRows(many).length, 12);
  assert.equal((many.match(/<article/g) ?? []).length, VOTE_IDS.length, "every field is in the page");
  assert.ok(many.includes(">50%<") && many.includes(">33.3%<") && many.includes(">16.7%<") && many.includes("from 20 people"));
  assert.ok(many.includes("12:34 UTC") && many.includes("They are not a promise."));
  const few = page({ votes, voters: 19, at });
  assert.ok(few.includes("too early for percentages") && few.includes(">30 votes<") && !/\d%</.test(few) && !few.includes('class="bar"'));
  const none = page({ votes: {}, voters: 0, at });
  assert.ok(none.includes("yours can be the first") && !/\d%</.test(none));
  const down = page(null);
  assert.ok(down.includes("could not be read just now") && !down.includes("0 votes<"), "no zeros in place of an answer");
  assert.ok(!/<button[^>]*aria-pressed="(true|false)"[^>]*aria-labelledby/.test(page({ votes, voters: 20, at }, false)) && !page(null, false).includes("/login"), "without sign-in, only the list");
  assert.equal((many.match(/href="\/login"/g) ?? []).length, VOTE_IDS.length + 1, "logged out, each field leads to the login page");
});

test("switched off: the route is 404, and nothing leads there", async () => {
  assert.match(read("lib/flags.ts"), /VOTE_ENABLED = process\.env\.NEXT_PUBLIC_VOTE === "1"/);
  assert.match(read("app/vote/page.tsx"), /if \(!VOTE_ENABLED\) notFound\(\);/);
  assert.match(read("app/vote/page.tsx"), /metadata: Metadata = !VOTE_ENABLED \? \{\}/);
  assert.match(read("lib/sitemaps.ts"), /\.\.\.\(VOTE_ENABLED \? \[daily\("vote"\)\] : \[\]\)/);
  assert.match(read("app/api/votes/route.ts"), /if \(!VOTE_ENABLED\) return notFound\(\);/);
  assert.match(read("components/VoteHome.tsx"), /votesBefore = \(next: ReactNode\): ReactNode => \(VOTE_ENABLED \? <><VoteHome \/>\{next\}<\/> : next\);/, "the home page is given back what it gave");
  assert.ok(!/["'(]\/vote\b/.test(read("components/Nav.tsx")), "nothing in the menu");
  const { spawnSync } = await import("node:child_process");
  const code = `import{registerHooks}from"node:module";const S=${JSON.stringify(STUBS)};globalThis.__vote={calls:[]};registerHooks({resolve:(s,c,n)=>s in S?{url:"stub:"+s,shortCircuit:true,format:"module"}:n(s.startsWith("@/")?new URL("./"+s.slice(2)+".ts",${JSON.stringify(new URL("../", import.meta.url).href)}).href:s,c),load:(u,c,n)=>u.startsWith("stub:")?{format:"module",shortCircuit:true,source:S[u.slice(5)]}:n(u,c)});
    const r=await import(${JSON.stringify(new URL("../app/api/account/votes/route.ts", import.meta.url).href)});const q=()=>new Request("https://lefttosolve.com/api/account/votes",{method:"POST",body:"do=vote&field=music"});
    console.log((await r.POST(q())).status,(await r.GET(new Request("https://lefttosolve.com/api/account/votes"))).status)`;
  const env = { ...process.env }; delete env.NEXT_PUBLIC_VOTE; delete env.NODE_TEST_CONTEXT;
  const out = spawnSync(process.execPath, ["--experimental-strip-types", "--no-warnings", "--input-type=module", "-e", code], { env, encoding: "utf8" });
  assert.equal(out.stdout.trim(), "404 404", out.stderr);
});

test("the home page: every field has the same chance, and three others come at the next visit", () => {
  const n = VOTE_IDS.length, ids = (x) => x.map((f) => f.id), times = new Map();
  for (let h = 0; h < n; h++) { const x = ids(home.threeOfHour(497_000 + h)); assert.equal(new Set(x).size, 3); for (const id of x) times.set(id, (times.get(id) ?? 0) + 1); }
  assert.deepEqual([times.size, new Set(times.values())], [n, new Set([3])], "without scripts: each field 3 hours out of 100");
  // every start with every step: what a browser can draw the first time
  const first = new Map(); let step = 0;
  for (; step < 40; step++) for (let at = 0; at < n; at++) { let k = 0; const x = ids(home.nextThree(null, () => (k++ ? step / 40 : (at + 0.5) / n)).three); assert.equal(new Set(x).size, 3); for (const id of x) first.set(id, (first.get(id) ?? 0) + 1); }
  assert.deepEqual([first.size, new Set(first.values()).size], [n, 1], "drawn: the same chance for each");
  let kept = null, seen = [];
  for (let i = 0; i < Math.floor(n / 3); i++) { const x = home.nextThree(kept, () => 0.42); kept = x.keep; assert.equal(new Set(seen.concat(ids(x.three))).size, seen.length + 3, "never one seen before the whole list is"); seen = seen.concat(ids(x.three)); }
  for (const bad of ["", "x", "5.10.100", "5.7.99", "500.7.100", "-1.7.100", "5.0.100", "<img>"]) assert.equal(home.nextThree(bad, () => 0).keep, home.nextThree(null, () => 0).keep, `not a place: ${bad}`);
  assert.deepEqual(ids(home.theseThree(["music", "ice", "chess"])), ["music", "ice", "chess"]);
  for (const bad of [["music", "ice"], ["music", "music", "ice"], ["music", "ice", "mathematics"]]) assert.equal(home.theseThree(bad), null);
});

test("pressed without a login: kept in the tab, voted once, and never by an address", (t) => {
  const kept = new Map(), went = [];
  globalThis.sessionStorage = { getItem: (k) => kept.get(k) ?? null, setItem: (k, v) => kept.set(k, v), removeItem: (k) => kept.delete(k) };
  globalThis.window = { history: { state: null, replaceState: (a, b, to) => { globalThis.location.hash = to; } } };
  globalThis.location = { pathname: "/", search: "", hash: "", assign: (x) => went.push(x) };
  t.after(() => { delete globalThis.sessionStorage; delete globalThis.window; delete globalThis.location; });
  const three = ["ice", "music", "chess"];
  client.keepVote("music", three); client.logIn("next-field");
  assert.deepEqual([went, JSON.parse(kept.get("lts-back")).to], [["/login"], "/#next-field"]);
  assert.deepEqual([client.takeVote(true), client.takeVote(true)], [{ field: "music", three }, null], "once");
  client.keepVote("music", three);
  assert.deepEqual([client.takeVote(false), client.takeVote(true)], [null, null], "back without a login: forgotten");
  for (const x of ["{", "null", '{"field":"music"}', JSON.stringify({ field: "music", three, at: Date.now() - 16 * 60_000 }), JSON.stringify({ field: "music", three, at: Date.now() + 60_000 }), JSON.stringify({ field: "music", three }), JSON.stringify({ field: "x", three, at: Date.now() })]) { kept.set("lts-vote", x); assert.equal(client.takeVote(true), null, x); }
  assert.ok(!/location\.(?:search|hash|href)|URLSearchParams\(location/.test(read("components/VoteHomeCards.tsx")), "the address is not read");
});

test("the shared totals for the home page: no cookie, no names, a missing answer is kept too", async () => {
  T.answer = () => ({ votes: { music: 5 }, voters: 4, names: ["Ann"] });
  const r = await totalsRoute.GET();
  assert.deepEqual([r.status, Object.keys(await r.json()).sort(), r.headers.get("cache-control"), r.headers.get("set-cookie"), totalsRoute.GET.length], [200, ["at", "voters", "votes"], "public, max-age=60", null, 0]);
  T.cached.length = 0; T.answer = () => new Error("down");
  const log = console.error; console.error = () => {};
  try { const d = await totalsRoute.GET(); assert.deepEqual([d.status, await d.json(), d.headers.get("cache-control")], [503, { error: "unavailable" }, "no-store"]); } finally { console.error = log; }
  assert.equal(T.cached[0][0], "vote-answer:v1", "the outer copy also holds \"no answer\"");
  // The percentages are the same from the votes alone as from the whole list.
  for (let seed = 1; seed < 60; seed++) { const votes = Object.fromEntries(VOTE_IDS.flatMap((id, i) => { const n = (seed * (i + 3) * 7919) % (seed % 50 + 2); return n ? [[id, n]] : []; })), all = new Map(core.shares(VOTE_IDS, votes).map((x) => [x.id, x.tenths])); for (const x of core.shares(Object.keys(votes), votes)) assert.equal(x.tenths, all.get(x.id)); }
});

test("the home page's block: links without scripts, nothing about the reader, no list in the first load", () => {
  const cards = read("components/VoteHomeCards.tsx"), block = read("components/VoteHome.tsx");
  assert.ok(cards.includes('await import("@/lib/votehome")') && !/from "@\/lib\/votefields"/.test(cards) && /import type \{ Card \} from "@\/lib\/votehome"/.test(cards), "the 100 fields come when the block is near");
  assert.ok(cards.includes('when("0px", () => void read(here))') && (cards.match(/fetch\(/g) ?? []).length === 1, "the votes are read on screen, not before");
  assert.ok(!/cookies|headers\(|voteTotals|await /.test(block), "one page for everybody, without a call");
});

test("the languages: no word of the votes in the files while they are off, and no word of another page missing", async () => {
  const used = await sentences(), left = new Set(voteWords()), own = (s) => [...used.get(s)].every((f) => /^(lib\/vote(fields|core)\.ts|components\/Vote(Board|Home|HomeCards)\.tsx)$/.test(f));
  assert.deepEqual([...used.keys()].filter((s) => own(s) !== left.has(s)), []);
  for (const f of VOTE_FIELDS) assert.ok(left.has(f.name) && left.has(f.ask), f.name);
  assert.ok(left.has("Which field comes next?") && left.has("Vote for the next fields"));
});

test("the edge: the page is stored a minute, never served older, and apart when the switch changes", () => {
  const w = read("worker/entry.ts");
  assert.match(w, /\[\/\^\\\/vote\$\/, 60\]/);
  assert.match(w, /const noStale = .*path === "\/vote"/);
  assert.match(w, /NEXT_PUBLIC_VOTE === "1" \? "\|vote=1" : ""/);
  const sql = read("supabase/migrations/054_field_votes.sql");
  assert.ok(sql.includes(`>= ${core.VOTES_EACH} then`) && sql.includes(`v.added >= ${core.VOTE_HOUR}`) && sql.includes(`p.people < ${core.VOTE_PLACE};`) && sql.includes(`interval '${core.VOTE_AGE_H} hours'`), "the numbers of lib/votecore.ts");
  assert.match(read("lib/backto.ts"), /location\.search \+ location\.hash/, "back to the field after the login");
});
