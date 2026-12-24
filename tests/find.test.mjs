// The search by plain words (lib/searchwords.ts, lib/find.ts): how words, numbers, years and addresses are read, and what the
// index is asked. The catalogue and the index here are small and made in this file; the 26 searches on the real catalogue are
// run by hand (they need data/gen, from scripts/build_data.mjs). No network.
// Run: node --experimental-strip-types --no-warnings --test tests/find.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";
import test from "node:test";
import { gunzipSync } from "node:zlib";
import { runInNewContext } from "node:vm";
import ts from "typescript";

const T = (globalThis.__findtest = { cache: new Map(), match: [], down: false });
const P = [
  ["TwinPrimes.twin_primes", "Twin prime conjecture", "Wikipedia", "open", ["Number Theory"], 90, 85], ["Dickson.twin", "The generalized twin-prime conjecture", "Wikipedia", "open", ["Number Theory"], 91, 85],
  ["GoldbachConjecture.goldbach", "Goldbach's conjecture", "Wikipedia", "open", ["Number Theory"], 90, 85], ["Erdos535.erdos_535", "Erdős Problem 535", "Erdős Problems", "open", ["Combinatorics"], 93, 62, 535],
  ["Erdos53.erdos_53", "Erdős Problem 53", "Erdős Problems", "known", ["Combinatorics"], 9, 62, 53], ["oeis-a007598", "A007598: Squared Fibonacci numbers", "OEIS", "known", ["Number Theory"], 3, 40],
  ["mo-1000", "Planar graph coloring", "MathOverflow", "unformalized", ["Combinatorics"], 60, 40], ["mo-500000", "Riemann hypothesis and graphs", "MathOverflow", "open", ["Number Theory"], 40, 45],
  ["arxiv-2512.20878", "Total colouring of circulant graphs", "arXiv", "known", ["Combinatorics"], 20, 40], ["wp-riemann", "Grand Riemann hypothesis", "Wikipedia", "open", ["Number Theory"], 94, 85],
  ["sum-two-primes-variant", "Sums of two primes and even numbers in short intervals", "arXiv", "open", ["Number Theory"], 40, 30], ["largest-set", "Largest set of integers without 3-term arithmetic progressions", "MathOverflow", "open", ["Combinatorics"], 40, 34],
  ["Twice.a", "A pair listed twice", "Wikipedia", "open", ["Geometry"], 10, 50], ["Gone.a", "A withdrawn problem", "Wikipedia", "open", ["Geometry"], 10, 50], ["Stopped.a", "A theorem published elsewhere", "Wikipedia", "open", ["Geometry"], 10, 50],
  ["mo-7", "Zeta zeros and the Riemann function", "MathOverflow", "open", ["Number Theory"], 30, 40], ["flagged-one", "A flagged problem about knots", "Wikipedia", "open", ["Geometry"], 10, 50],
].map(([id, title, source, kind, fields, level, fame, erdos = null]) => ({ id, title, source, kind, fields, level, fame, erdos, difficulty: level, tags: [] }));
// More titles with one word than are read at first (2,000), the problem looked for last of all; and one whose title does not say it.
const problem = (id, title, source, field, level) => ({ id, title, source, kind: "known", fields: [field], level, fame: 1, erdos: null, difficulty: level, tags: [] });
for (let i = 0; i < 2500; i++) P.push(problem(`lattice-${i}`, "Lattice", "OEIS", "Number Theory", 5));
P.push(problem("last-lattice", "One more question, in many other words than the short titles before it, about a lattice", "arXiv", "Geometry", 95), problem("quiet-lattice", "A question", "Erdős Problems", "Combinatorics", 95));
const SAYS = { "wp-riemann": "zeros of colour", "quiet-lattice": "about a lattice", "GoldbachConjecture.goldbach": "every even number is the sum of two primes", "largest-set": "sets of integers, no three terms in arithmetic progression" };
const db = new DatabaseSync(":memory:");
db.exec("CREATE VIRTUAL TABLE fts USING fts5(id UNINDEXED, title, statement, decl, extra, tokenize = 'unicode61 remove_diacritics 2', prefix = '2 3 4'); CREATE VIRTUAL TABLE mo_fts USING fts5(title, statement, extra, content = '', columnsize = 0, tokenize = 'unicode61 remove_diacritics 2', prefix = '2 3 4');");
for (const p of P) db.prepare("INSERT INTO fts VALUES (?, ?, ?, '', ?)").run(p.id, p.title, SAYS[p.id] ?? "", p.fields.join(" "));
T.env = { CATALOG: { prepare: (sql) => ({ bind: (...a) => ({ all: async () => { if (T.down) throw new Error("D1 is down"); T.match.push(a[0]); return { results: db.prepare(sql).all(...a) }; } }) }) } };
T.P = P;
const STUBS = {
  "server-only": "export {};", "cloudflare:workers": "export const env = globalThis.__findtest.env;",
  "@/lib/edgecache": "const m = globalThis.__findtest.cache; export const cachedJSON = async (k, t, f) => { if (!m.has(k)) m.set(k, JSON.stringify(await f())); return JSON.parse(m.get(k)); };",
  "@/lib/db": "export const getLiveMap = async () => new Map(); export const getStats = async () => ({ solved: [] }); export const getElsewhereReports = async () => globalThis.__findtest.reports ?? {};",
  "@/data/elsewhere_cleared.json": "export default { entries: { 'mo-1000': { date: '2026-12-01' } } };",
  "@/lib/withdrawn": "export const withdrawnFrom = (id) => id === 'Gone.a' ? { id, why: 'x', list: 'cs' } : null;",
  "@/lib/handoutstop": "export const handoutStop = (id) => id === 'Stopped.a' ? { kind: 'published', sources: [] } : null;",
  "@/lib/taken-core": "export const twinOf = (id) => id === 'Twice.a' ? 'mo-7' : undefined;",
  "@/lib/outcome": "export const outcomeOf = (k) => k === 'open' ? 'pending' : 'known'; export const shownSolved = (s, k, id) => s.has(id) && k !== 'open'; export const statementUnderReview = (id) => id === 'flagged-one';",
  "@/lib/catalog": `const P = globalThis.__findtest.P; export const PROBLEMS = P, META = { upstreamCommit: "test", total: P.length }, FIELDS = [...new Set(P.flatMap((p) => p.fields))].sort(), SOURCES = [...new Set(P.map((p) => p.source))].sort();
    export const getProblem = (id) => P.find((p) => p.id === id); export const resolveId = (q) => P.find((p) => p.id.toLowerCase() === q.toLowerCase())?.id ?? null;
    export const inOrder = (s, q) => P.filter((p) => (!q.source || p.source === q.source) && (!q.field || p.fields.includes(q.field))).sort((a, b) => s === "easiest" ? a.level - b.level : b.fame - a.fame);
    export const withExcerpts = async (ps) => ps.map((p) => ({ id: p.id, title: p.title, source: p.source, kind: p.kind, fields: p.fields, difficulty: p.difficulty, level: p.level, prize: null, excerpt: "", claimed: false }));`,
};
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    return s.startsWith("@/lib/") ? next(new URL(`../${s.slice(2)}.ts`, import.meta.url).href, c) : next(s, c);
  },
  load: (u, c, next) => (u.startsWith("stub:") ? { source: STUBS[u.slice(5)], format: "module", shortCircuit: true } : next(u, c)),
});
const S = await import("../lib/searchwords.ts");
const F = await import("../lib/find.ts");
const known = { fields: ["Number Theory", "Combinatorics", "Geometry"], sources: ["Wikipedia", "OEIS", "MathOverflow", "arXiv", "Erdős Problems"] };
const filters = (qs) => { const sp = new URLSearchParams(qs); return S.filtersOf((k) => sp.get(k), known); };
const run = async (qs, solved = [], reported = []) => { T.cache.clear(); T.match.length = 0; return F.find(filters(qs), { solved: new Set(solved), reported: new Set(reported) }, new Map()); };
const ids = (a) => a.items.map((x) => x.id);

test("accents, case, plurals and possessives do not matter", () => {
  assert.equal(S.plain("Erdős’s  Théorème: P ≠ NP"), "erdos theoreme p ne np");
  for (const [a, b] of [["squares", "square"], ["cardinalities", "cardinalit"], ["boxes", "box"], ["class", "class"], ["genus", "genus"], ["primes", "prime"]]) assert.equal(S.stem(a), b);
});

test("everyday and French words are read as the catalogue's", () => {
  const read = (q) => S.ask(q).groups.filter((g) => !g.weak).map((g) => g.any.join("|"));
  assert.deepEqual(read("prime numbers"), ["prime"]);
  assert.deepEqual(read("nombres premiers"), ["prime"]);
  assert.deepEqual(read("the four colour theorem"), ["four|4", "color"]);
  assert.deepEqual(read("théorie des graphes"), ["graph"]);
  assert.equal(S.ask("easy geometry").level, "easier");
  assert.deepEqual(S.ask("prime numbers", true).groups.map((g) => g.any[0]), ["prime", "numbers"]);
});

test("nothing typed is ever an operator of the index", async () => {
  for (const q of ['a" OR * NEAR( ; DROP TABLE fts', "title:x -y ^z", '"""', "%%%___", "NOT AND OR", "\u0000\u0007", "x".repeat(5000), "(".repeat(300), "a ".repeat(500), "'; --"]) {
    const m = S.match(S.ask(q).groups, "all");
    assert.match(m.replace(/"[\p{L}\p{N}]+"\*?/gu, "T"), /^[T() ORAND]*$/, q.slice(0, 30));
    assert.ok(S.ask(q).groups.length <= S.WORDS_MAX * 2);
    await assert.doesNotReject(run(new URLSearchParams({ q }).toString()), q.slice(0, 30));
    assert.ok(T.match.length <= 10, "at most five queries of two tables");
  }
});

test("a word every JavaScript object has is a word like the others", async () => {
  assert.equal(S.ask("constructor primes").level, null);
  assert.equal((await run("q=constructor+primes")).read.level, "");
});

test("a problem named by its number comes first, and 53 is not 535", async () => {
  assert.deepEqual(ids(await run("q=Erdos+535")), ["Erdos535.erdos_535"]);
  assert.deepEqual(ids(await run("q=" + encodeURIComponent("Erdős problem #53"))), ["Erdos53.erdos_53"]);
  assert.equal(T.match.length, 0, "found in memory: the index is not read");
  assert.equal(ids(await run("q=A007598"))[0], "oeis-a007598");
  assert.equal(ids(await run("q=arXiv:2512.20878v2"))[0], "arxiv-2512.20878");
  const gone = await run("q=A000045");
  assert.deepEqual([gone.read.number, gone.read.numberFound], ["OEIS A000045", false]);
});

test("the problem itself before the longer titles, and a misspelt name", async () => {
  assert.equal(ids(await run("q=twin+primes"))[0], "TwinPrimes.twin_primes");
  const a = await run("q=riemman+hypothesis");
  assert.equal(a.read.respelt, "riemann hypothesis");
  assert.equal(ids(a)[0], "wp-riemann");
  assert.equal((await run("q=riemman+hypothesis&exact=1")).read.respelt, "");
  assert.equal(S.edits("riemman", "riemann", 2), 2);
  assert.equal(S.edits("teh", "the", 1), 1);
});

test("filters combine, and nothing found says which one to drop", async () => {
  assert.deepEqual(ids(await run("q=graph&field=Combinatorics&year=2025")), ["arxiv-2512.20878"]);
  const none = await run("q=goldbach&field=Geometry");
  assert.deepEqual([none.total, none.without], [0, [["field", 1]]]);
  const y = await run("q=riemann&year=2009");
  assert.deepEqual([ids(y), y.noYear], [["mo-7", "mo-1000"].slice(0, 1), 1]);
});

test("a problem the desk holds back is never shown as open", async () => {
  const held = ["TwinPrimes.twin_primes", "oeis-a007598"];
  const open = await run("state=open", ["mo-7"], held);
  for (const id of [...held, "flagged-one", "Gone.a", "Twice.a", "Stopped.a"]) assert.ok(!ids(open).includes(id), id);
  assert.ok(ids(open).includes("wp-riemann"));
  assert.deepEqual(new Set(ids(await run("state=reported", ["mo-7"], held))), new Set(held));
  assert.deepEqual(new Set(ids(await run("state=held", ["mo-7"], held))), new Set(["flagged-one", "Gone.a", "Twice.a", "Stopped.a"]));
  const [row] = (await run("q=twin+primes", [], held)).items;
  assert.deepEqual([row.id, row.state, row.stateText, row.solved], ["TwinPrimes.twin_primes", "reported", "Reported solved elsewhere, being checked", false]);
  assert.match(row.stateWhy, /not confirmed yet/);
});

test("the reports are the desk's list without the cleared ones, and an unreadable list is said", async () => {
  T.cache.clear(); T.reports = { "TwinPrimes.twin_primes": { url: "https://example.org", at: "2026-12-20T00:00:00Z" }, "mo-1000": { url: "https://example.org", at: "2026-11-20T00:00:00Z" } };
  let a = await F.answer(filters("state=reported"));
  assert.deepEqual([ids(a), a.unsure], [["TwinPrimes.twin_primes"], false]);
  T.cache.clear(); T.reports = {};
  a = await F.answer(filters("q=goldbach"));
  assert.equal(a.unsure, true);
});

test("a filter never hides a match behind the closest ones", async () => {
  const all = await run("q=lattice");
  assert.equal(all.capped, true, "more titles than are read at first");
  const one = await run("q=lattice&field=Geometry&level=veryhard");
  assert.deepEqual([ids(one), one.capped], [["last-lattice"], false]);
  assert.deepEqual(ids(await run("q=lattice&field=Combinatorics")), ["quiet-lattice"], "no title: the statements are looked at before saying none");
  const none = await run("q=lattice&field=Combinatorics&source=OEIS");
  assert.deepEqual([none.total, none.capped], [0, false]);
  assert.equal((await run("q=lattice&sort=easiest")).total, 2501);
});

test("a problem described in a sentence", async () => {
  assert.ok(S.ask("every even number is the sum of two primes").groups.some((g) => g.any[0] === "prime"), "the last word is read: small words do not use up the eight");
  assert.equal(ids(await run("q=every+even+number+is+the+sum+of+two+primes"))[0], "GoldbachConjecture.goldbach");
  assert.equal(ids(await run("q=sets+of+integers+with+no+three+term+arithmetic+progression"))[0], "largest-set");
  assert.equal(S.ask("one two three four five six seven eight nine").cut, true);
  assert.equal(S.ask("the sum of the primes").cut, false);
});

test("one letter is not looked for in the statements", () => {
  assert.equal(S.queryOf(filters("q=a&text=1")), "q=a");
  assert.equal(S.queryOf(filters("q=ab&text=1")), "q=ab&text=1");
});

test("a result page is stored a minute and never served older", async () => {
  const stored = new Map(), writes = [], renders = [], queued = [], module = { exports: {} };
  const code = ts.transpile(readFileSync(new URL("../worker/entry.ts", import.meta.url), "utf8"), { module: ts.ModuleKind.CommonJS, esModuleInterop: true });
  runInNewContext(code, { exports: module.exports, module, Headers, Request, Response, URL, setTimeout, console,
    caches: { default: {
      async match(req) { const h = stored.get(req.url); return h && new Response(h.body, { headers: h.headers }); },
      async put(req, res) { writes.push(res.headers.get("cache-control")); stored.set(req.url, { body: await res.text(), headers: Object.fromEntries(res.headers) }); },
    } },
    require: (x) => x === "vinext/server/fetch-handler" ? { fetch: (req) => { renders.push(req.url); return new Response("results", { headers: { "Content-Type": "text/html", "Cache-Control": "private, no-store" } }); } } : {} });
  const get = async () => { const res = await module.exports.default.fetch(new Request("https://lefttosolve.com/search?q=knots", { headers: { "User-Agent": "Mozilla/5.0" } }), {}, { waitUntil: (p) => queued.push(p) }); await res.text(); await Promise.all(queued.splice(0)); return res; };
  await get();
  assert.equal((await get()).headers.get("x-page-cache"), "HIT");
  assert.deepEqual([renders.length, writes], [1, ["public, max-age=60"]]);
  for (const h of stored.values()) h.headers["x-page-cache-fresh-until"] = String(Date.now() - 1000);
  await get();
  assert.equal(renders.length, 2, "an old copy is made again, not served");
});

test("a state is what the desk and the reviews say", async () => {
  assert.deepEqual(new Set(ids(await run("state=held"))), new Set(["flagged-one", "Gone.a", "Stopped.a"]));
  assert.deepEqual(ids(await run("state=checking", ["wp-riemann"])), ["wp-riemann"]);
  assert.ok(!ids(await run("state=open", ["wp-riemann"])).some((id) => id === "wp-riemann" || id === "flagged-one"));
  assert.deepEqual(ids(await run("state=done", ["oeis-a007598"])), ["oeis-a007598"]);
});

test("a difficulty alone reads the whole catalogue, newest puts the undated last", async () => {
  assert.deepEqual(new Set(ids(await run("q=hard+problems"))), new Set(["mo-1000"]));
  const n = ids(await run("sort=newest"));
  // (question 500000 and paper 2512.20878 are both of 2025: within a year the source's own number decides)
  assert.deepEqual(n.slice(0, 4), ["mo-500000", "arxiv-2512.20878", "mo-1000", "mo-7"]);
});

test("a failed read is an error, never a kept empty answer", async () => {
  T.down = true;
  await assert.rejects(run("q=goldbach"));
  assert.equal(T.cache.size, 0);
  T.down = false;
  assert.equal((await run("q=goldbach")).total, 1);
});

test("one search has one address, and a value the catalogue does not have is dropped", () => {
  assert.equal(S.queryOf(filters("sort=best&year=2019&q=++prime++numbers+&field=Nope&level=&page=1&x=1")), "q=prime+numbers&year=2019");
  assert.equal(S.queryOf(filters("q=a&page=999")), `q=a&page=${S.PAGE_MAX}`);
  for (const bad of ["year=20199", "year=abc", "state=x", "sort=;", "level=9", "page=-1", "exact=1"]) assert.equal(S.queryOf(filters(bad)), "", bad);
  const f = filters("q=x+y&field=Geometry&level=hard&year=none&source=OEIS&state=open&sort=newest&page=2&exact=1&text=1");
  assert.deepEqual(filters(S.queryOf(f)), f);
});

test("the year from a MathOverflow number is the year in the data, for every dated question", (t) => {
  let e3;
  try { e3 = JSON.parse(gunzipSync(readFileSync(new URL("../data/extra3.json.gz", import.meta.url)))); } catch { return t.skip("no data/extra3.json.gz here"); }
  const wrong = e3.rows.filter((r) => S.yearOf(`mo-${r[0]}`) !== Number(String(r[7]).slice(0, 4)));
  assert.deepEqual(wrong.map((r) => r[0]), []);
  assert.deepEqual([S.yearOf("arxiv-2512.20878"), S.yearOf("oeis-a000001"), S.yearOf("mse-12"), S.yearOf("aist-x")], [2025, null, null, null]);
});

test("an OEIS number finds its Lean statement, whose id has no leading zero", () => {
  assert.ok(S.named("A005132").starts.some((s) => S.startsLike("OeisA5132.conjecture", s)));
  assert.ok(!S.named("A005132").starts.some((s) => S.startsLike("OeisA51320.conjecture", s)));
  assert.ok(S.named("A153330").starts.some((s) => S.startsLike("OeisA153330.conjecture1", s)));
});

test("a title copied from the site, with its exponent as a small figure, reads like the one typed with ^", () => {
  assert.equal(S.plain("n²+1"), S.plain("n^2+1"));
  assert.equal(S.plain("x¹⁰ and aₙ"), "x 10 and a n");
});

test("the address of a problem elsewhere is read as its number, and nothing else is shown next to it", async () => {
  for (const [q, id] of [["https://arxiv.org/pdf/2512.20878v1.pdf", "arxiv-2512.20878"], ["https://arxiv.org/abs/2512.20878", "arxiv-2512.20878"], ["https://oeis.org/A007598", "oeis-a007598"], ["A7598", "oeis-a007598"],
    ["https://www.erdosproblems.com/forum/thread/535", "Erdos535.erdos_535"], ["https://mathoverflow.net/q/500000", "mo-500000"], ["MathOverflow 500000", "mo-500000"], ["mo-500000", "mo-500000"]]) {
    const a = await run("q=" + encodeURIComponent(q));
    assert.deepEqual([ids(a), a.read.some], [[id], false], q);
  }
});

test("a problem titled by its number is found by its usual name", () => {
  const name = (q) => S.usualName(S.ask(q).groups);
  for (const q of ["chromatic number of the plane", "the chromatic number of the plane", "Hadwiger–Nelson problem"]) assert.equal(name(q), "Erdos508.HadwigerNelsonProblem", q);
  for (const q of ["erdos-straus conjecture", "Erdős Straus"]) assert.equal(name(q), "Erdos242.erdos_242", q);
  for (const q of ["chromatic number", "plane graphs", "erdos", "chromatic number of the plane graph"]) assert.equal(name(q), undefined, q);
});
