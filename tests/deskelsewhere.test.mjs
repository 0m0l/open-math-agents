// "Solved elsewhere" reports: what a note reports (lib/deskelsewhere.ts), and how a report is stored so that none is lost
// (lib/elsewherestore.ts). URLs are EXAMPLES. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/deskelsewhere.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";

const STUBS = {
  "server-only": ``,
  "cloudflare:workers": `export const env = { get DESK_KV() { return globalThis.__kv; } };`,
  "@/lib/biology": `export const biologyProblem = () => undefined;`,
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { format: "module", source: STUBS[url.slice(5)], shortCircuit: true };
    return next(url, context);
  },
});
const { elsewhereReportUrl } = await import("../lib/deskelsewhere.ts");
const LIST_KEY = "solved_elsewhere_reports";
const store = () => import("../lib/elsewherestore.ts");
const { priorWorkBlock } = await import("../lib/priorwork.ts");

test("solved-elsewhere reports: mathematics only, never this site's repository", () => {
  const note = "SOLVED ELSEWHERE: https://example.org/paper-1 (a published proof)";
  assert.equal(elsewhereReportUrl(note, false), "https://example.org/paper-1");
  assert.equal(elsewhereReportUrl(note, true), null, "a biology note writes nothing of the mathematics lane");
  assert.equal(elsewhereReportUrl("SOLVED ELSEWHERE: https://github.com/someone/open-math-agents/pull/1", false), null);
  assert.equal(elsewhereReportUrl("An ordinary note, twenty characters or more.", false), null);
});

/** Workers KV as documented: a read of a key may return the value it had before (`stale`), a key takes one write per
 * second (`busy`: the next writes of the list are refused), a key expires after its expirationTtl (`now`, in seconds), and
 * at most 1,024 bytes of metadata, 1,000 keys a page. */
function fakeKV(list) {
  const rows = new Map(), ends = new Map();
  const live = () => { for (const [k, end] of ends) if (end <= kv.now) { rows.delete(k); ends.delete(k); } return rows; };
  const kv = {
    stored: list && JSON.stringify(list), stale: undefined, down: false, busy: 0, writes: 0, rows, now: 1_800_000_000,
    async get(k) { if (kv.down) throw new Error("KV GET failed: 500"); assert.equal(k, LIST_KEY); const v = kv.stale !== undefined ? kv.stale : kv.stored; return v ? JSON.parse(v) : null; },
    async put(k, v, o) {
      if (k === LIST_KEY) { if (kv.busy-- > 0) throw new Error("KV PUT failed: 429"); kv.stored = v; kv.writes++; return; }
      if (new TextEncoder().encode(JSON.stringify(o.metadata)).length > 1024) throw new Error("KV PUT failed: 413 Metadata too large");
      rows.set(k, o.metadata);
      if (o.expirationTtl) ends.set(k, kv.now + o.expirationTtl); else ends.delete(k);
    },
    async delete(k) { assert.notEqual(k, LIST_KEY); rows.delete(k); },
    async list({ prefix, cursor }) {
      const all = [...live().keys()].filter((k) => k.startsWith(prefix)).sort(), from = Number(cursor ?? 0), keys = all.slice(from, from + 1000).map((name) => ({ name, metadata: rows.get(name) }));
      return from + 1000 < all.length ? { keys, list_complete: false, cursor: String(from + 1000) } : { keys, list_complete: true };
    },
  };
  return kv;
}
const rep = (n) => ({ url: `https://example.org/${n}`, at: `2026-12-22T10:00:0${n % 10}.000Z` });
const listed = (kv) => Object.keys(JSON.parse(kv.stored)).sort();
/** One run of the cron, `after` seconds later. */
const cron = async (kv, after = 60, lost = [], cleared = {}) => { kv.now += after; return (await store()).mergeReports(kv, lost, cleared, kv.now * 1000); };
const DAY = 86_400;

test("the list refuses every write for ten days: no report is lost, and its row goes only a day after it is read back", async () => {
  const { saveReport } = await store();
  const kv = fakeKV({ old: rep(0) });
  kv.busy = 1;
  await saveReport(kv, "P1", rep(1));
  for (let d = 0; d < 10; d++) { kv.busy = 1; await cron(kv, DAY).catch((e) => assert.match(String(e), /429/)); }
  kv.busy = 0;
  assert.equal(kv.rows.size, 1, "the only copy of the report has expired");
  assert.deepEqual(listed(kv), ["old"]);
  assert.equal(await cron(kv), 1);
  assert.deepEqual(listed(kv), ["P1", "old"]);
  assert.equal(kv.rows.size, 1, "written, not read back yet: the row stays");
  await cron(kv);
  await cron(kv, DAY - 60);
  assert.equal(kv.rows.size, 1, "read back less than a day ago: the row stays");
  const writes = kv.writes;
  await cron(kv, 120);
  assert.equal(kv.rows.size, 0);
  assert.equal(await cron(kv), 0);
  assert.deepEqual(JSON.parse(kv.stored).P1, rep(1));
  assert.equal(kv.writes, writes);
});

test("the cron reads a list older than its own last write: the row puts the report back, and its day starts again", async () => {
  const { saveReport } = await store();
  const kv = fakeKV({ old: rep(0) }), before = kv.stored;
  await saveReport(kv, "P1", rep(1));
  await cron(kv);
  await cron(kv);
  await saveReport(kv, "P2", rep(2));
  kv.stale = before;
  await cron(kv, DAY - 60);
  kv.stale = undefined;
  assert.deepEqual(listed(kv), ["P1", "P2", "old"]);
  await cron(kv, 120);
  assert.equal(kv.rows.size, 2);
});

test("the desk (lib/db.ts): two reports at the same instant, then a store that is down", async (t) => {
  const realNow = Date.now;
  t.after(() => { Date.now = realNow; globalThis.__kv = null; });
  const kv = globalThis.__kv = fakeKV({ old: rep(0) });
  const db = await import("../lib/db.ts");
  const later = (s = 61) => { const at = Date.now() + s * 1000; Date.now = () => at; };   // past the isolate's minute
  const held = async () => Object.keys(await db.getElsewhereReports()).sort();
  assert.deepEqual(await held(), ["old"]);
  await Promise.all([db.reportElsewhere("P1", "https://example.org/1"), db.reportElsewhere("P2", "https://example.org/2")]);
  assert.equal(kv.writes, 0, "only the cron writes the list");
  assert.deepEqual(await held(), ["P1", "P2", "old"], "held at once");
  later();
  assert.deepEqual(await held(), ["P1", "P2", "old"], "still held when the list is read again before the cron ran");
  await cron(kv);
  later(700);
  assert.deepEqual(await held(), ["P1", "P2", "old"], "then from the list");
  assert.equal((await db.getElsewhereReports()).P1.url, "https://example.org/1");
  kv.down = true;
  later();
  assert.deepEqual(await db.getElsewhereReports(), {}, "the desk goes on and decides nothing");
  await db.reportElsewhere("P3", "https://example.org/3");
  await assert.rejects(cron(kv));
  kv.down = false;
  await cron(kv);
  later(700);
  assert.deepEqual(await held(), ["P1", "P2", "P3", "old"], "a failed read erased the list");
  // twenty links wait already: refused, and nothing is laid over the list
  for (let i = 0; i < 20; i++) assert.equal(await db.reportElsewhere("Full", `https://example.org/${100 + i}`), true);
  assert.equal(await db.reportElsewhere("Full", "https://example.org/200"), false);
  assert.equal((await db.getElsewhereReports()).Full.more.length, 19);
  assert.ok(![...kv.rows.values()].some((r) => r.url === "https://example.org/200"));
  globalThis.__kv = null;
  later(700);
  assert.deepEqual(await db.getElsewhereReports(), {}, "no store bound");
  await db.reportElsewhere("P4", "https://example.org/4");
});

test("nothing missing: nothing written; the first report of a problem is kept", async () => {
  const { saveReport } = await store();
  const kv = fakeKV({ old: rep(0) });
  await saveReport(kv, "P1", rep(1));
  await saveReport(kv, "old", { ...rep(9), url: "http://www.example.org/0/" });
  assert.equal(await cron(kv), 1);
  assert.deepEqual(JSON.parse(kv.stored), { old: rep(0), P1: rep(1) });
  assert.equal(await cron(kv), 0);
  assert.equal(kv.writes, 1);
});

test("more than a page of rows, too many pages, broken rows, a very long url, the recovered reports, and no list at all", async (t) => {
  const { mergeReports, rowKey, saveReport } = await store();
  const kv = fakeKV({ old: rep(0) });
  const long = "https://example.org/" + "é".repeat(780);
  const cut = await saveReport(kv, "Long", { url: long, at: rep(1).at });
  assert.ok(long.startsWith(cut.url));
  assert.equal(await cron(kv), 1);
  assert.equal(await cron(kv), 0, "cut like its row, so it is not added twice; the row takes its mark");
  await assert.rejects(saveReport(kv, "Bad", { url: long, at: "x".repeat(2000) }), /413/, "refused, not cut for ever");
  for (let i = 0; i < 2100; i++) kv.rows.set(rowKey(`N${i}`, rep(i).url), rep(i));
  kv.rows.set(rowKey("broken", "x"), null);
  kv.rows.set("solved_elsewhere/nolink", rep(1));
  kv.rows.set(rowKey("constructor", rep(1).url), rep(1));
  assert.equal(await cron(kv, 60, [{ problem: "Lost", ...rep(3) }, { problem: "old", ...rep(0) }]), 2102);
  assert.ok(!listed(kv).includes("broken") && !listed(kv).includes("") && listed(kv).includes("Lost") && listed(kv).includes("constructor"));
  assert.deepEqual(JSON.parse(kv.stored).old, rep(0));
  // an empty answer for the list: the report is kept in its row, and thousands of others are not replaced by it
  const none = fakeKV(null);
  await saveReport(none, "P1", rep(1));
  await assert.rejects(cron(none, 60, [{ problem: "Lost", ...rep(3) }]), /is empty/);
  assert.equal(none.stored, null);
  assert.equal(none.rows.size, 1);
  // a listing that never ends is left after 50 pages, and says so
  const log = t.mock.method(console, "error", () => {});
  let pages = 0;
  const endless = { ...fakeKV({}), list: async () => ({ keys: [{ name: rowKey(`E${pages++}`, "x"), metadata: rep(1) }], list_complete: false, cursor: "c" }) };
  assert.equal(await mergeReports(endless), 50);
  assert.equal(log.mock.calls[0]?.arguments[0].event, "elsewhere_reports_truncated");
});

test("a second report with another link is kept after the first was cleared, and is decided on its own", async () => {
  const { openReport, openReports, saveReport } = await store();
  const kv = fakeKV({ P: rep(1) });
  const cleared = { P: { reason: "another statement", date: "2026-12-22", urls: ["https://example.org/1"] } };
  const now = () => openReports(JSON.parse(kv.stored), cleared);
  assert.deepEqual(now(), {}, "cleared: the desk hands it out again");
  await saveReport(kv, "P", rep(2));
  assert.equal(await cron(kv), 1);
  assert.deepEqual(JSON.parse(kv.stored).P, { ...rep(1), more: [rep(2)] });
  assert.deepEqual(now(), { P: rep(2) }, "off the desk again, with the link that is not decided");
  cleared.P.urls.push("https://example.org/2");
  assert.deepEqual(now(), {});
  cleared.P.urls.shift();
  assert.deepEqual(now(), { P: rep(1) }, "a decision taken back: the report counts again");
  delete cleared.P;
  assert.equal(now().P.url, "https://example.org/1");
  assert.deepEqual(openReports({ constructor: rep(1) }, cleared), { constructor: rep(1) });
  // the entries of 28 Nov name no link: they clear what was reported up to that day, and nothing later
  const old = { date: "2026-12-22" };
  assert.equal(openReport({ ...rep(1), more: [rep(2)] }, old), null);
  assert.deepEqual(openReport({ ...rep(1), more: [{ url: "https://example.org/3", at: "2026-12-23T00:00:00.000Z" }] }, old).url, "https://example.org/3");
});

/** Runs of saveReport as the desk makes them: with what the list holds for the problem. */
const save = async (kv, problem, r, cleared) => (await store()).saveReport(kv, problem, r, JSON.parse(kv.stored)[problem], cleared);
const rowsOf = (kv, problem) => [...kv.rows.keys()].filter((k) => k.startsWith(`solved_elsewhere/${problem}/`)).length;
const links = (kv, problem) => { const { more = [], ...first } = JSON.parse(kv.stored)[problem]; return [first, ...more].map((r) => r.url); };
const LIMIT = 20;
const full = (n = LIMIT) => { const [first, ...more] = Array.from({ length: n }, (_, i) => rep(100 + i)); return { ...first, more }; };

test("a problem with twenty links, listed or waiting in rows, takes no other: refused, no row; a link it has already is no new one", async () => {
  const kv = fakeKV({ P: full(12) });
  for (let i = 12; i < LIMIT; i++) assert.ok(await save(kv, "P", rep(100 + i)));
  assert.equal(await save(kv, "P", rep(200)), null);
  assert.equal(rowsOf(kv, "P"), LIMIT - 12);
  assert.ok(await save(kv, "P", rep(100)), "already in the list");
  assert.ok(await save(kv, "P", rep(115)), "already waiting");
  assert.ok(await save(kv, "Q", rep(200)), "another problem");
  await cron(kv);
  assert.equal(await save(kv, "P", rep(200)), null, "all twenty in the list");
  assert.deepEqual(links(kv, "P").sort(), Array.from({ length: LIMIT }, (_, i) => rep(100 + i).url));
  // the twenty reviewed and found wrong: a new link counts again, one at a time
  const cleared = { P: { urls: links(kv, "P") } };
  assert.ok(await save(kv, "P", rep(200), cleared.P));
  assert.equal(await save(kv, "P", rep(201), cleared.P), null);
  assert.equal(await cron(kv, 60, [], cleared), 1);
  assert.equal((await store()).openReports(JSON.parse(kv.stored), cleared).P.url, rep(200).url);
  // the store does not list: the report is kept, and the cron applies the limit
  const list = kv.list;
  kv.list = async () => { throw new Error("KV LIST failed: 500"); };
  assert.ok(await save(kv, "R", rep(1)));
  kv.list = list;
  assert.equal(rowsOf(kv, "R"), 1);
});

test("two reports together at the limit: the oldest is kept, the row of the other is deleted, once the list is written", async () => {
  const kv = fakeKV({ P: full(LIMIT - 1) });
  const [a, b] = [{ ...rep(201), at: "2026-12-22T11:00:01.000Z" }, { ...rep(200), at: "2026-12-22T11:00:00.000Z" }];
  assert.ok((await Promise.all([save(kv, "P", a), save(kv, "P", b)])).every(Boolean), "neither sees the other");
  kv.busy = 1;
  await assert.rejects(cron(kv), /429/);
  assert.equal(rowsOf(kv, "P"), 2, "the list was not written: nothing is deleted");
  assert.equal(await cron(kv), 1);
  assert.equal(links(kv, "P").at(-1), b.url);
  assert.deepEqual([...kv.rows.values()].map((r) => r.url), [b.url]);
  assert.equal(await cron(kv), 0);
  assert.equal(links(kv, "P").length, LIMIT);
});

test("the rows of a settled problem go 15 minutes after the list is read with their report, which counts again if the problem leaves the files", async () => {
  const { mergeReports, openReports } = await store();
  const kv = fakeKV({ old: rep(0) }), settled = new Set(["S"]), run = (after = 60) => { kv.now += after; return mergeReports(kv, [], {}, kv.now * 1000, settled); };
  const before = kv.stored;
  await save(kv, "S", rep(1));
  await save(kv, "P", rep(2));
  kv.busy = 1;
  await assert.rejects(run(), /429/);
  await run();
  assert.equal(rowsOf(kv, "S"), 1, "written, not read back yet");
  await run();
  // an old read of the list, and another report: the list is written without S, whose row puts it back
  kv.stale = before;
  await save(kv, "Q", rep(3));
  await run(300);
  kv.stale = undefined;
  await run();
  assert.ok(listed(kv).includes("S"));
  await run(840);
  assert.equal(rowsOf(kv, "S"), 1, "read back 14 minutes ago");
  await run();
  assert.equal(rowsOf(kv, "S"), 0);
  assert.equal(rowsOf(kv, "P"), 1, "any other problem: a day, as before");
  settled.clear();
  await run();
  assert.deepEqual(openReports(JSON.parse(kv.stored), {}).S, rep(1), "no longer settled: the desk holds it by its report");
});

test("rows piled up past what a run reads: 50 deleted per run, so the problem behind them reaches the list", async (t) => {
  const { rowKey } = await store();
  t.mock.method(console, "error", () => {});
  const kv = fakeKV({ old: rep(0) });
  // pages of 10 keys instead of 1,000: a run reads 500 rows
  kv.list = async ({ prefix, cursor }) => {
    const all = [...kv.rows.keys()].filter((k) => k.startsWith(prefix)).sort(), from = Number(cursor ?? 0);
    return { keys: all.slice(from, from + 10).map((name) => ({ name, metadata: kv.rows.get(name) })), list_complete: from + 10 >= all.length, cursor: String(from + 10) };
  };
  for (let i = 0; i < 620; i++) kv.rows.set(rowKey("A", `https://example.org/a${i}`), { url: `https://example.org/a${i}`, at: new Date(1.79e12 + i * 1000).toISOString() });
  kv.rows.set(rowKey("Z", rep(1).url), rep(1));
  let runs = 0;
  while (!listed(kv).includes("Z") && runs < 20) { await cron(kv); runs++; }
  assert.equal(runs, 4, "120 rows too many, 50 a run, then the run that reads it");
  while (rowsOf(kv, "A") > LIMIT && runs < 40) { await cron(kv); runs++; }
  assert.equal(runs, 12, "600 rows to delete, 50 a run");
  assert.equal(links(kv, "A").length, LIMIT);
});

test("the recovered reports: every one is a report the desk would take", () => {
  const J = (f) => JSON.parse(readFileSync(new URL(`../${f}`, import.meta.url), "utf8"));
  const { reports } = J("data/elsewhere_reports_lost.json");
  for (const r of reports) {
    assert.ok(/^[A-Za-z0-9_.'-]+$/.test(r.problem) && new Date(r.at).toISOString() === r.at, r.problem);
    assert.equal(elsewhereReportUrl(`SOLVED ELSEWHERE: ${r.url}`, false), r.url, r.problem);
  }
});

test("a proof that lands after its problem was found solved elsewhere is still credited; one of a problem taken out of the catalogue is not", async () => {
  const { computeWorld, normalizeEntry } = await import("../lib/ledgercore.ts"), { points } = await import("../lib/points.ts");
  const from = "2026-12-08T00:00:00Z", early = "2026-12-05T10:00:00Z", late = "2026-12-10T10:00:00Z";
  const open = { id: "Demo", difficulty: 60, fame: 80, kind: "open" };
  const settled = { ...open, kind: "known", was: { kind: "open", until: from } };   // data/settled_elsewhere/ with "from"
  const paid = (problem, merged_at) => computeWorld([normalizeEntry({ pr: 4, path: "proofs/Demo.lean", polarity: "proof", hyps: null, handle: "carol", merged_at })],
    (id) => (id === "Demo" ? problem : undefined), new Map(), "example/demo").firsts.get("Demo")?.points;
  assert.equal(paid(settled, early), points(open, early), "merged before: the open problem's points");
  assert.equal(paid(settled, late), points({ ...open, kind: "known" }, late), "merged after: a known result's points");
  assert.ok(paid(settled, late) > 0);
  // so a problem is relabelled, never removed (status_overrides "solved") while proofs of it wait
  assert.equal(paid(undefined, late), undefined);
});

test("the brief names where solutions are published, as links to open", () => {
  const text = priorWorkBlock("arxiv-2401.00347", "A title");
  for (const u of ["https://github.com/epoch-research/LeanOpenProblems-results", "https://conjectures.io", "hexagonmath.org",
    "https://github.com/1337isnot1337/solved-conjectures", "https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs"]) assert.ok(text.includes(u), u);
  assert.doesNotMatch(text, /https:\/\/hexagonmath\.org\/(search|api)/, "Hexagon does not allow automatic searches");
});
