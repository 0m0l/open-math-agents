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
 * second (`busy`: the next writes of the list are refused), and at most 1,024 bytes of metadata, 1,000 keys a page. */
function fakeKV(list) {
  const rows = new Map();
  const kv = {
    stored: list && JSON.stringify(list), stale: undefined, down: false, busy: 0, writes: 0, rows,
    async get(k) { if (kv.down) throw new Error("KV GET failed: 500"); assert.equal(k, LIST_KEY); const v = kv.stale !== undefined ? kv.stale : kv.stored; return v ? JSON.parse(v) : null; },
    async put(k, v, o) {
      if (k === LIST_KEY) { if (kv.busy-- > 0) throw new Error("KV PUT failed: 429"); kv.stored = v; kv.writes++; return; }
      if (new TextEncoder().encode(JSON.stringify(o.metadata)).length > 1024) throw new Error("KV PUT failed: 413 Metadata too large");
      assert.ok(o.expirationTtl >= 86_400);
      rows.set(k, o.metadata);
    },
    async list({ prefix, cursor }) {
      const all = [...rows.keys()].filter((k) => k.startsWith(prefix)).sort(), from = Number(cursor ?? 0), keys = all.slice(from, from + 1000).map((name) => ({ name, metadata: rows.get(name) }));
      return from + 1000 < all.length ? { keys, list_complete: false, cursor: String(from + 1000) } : { keys, list_complete: true };
    },
  };
  return kv;
}
const rep = (n) => ({ url: `https://example.org/${n}`, at: `2026-12-22T10:00:0${n % 10}.000Z` });
const listed = (kv) => Object.keys(JSON.parse(kv.stored)).sort();

test("the desk (lib/db.ts): two reports at the same instant, then a store that is down", async (t) => {
  const realNow = Date.now;
  t.after(() => { Date.now = realNow; globalThis.__kv = null; });
  const kv = globalThis.__kv = fakeKV({ old: rep(0) });
  const db = await import("../lib/db.ts");
  const later = () => { const at = Date.now() + 61_000; Date.now = () => at; };   // past the isolate's minute
  kv.stale = kv.stored;
  await Promise.all([db.reportElsewhere("P1", "https://example.org/1", "alice"), db.reportElsewhere("P2", "https://example.org/2")]);
  kv.stale = undefined;
  await store().then((s) => s.mergeReports(kv), () => {});
  later();
  assert.deepEqual(Object.keys(await db.getElsewhereReports()).sort(), ["P1", "P2", "old"]);
  assert.equal((await db.getElsewhereReports()).P1.url, "https://example.org/1");
  assert.equal((await db.getElsewhereReports()).P1.by, "alice");
  kv.down = true;
  later();
  assert.deepEqual(await db.getElsewhereReports(), {}, "the desk goes on and decides nothing");
  await db.reportElsewhere("P3", "https://example.org/3").catch(() => {});
  kv.down = false;
  await store().then((s) => s.mergeReports(kv), () => {});
  later();
  assert.deepEqual(Object.keys(await db.getElsewhereReports()).sort(), ["P1", "P2", "P3", "old"], "a failed read erased the list");
  globalThis.__kv = null;
  later();
  assert.deepEqual(await db.getElsewhereReports(), {}, "no store bound");
  await db.reportElsewhere("P4", "https://example.org/4");
});

test("two reports at the same instant: both are in the list after the next cron run", async () => {
  const { mergeReports, saveReport } = await store();
  const kv = fakeKV({ old: rep(0) });
  kv.stale = kv.stored;                       // both read the list before either wrote it
  await Promise.all([saveReport(kv, "P1", rep(1)), saveReport(kv, "P2", rep(2))]);
  kv.stale = undefined;
  assert.equal(listed(kv).length, 2, "the last writer erased the other, as before this change");
  assert.equal(await mergeReports(kv), 1);
  assert.deepEqual(listed(kv), ["P1", "P2", "old"]);
  assert.deepEqual(JSON.parse(kv.stored).P1, rep(1));
  const writes = kv.writes;
  assert.equal(await mergeReports(kv), 0);
  assert.equal(kv.writes, writes, "nothing missing: nothing written");
});

test("a list that cannot be read is never rewritten: the report is kept, and so are the others", async () => {
  const { mergeReports, saveReport } = await store();
  const kv = fakeKV({ old: rep(0), older: rep(1) });
  kv.down = true;
  assert.equal(await saveReport(kv, "P1", rep(2)), null);
  await assert.rejects(mergeReports(kv));
  kv.down = false;
  assert.deepEqual(listed(kv), ["old", "older"]);
  await mergeReports(kv);
  assert.deepEqual(listed(kv), ["P1", "old", "older"]);
});

test("a refused write of the list loses nothing, and the first report of a problem is kept", async () => {
  const { mergeReports, saveReport } = await store();
  const kv = fakeKV({ old: rep(0) });
  kv.busy = 1;
  assert.deepEqual(Object.keys(await saveReport(kv, "P1", rep(1))), ["old", "P1"]);
  assert.deepEqual(listed(kv), ["old"]);
  await mergeReports(kv);
  assert.deepEqual(listed(kv), ["P1", "old"]);
  await saveReport(kv, "old", { ...rep(9), url: "http://www.example.org/0/" });
  assert.deepEqual(JSON.parse(kv.stored).old, rep(0));
  assert.equal(kv.rows.size, 1, "a link already in the list takes no write");
});

test("more than a page of rows, a very long url, the recovered reports, and no list at all", async () => {
  const { mergeReports, rowKey, saveReport } = await store();
  const kv = fakeKV({ old: rep(0) });
  const long = "https://example.org/" + "é".repeat(380);
  await saveReport(kv, "Long", { url: long, at: rep(1).at });
  assert.ok(long.startsWith(JSON.parse(kv.stored).Long.url), "cut like its row, so the cron does not add it twice");
  assert.equal(await mergeReports(kv), 0);
  for (let i = 0; i < 2100; i++) kv.rows.set(rowKey(`N${i}`, rep(i).url), rep(i));
  kv.rows.set(rowKey("broken", "x"), null);
  assert.equal(await mergeReports(kv, [{ problem: "Lost", ...rep(3) }, { problem: "old", ...rep(0) }]), 2101);
  assert.ok(!listed(kv).includes("broken") && listed(kv).includes("Lost"));
  assert.deepEqual(JSON.parse(kv.stored).old, rep(0));
  // an empty answer for the list: the report is kept in its row, and thousands of others are not replaced by it
  const none = fakeKV(null);
  assert.equal(await saveReport(none, "P1", rep(1)), null);
  await assert.rejects(mergeReports(none, [{ problem: "Lost", ...rep(3) }]), /is empty/);
  assert.equal(none.stored, null);
  assert.equal(none.rows.size, 1);
});

test("a second report with another link is kept after the first was cleared, and is decided on its own", async () => {
  const { MAX_LINKS, mergeReports, openReport, openReports, saveReport } = await store();
  const kv = fakeKV({ P: rep(1) });
  const cleared = { P: { reason: "another statement", date: "2026-12-22", urls: ["https://example.org/1"] } };
  const now = () => openReports(JSON.parse(kv.stored), cleared);
  assert.deepEqual(now(), {}, "cleared: the desk hands it out again");
  await saveReport(kv, "P", rep(2));
  assert.equal(await mergeReports(kv), 0);
  assert.deepEqual(JSON.parse(kv.stored).P, { ...rep(1), more: [rep(2)] });
  assert.deepEqual(now(), { P: rep(2) }, "off the desk again, with the link that is not decided");
  cleared.P.urls.push("https://example.org/2");
  assert.deepEqual(now(), {});
  cleared.P.urls.shift();
  assert.deepEqual(now(), { P: rep(1) }, "a decision taken back: the report counts again");
  delete cleared.P;
  assert.equal(now().P.url, "https://example.org/1");
  // the entries of 28 Nov name no link: they clear what was reported up to that day, and nothing later
  const old = { date: "2026-12-22" };
  assert.equal(openReport({ ...rep(1), more: [rep(2)] }, old), null);
  assert.deepEqual(openReport({ ...rep(1), more: [{ url: "https://example.org/3", at: "2026-12-23T00:00:00.000Z" }] }, old).url, "https://example.org/3");
  // two other links at the same instant: the erased one comes back beside the first
  kv.stale = kv.stored;
  await Promise.all([saveReport(kv, "P", rep(4)), saveReport(kv, "P", rep(5))]);
  kv.stale = undefined;
  await mergeReports(kv);
  assert.deepEqual(JSON.parse(kv.stored).P.more.map((r) => r.url).sort(), [2, 4, 5].map((n) => rep(n).url));
  for (let i = 10; i < 60; i++) await saveReport(kv, "P", rep(i));
  assert.equal(JSON.parse(kv.stored).P.more.length, MAX_LINKS - 1);
  assert.equal(await mergeReports(kv), 0, "past the limit the cron does not write at every run");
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
