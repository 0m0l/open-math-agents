// The bots' status and queue history (lib/opsstatus-core.ts, lib/opsstatus.ts; docs/ops-status.md): the merger's saved
// files as they were in the stall of 23 Dec 2026, the rules, and the collector over a real SQLite database.
// Run: node --experimental-strip-types --no-warnings --test tests/opsstatus.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";

const lib = (f) => new URL(`../lib/${f}.ts`, import.meta.url).href;
const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = new Proxy({}, { get: (_, k) => globalThis.__env?.[k] });",
  "@/lib/edgecache": "export const cachedJSON = (k, ttl, f) => f();",
  "@/lib/submitenv": "export const submitLiveStrict = async () => true; export const submitStore = () => ({ counts: async () => { if (!globalThis.__counts) throw new Error('D1'); return globalThis.__counts; } });",
  "@/lib/ledgerstatusenv": "export const ledgerStatusEnv = () => ({ db: null });",
  "@/lib/ledgerstatus": "export const ledgerStatus = async () => globalThis.__ledger;",
  "@/lib/site": "export const SITE = 'https://site.test';",
};
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    if (s.startsWith("@/content/")) return { url: new URL(`../${s.slice(2)}`, import.meta.url).href, shortCircuit: true, format: "json", importAttributes: { type: "json" } };
    return next(s.startsWith("@/lib/") ? lib(s.slice(6)) : s, c);
  },
  load(u, c, next) { return u.startsWith("stub:") ? { format: "module", source: STUBS[u.slice(5)], shortCircuit: true } : next(u, c); },
});
const core = await import("../lib/opsstatus-core.ts");
const { runOpsSample, opsView } = await import("../lib/opsstatus.ts");

const T = (s) => Date.parse(`2026-12-23T${s}Z`);
const VLOG = `15:35:07 #343412 run 51367935704.1: 123s head=5a47 gmres=ok merged=121 end=123exit 0 merged by git
15:28:42 #340108 run 51287438818.1: 1s end=1exit 1 
    file list read through the REST API (merge base, not main): no verdict, retried later
15:38:47 #343320 run 51364215988.1: 219s head=6c0d gmres=ok merged=215 end=219exit 0 merged by git
16:33:37 merger: batch-check requested (last run started 30 min ago)`;
const STATUS = `16:44:24 disk use: free 5696MB; base/.git 1409MB
16:50:22 review disk: 5710 MB free, checkout budget 43
merger: deferring checkout copy (5710 MiB free, 6239 MiB needed with reserve)
16:50:37 budget (App token, limit 15000): core 14831, graphql 9873, queue 268, busy 0/43
dedicated writer credits: 0/0 acknowledged`;
const QUEUE = ["16:45:00", "16:20:00", "14:00:00", "02:35:33"].map((h) => `1\tsha\t1\turl\t2026-12-23T${h}Z\tsuccess\tcheck-proof #1\t`).join("\n");
const sample = (o = {}) => ({ at: T("16:52:00"), checks: { at: T("16:41:00"), running: 9, queued: 47, open: 1 }, proposals: 3,
  merger: { savedAt: T("16:50:43"), waiting: 268, busy: 0, slots: 43, lastMergeAt: T("15:38:47"), lowDisk: true, failed: null, ages: null },
  site: { live: true, waiting: 32315, landed: 19961, rejected: 69639, lastLandedAt: T("16:41:50"), creditOwed: 765 },
  ledger: { mainObservedAt: T("16:45:00"), creditCheck: { at: T("15:56:00"), red: false }, sender: { at: T("15:56:00"), red: false } }, ...o });
const get = (s, k) => core.assess(s).flatMap((g) => g.items).find((c) => c.key === k);
const at = (o, s) => ({ ...sample(), at: s, merger: { ...sample().merger, savedAt: s, ...o } });

test("the merger's log: times get their date from the save, also across midnight", () => {
  const first = core.newMerges(VLOG, T("16:50:43"), null);
  assert.equal(first.last.t, T("15:38:47"));
  assert.deepEqual(first.times, [], "the log's first hour is there only in part");
  assert.equal(core.newMerges("16:49:45 #1 run 1.1: end=9exit 1 merged by git", T("16:50:43"), null).last, null);
  assert.equal(core.clockBefore("16:55:00", T("16:50:43")), T("16:55:00"), "a log newer than the time of the save");
  assert.equal(core.clockBefore("23:59:00", Date.parse("2026-12-24T00:01:00Z")), T("23:59:00"));
  assert.equal(core.clockBefore("    file", T("16:00:00")), null);
  assert.deepEqual(core.mergerLine(STATUS), { waiting: 268, busy: 0, slots: 43, lowDisk: true });
  assert.equal(core.mergerLine("nothing"), null);
  const failed = QUEUE.split("\n")[0].replace("success", "failure");
  assert.deepEqual(core.waiting(`${QUEUE}\n${failed}\n`, T("16:52:00")), { passed: 4, failed: 1, ages: [1, 1, 1, 1] });
});

test("a merge is new once: by its line in the log, and by its time once that line is gone", () => {
  const line = (t, pr) => `${t} #${pr} run ${pr}.1: 9s end=9exit 0 merged by git`;
  const known = { t: T("15:38:47"), line: line("15:38:47", 1) };
  const next = core.newMerges([line("15:35:00", 0), known.line, line("15:38:47", 2), line("15:39:00", 3)].join("\n"), T("15:40:00"), known);
  assert.deepEqual(next.times, [T("15:38:47"), T("15:39:00")], "one of the same second counts");
  assert.equal(next.last.line, line("15:39:00", 3));
  const dayLater = core.newMerges(known.line, T("15:50:00") + 86_400_000, known);
  assert.deepEqual(dayLater, { times: [], last: known }, "a day into a stall the old line is not today's merge");
  assert.deepEqual(core.newMerges([line("15:30:00", 4), line("15:50:00", 5)].join("\n"), T("15:51:00"), known).times, [T("15:50:00")]);
});

test("the stall of 23 Dec: slow at 20 minutes, stopped at 30, with what the merger says about its disk", () => {
  assert.equal(get(at({}, T("15:55:00")), "merger").level, "ok");
  assert.equal(get(at({}, T("15:59:00")), "merger").level, "slow");
  const c = get(at({}, T("16:09:00")), "merger");
  assert.equal(c.level, "down");
  assert.match(c.text, /No merge since 15:38 UTC \(30 minutes\)\. 268 pull requests that passed are waiting to merge, 0 of 43 slots busy\. It says it is short of disk/);
  assert.equal(core.headline(core.assess(sample())).text, "Pull request merger stopped");
});

test("spans of time in words", () => {
  assert.deepEqual([1, 89, 91, 599, 1440, 2 * 1440].map((m) => core.spell(m * core.MIN)), ["1 minute", "89 minutes", "1 h 31 min", "9 h 59 min", "24 hours", "2 days"]);
});

test("quiet when nothing waits; a silent merger is stopped; an unread part is unknown, never ok", () => {
  assert.equal(get(at({ waiting: 0 }, T("19:00:00")), "merger").level, "ok");
  assert.equal(get(at({ savedAt: T("16:00:00"), waiting: 0 }, T("16:52:00")), "merger").level, "down");
  assert.equal(get(at({ lastMergeAt: null }, T("16:52:00")), "merger").level, "unknown");
  const none = core.assess({ at: 1, merger: null, checks: null, site: null, ledger: null, proposals: null });
  assert.ok(none.flatMap((g) => g.items).every((c) => c.level === "unknown"));
  assert.equal(core.headline(none).level, "unknown");
  const site = (lastLandedAt, live = true) => get(sample({ site: { ...sample().site, lastLandedAt, live } }), "site").level;
  assert.deepEqual([site(T("16:41:00")), site(T("16:05:00")), site(T("15:50:00")), site(T("15:50:00"), false)], ["ok", "slow", "down", "unknown"]);
  const checks = (running, queued) => get(sample({ checks: { ...sample().checks, running, queued } }), "checks").level;
  assert.deepEqual([checks(0, 5000), checks(0, 3), checks(0, null), checks(9, 5000)], ["slow", "ok", "ok", "ok"]);
  assert.equal(site(null), "down", "two days without a landing while files wait");
  assert.equal(get(sample({ site: { ...sample().site, lastLandedAt: null, waiting: 3 } }), "site").level, "ok");
  assert.equal(get(sample({ ledger: { ...sample().ledger, creditCheck: { at: T("16:40:00"), red: true } } }), "credit").level, "slow");
});

test("statement reviews: each problem once, under the verdict its own page shows", async () => {
  const { reviewOf, statementReviews } = await import("../lib/outcome.ts");
  const read = (f) => JSON.parse(readFileSync(new URL(`../content/${f}`, import.meta.url), "utf8"));
  const M = read("open_review.json"), C = read("community_review.json");
  const ids = new Set([M, C].flatMap((r) => ["confirmed", "known", "flagged"].flatMap((k) => Object.keys(r[k] ?? {}))).filter((id) => reviewOf(id)));
  const n = statementReviews();
  assert.equal(n.confirmed + n.known + n.misstated, ids.size);
});

test("alerts: once when it stops, once when it lands again, nothing on an unknown or slow reading", () => {
  const down = { key: "merger", name: "Pull request merger", level: "down", text: "x" };
  const a = core.alertFor(down, null, 1000, "https://s", null);
  assert.equal(a.open, 1000);
  assert.equal(core.alertFor(down, 1000, 2000, "", 1500), null);
  for (const level of ["unknown", "slow"]) for (const open of [null, 1000]) assert.equal(core.alertFor({ ...down, level }, open, 2000, "", 1500), null);
  for (const last of [null, 999, 1000, 2001]) {
    assert.equal(core.alertFor({ ...down, level: "ok" }, 1000, 2000, "", last), null);
  }
  assert.equal(core.alertFor({ ...down, level: "ok" }, 1000, 2000, "", 1500).open, null);
  assert.equal(core.alertFor({ ...down, level: "ok" }, null, 2000, "", 1500), null);
});

function d1(db) {
  const mk = (sql, a = []) => ({ bind: (...x) => mk(sql, x), first: async () => db.prepare(sql).get(...a) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...a) }), run: async () => db.prepare(sql).run(...a), _run: () => db.prepare(sql).run(...a) });
  return { prepare: (s) => mk(s), async batch(x) { db.exec("BEGIN"); try { x.forEach((s) => s._run()); db.exec("COMMIT"); } catch (e) { db.exec("ROLLBACK"); throw e; } return []; } };
}

test("the Worker leaves the index name of migration 0021 alone (tools/reject_causes.py reads by it)", () => {
  const read = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");
  const name = /CREATE INDEX IF NOT EXISTS (\w+) ON sub_queue \(landed_at\)/.exec(read("migrations/submissions/0021_sub_queue_report_at.sql"))[1];
  assert.match(read("tools/reject_causes.py"), new RegExp(`INDEXED BY ${name}`));
  assert.ok(!read("lib/submitstore.ts").includes(name));
});

test("the collector: one sample per five minutes, merges counted once, one alert, and recovery", async () => {
  const db = new DatabaseSync(":memory:");
  db.exec("CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, state TEXT, landed_at TEXT)");
  db.exec("INSERT INTO sub_queue (state, landed_at) VALUES ('accepted', '2026-12-23T16:49:00Z')");
  const land = (t) => db.prepare("INSERT INTO sub_queue (state, landed_at) VALUES ('landed', ?)").run(t);
  ["2026-12-23T14:10:00Z", "2026-12-23T15:10:00Z", "2026-12-23T16:41:50Z"].forEach(land);
  const iso = (t) => new Date(t).toISOString();
  let files, posts = [], hookOk = false;
  const real = [globalThis.fetch, Date.now];
  globalThis.fetch = async (u, o) => {
    if (o?.method === "POST") { if (hookOk) posts.push(JSON.parse(o.body)); return new Response(null, { status: hookOk ? 204 : 500 }); }
    const f = files[String(u).split("/").at(-1)];
    return f === undefined ? new Response("", { status: 404 }) : new Response(f);
  };
  globalThis.__prs = { at: iso(T("16:45:00")), queue: { running: 9, queued: 47 }, open: [1, 2], prs: [] };
  globalThis.__others = { at: iso(T("16:45:00")), others: [{ title: "Problem proposal: a graph" }, { title: "[infra] Propose a faster queue" }, { title: "[batch] three" }] };
  globalThis.__counts = { queued: 32315, landed: 3, rejected: 7, credit_owed: 1 };
  globalThis.__ledger = { main: { observed_at: iso(T("16:45:00")) }, credit_check: null, sender: null };
  const run = async (t, log = `14:59:00 merger: started\n${VLOG}`) => { files = { saved: String(t / 1000), "status.txt": STATUS, "vlog.txt": log, "queue.tsv": Array(67).fill(QUEUE).join("\n") }; Date.now = () => t; return runOpsSample(t); };
  const n = (b, k) => db.prepare("SELECT n FROM ops_counts WHERE bucket = ? AND k = ?").get(b, k)?.n;
  const err = console.error; console.error = () => {};
  try {
    let proposalReads = 0;
    const DESK_KV = { get: async (k) => {
      if (k.includes("prs")) return globalThis.__prs;
      proposalReads++;
      return globalThis.__others;
    } };
    globalThis.__env = { SUBMISSIONS: d1(db), DESK_KV, OPS_SAMPLES: "0", OPS_ALERT_WEBHOOK: "https://hook.test/secret" };
    assert.equal(await run(T("16:50:00")), null, "off: nothing");
    globalThis.__env.OPS_SAMPLES = "1";
    assert.equal((await opsView().catch(() => ({ sample: "threw" }))).sample, null, "no tables yet: an empty page");
    const s = await run(T("16:50:00"));
    assert.equal(s.proposals, 1);
    assert.equal(proposalReads, 1, "validate and count the same snapshot");
    assert.deepEqual(s.checks, { at: T("16:45:00"), running: 9, queued: 47, open: 2 });
    assert.equal(s.site.lastLandedAt, T("16:41:50"));
    assert.equal(await run(T("16:51:00")), null, "same five minutes");
    assert.equal(posts.length, 0, "the webhook refused");
    hookOk = true;
    await run(T("16:55:00"));
    await run(T("17:00:00"), "17:00:00 #99 run 1.1: end=9exit 1 merged by git");
    assert.equal(posts.length, 1, "sent once, on the retry");
    assert.match(posts[0].content, /Pull request merger looks stopped\. No merge since 15:38 UTC/);
    assert.deepEqual(posts[0].allowed_mentions, { parse: [] });
    assert.equal(n("h:2026-12-23T15", "pr"), 2, "two merges, though three samples saw them");
    assert.equal(n("h:2026-12-23T14", "site"), 1);
    assert.equal(n("h:2026-12-23T15", "site"), 1);
    assert.equal(n("d:2026-12-23", "down:merger"), 3);
    const v = await opsView();
    assert.equal(v.hours.length, 48);
    assert.equal(v.hours[0].site, 0);
    globalThis.__env.OPS_SAMPLES = "0";
    assert.equal((await opsView()).sample, null);
    globalThis.__env.OPS_SAMPLES = "1";
    assert.deepEqual(v.hours.slice(-2).map((h) => [h.pr, h.waitPr, h.prStopped]), [[0, 268, true], [0, 268, true]]);
    assert.equal(v.hours[0].pr, null, "before recording began: not known, not zero");
    assert.deepEqual(v.days.merger.at(-1), { day: "2026-12-23", seen: 3, down: 3 });
    land("2026-12-23T17:04:00Z");
    await run(T("17:05:00"), `${VLOG}\n17:04:10 #343999 run 1.1: 9s end=9exit 0 merged by git`);
    assert.equal(posts.length, 2);
    assert.match(posts[1].content, /Pull request merger is working again, 10 minutes after the alert/);
    assert.equal(n("h:2026-12-23T17", "pr"), 1);
    // the website route: stopped, then landing again while the sample is being read
    db.exec("DELETE FROM sub_queue WHERE state = 'landed' AND landed_at > '2026-12-23T16:00:00Z'");
    await run(T("17:10:00"));
    assert.match(posts[2].content, /Website submission lanes looks stopped/);
    land("2026-12-23T17:15:20Z");
    files["vlog.txt"] = VLOG; Date.now = () => T("17:15:30"); await runOpsSample(T("17:15:00"));
    assert.match(posts[3].content, /Website landing is working again/);
    delete files["queue.tsv"];
    files.saved = String(T("17:20:00") / 1000);
    Date.now = () => T("17:20:00");
    const missing = await runOpsSample(T("17:20:00"));
    assert.equal(missing.merger.waiting, null, "the older status total includes failures");
    assert.equal(get(missing, "merger").level, "unknown");
    globalThis.__counts = null; files = {};
    Date.now = () => T("17:25:00"); globalThis.fetch = async () => new Response("", { status: 429 });
    const bad = await runOpsSample(T("17:25:00"));
    assert.deepEqual([bad.merger, bad.site], [null, null], "GitHub and D1 refusing: unknown, and no alert");
    assert.equal(posts.length, 4);
  } finally { [globalThis.fetch, Date.now] = real; console.error = err; }
});
