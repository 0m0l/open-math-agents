// The state of the system, part by part (lib/parts-core.ts; docs/ops-status.md): nothing old, unread or missing is ever
// shown as working, and outages come only from what was recorded.
// Run: node --experimental-strip-types --no-warnings --test tests/parts.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
registerHooks({ resolve: (s, c, next) => next(s.startsWith("@/lib/") ? new URL(`../lib/${s.slice(6)}.ts`, import.meta.url).href : s, c) });
const { partsOf, headOf, paceOf, paceText, drain, about, trend, outages } = await import("../lib/parts-core.ts");

const M = 60_000, H = 60 * M, NOW = Date.parse("2026-12-24T15:35:00Z");
const report = (ago, more = {}) => ({ at: NOW - ago, red: false, unread: false, bad: null, ...more });
const sample = (more = {}) => ({
  at: NOW - 3 * M, checks: { at: NOW - 3 * M, running: 5, queued: 2, open: null },
  merger: { savedAt: NOW - 4 * M, waiting: 3, busy: 1, slots: 4, lowDisk: false, failed: 0, lastMergeAt: NOW - 5 * M, ages: [3, 0, 0, 0] },
  site: { live: true, waiting: 100, landed: 10, rejected: 5, lastLandedAt: NOW - 6 * M, creditOwed: 7 },
  ledger: { mainObservedAt: NOW - 5 * M, creditCheck: report(10 * M), sender: report(10 * M) }, proposals: 0, ...more,
});
const desk = { n: 9, problems: 8, at: NOW - M };
const parts = (s, o = {}) => Object.fromEntries(partsOf(s, NOW, { desk, mail: { on: false, accepted: false }, ...o }).map((p) => [p.key, p]));

test("all read and fresh: working, and every part says how old it is", () => {
  const p = parts(sample());
  for (const k of ["web", "desk", "intake", "checks", "merger", "site", "credit", "sender", "main"]) { assert.equal(p[k].level, "ok", `${k}: ${p[k].text}`); assert.ok(p[k].at <= NOW && p[k].at > NOW - H, k); }
  assert.equal(p.mail.level, "off"); assert.equal(headOf(Object.values(p)).level, "ok");
});
test("nothing read, or a reading too old: not known, never working", () => {
  for (const s of [null, sample({ at: NOW - 3 * H })]) {
    const p = parts(s, { desk: null });
    for (const [k, x] of Object.entries(p)) if (k !== "web" && k !== "mail") assert.equal(x.level, "unknown", k);
    assert.equal(headOf(Object.values(p)).level, "unknown");
  }
});
test("a report 13 hours old is not known, with its age, and is not called slow", () => {
  const old = report(13 * H), p = parts(sample({ ledger: { mainObservedAt: NOW - 5 * M, creditCheck: old, sender: old } }));
  for (const k of ["credit", "sender"]) { assert.equal(p[k].level, "unknown"); assert.match(p[k].text, /last report is 13 hours old/); assert.equal(p[k].at, old.at); }
  assert.equal(headOf(Object.values(p)).level, "unknown");
});
test("a run that could not read its sources checked nothing; one that found lines says so", () => {
  const run = (r) => parts(sample({ ledger: { mainObservedAt: NOW - 5 * M, creditCheck: r, sender: report(M) } })).credit;
  assert.equal(run(report(M, { red: true, unread: true })).level, "unknown"); assert.match(run(report(M, { red: true, unread: true })).text, /checked nothing/);
  assert.equal(run(report(M, { red: true, bad: 3 })).level, "slow"); assert.match(run(report(M, { red: true, bad: 3 })).text, /3 lines to look at/);
  assert.equal(run(null).level, "unknown");
});
test("the desk's count from an old answer is not a sign that it works", () => {
  assert.equal(parts(sample(), { desk: { ...desk, at: NOW - 3 * H } }).desk.level, "unknown");
  assert.equal(parts(sample(), { desk: null }).desk.at, null);
});
const hour = (i, more = {}) => ({ at: Math.floor(NOW / H) * H - i * H, pr: 100, site: 10, waitPr: 5, waitSite: 50, doneSite: null, ...more });
const hours = (n, f = () => ({})) => Array.from({ length: n }, (_, j) => hour(n - 1 - j, f(n - 1 - j)));
test("speed: the last full hour against the median, and no word on it with few hours", () => {
  const p = paceOf(hours(20, (i) => (i === 0 ? { pr: 1 } : i === 1 ? { pr: 40 } : {})), (h) => h.pr, NOW);
  assert.deepEqual([p.last, p.usual, p.hours], [40, 100, 18]); assert.equal(paceText(p), "60% slower than usual.");
  assert.equal(paceOf(hours(8), (h) => h.pr, NOW).usual, null);
  assert.equal(paceText(paceOf(hours(20, (i) => (i === 1 ? { pr: null } : {})), (h) => h.pr, NOW)), "The last hour was not recorded.");
});
test("speed: usual only within 15 percent", () => {
  const say = (last) => paceText(paceOf(hours(20, (i) => (i === 1 ? { pr: last } : {})), (h) => h.pr, NOW));
  assert.equal(say(71), "29% slower than usual."); assert.equal(say(84), "16% slower than usual."); assert.equal(say(85), "About as fast as usual.");
  assert.equal(say(115), "About as fast as usual."); assert.equal(say(116), "16% faster than usual."); assert.equal(say(0), "100% slower than usual.");
});
test("the merger's note on its disk stays internal; emails follow the settings and do not change the headline", () => {
  const m = sample(); m.merger.lowDisk = true; const p = parts(m); assert.equal(p.merger.level, "ok"); assert.ok(!/disk/i.test(JSON.stringify(p)));
  const on = parts(sample(), { mail: { on: true, accepted: true } }), some = parts(sample(), { mail: { on: true, accepted: false } });
  assert.equal(on.mail.level, "on"); assert.match(on.mail.text, /All three are switched on/); assert.match(some.mail.text, /accepted proofs is not/); assert.match(p.mail.text, /no email now/);
  assert.equal(headOf(Object.values(on)).level, "ok");
});
test("waiting time only from a pace that was recorded for three hours", () => {
  assert.equal(drain(hours(20), 500), null); assert.equal(drain(hours(20, (i) => (i < 3 ? { doneSite: 100 - i } : {})), 500), null);
  const d = drain(hours(20, (i) => (i < 6 ? { doneSite: 1000 - i * 100 } : {})), 500);
  assert.deepEqual([d.perHour, d.hours], [100, 5]); assert.equal(drain(hours(20, () => ({ doneSite: 7 })), 500), null);
  assert.equal(about(5), "about 5 hours"); assert.deepEqual(trend(hours(48), (h) => h.waitSite, 40), { change: -10, over: 24 });
});
test("outages: joined hours, day totals without what the hours already say, and holes of the record", () => {
  const h0 = Math.floor(NOW / H) * H, hs = hours(48, (i) => (i > 30 ? { waitPr: null, waitSite: null, pr: null, site: null } : i === 10 || i === 9 ? { waitPr: null, waitSite: null } : {}));
  const days = { site: [{ day: "2026-12-20", seen: 200, down: 6 }, { day: "2026-12-24", seen: 100, down: 5 }] };
  const { list, since } = outages({ hours: hs, days, stops: [{ key: "site", at: h0 - 3 * H, n: 2 }, { key: "site", at: h0 - 2 * H, n: 3 }] }, NOW, { site: "Landing" });
  const run = list.find((o) => o.name === "Landing" && !o.day); assert.deepEqual([run.from, run.to, run.minutes], [h0 - 3 * H, h0 - H, 25]);
  assert.deepEqual(list.filter((o) => o.day).map((o) => o.minutes), [30], "24 Dec is said by its hours");
  const gap = list.find((o) => o.minutes === null); assert.deepEqual([gap.from, gap.to], [h0 - 10 * H, h0 - 8 * H]);
  assert.equal(since, Date.parse("2026-12-20T00:00:00Z"));
  assert.deepEqual(outages({ hours: [], days: {} }, NOW, {}), { list: [], since: null });
});
