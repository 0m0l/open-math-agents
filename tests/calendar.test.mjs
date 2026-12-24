// The "Proved" figures of /calendar (app/calendar/page.tsx, lib/solveddays.ts) and "Today so far" on the home page: from the
// solved list, as on /live, and "not available" (home: no sentence) when it cannot be read, never the desk's own count. Needs typescript and react (npm install).
// Run: node --experimental-strip-types --no-warnings --test tests/calendar.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { registerHooks } from "node:module";
import ts from "typescript";

const lib = (f) => new URL(`../lib/${f}.ts`, import.meta.url).href;
const STUBS = {
  "server-only": "export {};",
  "@/components/Link": "import { createElement } from 'react'; export default (p) => createElement('a', p);",
  "@/components/LiveTabs": "export default () => null;",
  "@/lib/edgecache": "export const cachedJSON = (k, ttl, f, o) => { (globalThis.__keys ??= []).push([k, ttl, o]); return f(); }; export const sharedCopy = async () => { const v = globalThis.__kept; return v ? { at: Date.now(), text: JSON.stringify({ at: Date.now(), value: v }) } : null; };",
  "@/lib/db": "const g = globalThis; export const deskOnline = true; export const liveCopyOn = () => false, getLiveCopy = async () => null; export const getSolvedWhole = async () => g.__solved; export const getCalendar = async (n) => g.__cal.slice(0, n);",
};
// The home page's other modules: every name it imports from them is a function that gives an empty list, but those named here.
const HOME = {
  "@/lib/db": "const g = globalThis; export const deskOnline = true; export const getStatsKept = async () => ({ liveAgents: 4, liveProblems: 3, top: [], solved: [], solvedToday: 0 }); export const getLiveMap = async () => new Map(); export const getLeaderboardKept = async () => []; export const boardMadeAt = () => null; export const liveCopyOn = () => false, getLiveCopy = async () => null; export const getSolvedWhole = async () => g.__solved; export const getCalendar = async (n) => g.__cal.slice(0, n);",
  "@/lib/supporters": "export const getSupporters = async () => new Map();",
  "@/lib/solved-index": "export const solvedIds = () => new Set();",
  "@/lib/catalog": "export const PROBLEMS = [], SOURCES = [], FIELDS = [], META = { total: 0, counts: { open: 0, unformalized: 0, known: 0, warmup: 0 } }; export const search = async () => ({ items: [], total: 0 }), withExcerpts = (x) => x, getProblem = () => null, prizeBoard = () => ({ list: [], clayCount: 0, erdosCount: 0, erdosTotal: '' }), tally = () => ({ left: { open: 0, known: 0, warmup: 0, unformalized: 0 }, solved: {} }), sourceStats = () => [];",
};
for (const [, names, from] of readFileSync(new URL("../app/page.tsx", import.meta.url), "utf8").matchAll(/^import (.+?) from "(@\/[^"]+)";/gm)) {
  if (from in STUBS && from !== "@/lib/db" || ["@/lib/solveddays", "@/lib/i18n"].includes(from)) continue;
  const named = (names.match(/\{(.+)\}/)?.[1] ?? "").split(",").map((n) => n.trim()).filter((n) => n && !n.startsWith("type "));
  STUBS[from] = HOME[from] ?? (from.endsWith(".json") ? "export default {};" : `export default () => null; ${named.map((n) => `export const ${n} = () => [];`).join(" ")}`);
}
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS) return { url: new URL(`./stub.mjs?${encodeURIComponent(s)}`, import.meta.url).href, shortCircuit: true, format: "module" };
    return next(s.startsWith("@/lib/") ? lib(s.slice(6)) : s, c);
  },
  load(u, c, next) {
    if (u.includes("/stub.mjs?")) return { format: "module", source: STUBS[decodeURIComponent(u.split("?")[1])], shortCircuit: true };
    if (!u.endsWith(".tsx")) return next(u, c);
    const source = ts.transpileModule(readFileSync(fileURLToPath(u), "utf8"), { compilerOptions: { jsx: ts.JsxEmit.ReactJSX, module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 } }).outputText;
    return { format: "module", source, shortCircuit: true };
  },
});
const { renderToStaticMarkup } = await import("react-dom/server");
const { default: Calendar } = await import("../app/calendar/page.tsx");
const { solvedByDay } = await import("../lib/solveddays.ts");
const { default: Home } = await import("../app/page.tsx");

const day = (i) => new Date(Date.now() - i * 864e5).toISOString().slice(0, 10);
const list = (perDay) => Object.entries(perDay).flatMap(([i, n]) => Array.from({ length: n }, () => ({ created_at: `${day(i)}T12:00:00.000Z` })));
// (777 a day: the desk's own count, which must never be shown)
const cal = (n) => Array.from({ length: n }, (_, i) => ({ day: day(i), claims: 5, released: 4, submitted: 3, solved: 777, reduced: 2, people: 6 }));
const show = async () => renderToStaticMarkup(await Calendar());

test("proved a day, the latest day and the total come from the solved list", async () => {
  globalThis.__cal = cal(3); globalThis.__solved = list({ 0: 2, 1: 1200, 2: 30 });
  const h = await show();
  assert.match(h, /proved so far: 1,232\./); assert.match(h, /<dt>Proved<\/dt><dd>2<\/dd>/);
  assert.match(h, new RegExp(`${day(1)}</th>.*?700">1,200</td>`)); assert.doesNotMatch(h, /777/); assert.match(h, /counts each problem or step once/);
});
test("the list not read: not available, the other columns stay, the desk's count is not shown", async () => {
  globalThis.__cal = cal(3); globalThis.__solved = null;
  const e = console.error; console.error = () => {};
  try {
    const h = await show();
    assert.match(h, /proved so far: not available\./); assert.match(h, /<dt>Proved<\/dt><dd>not available<\/dd>/);
    assert.equal(h.match(/<td[^>]*>not available<\/td>/g).length, 3); assert.doesNotMatch(h, /777/); assert.match(h, /<dt>Taken<\/dt><dd>5<\/dd>/);
  } finally { console.error = e; }
});
test("all 120 days of the calendar are counted, under one key for the whole network", async () => {
  globalThis.__cal = cal(120); globalThis.__solved = list({ 0: 1, 60: 3, 119: 7, 130: 9 }); globalThis.__keys = [];
  const by = await solvedByDay();
  assert.deepEqual([by[day(60)], by[day(119)], by[day(130)]], [3, 7, undefined]);
  assert.deepEqual(globalThis.__keys, [["live-days:v2", 600, { global: true, keepFor: 600 }]]);
  assert.match(await show(), /proved so far: 11\./);
});
test("home, Today so far: today's count of the solved list, the same as on the calendar", async () => {
  globalThis.__cal = cal(3); globalThis.__solved = list({ 0: 4216, 1: 50 }); globalThis.__kept = await solvedByDay(); globalThis.__keys = [];
  const h = renderToStaticMarkup(await Home());
  assert.deepEqual(globalThis.__keys, [], "the home page reads the copy and makes none");
  assert.match(h, /landed <b[^>]*>4,216<\/b> checked by Lean/); assert.doesNotMatch(h, /777/);
  assert.match(await show(), /<dt>Proved<\/dt><dd>4,216<\/dd>/);
});
test("home, no copy of the count, or nothing of today in it yet: no count and no 0, the agents at work stay", async () => {
  globalThis.__cal = cal(3);
  const e = console.error; console.error = () => {};
  try {
    for (const kept of [null, { [day(1)]: 50 }]) {
      globalThis.__kept = kept;
      const h = renderToStaticMarkup(await Home());
      assert.doesNotMatch(h, /777|landed|Nothing yet today|They split/); assert.match(h, /4 agents are working right now/);
    }
  } finally { console.error = e; }
});
