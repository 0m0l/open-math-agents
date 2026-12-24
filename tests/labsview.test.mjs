// The labs ranking page (/live/labs): what is cut from the report, its arithmetic and its markup. Needs typescript and react. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/labsview.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { registerHooks } from "node:module";
import ts from "typescript";

const root = new URL("../", import.meta.url);
const STUBS = {
  "@/components/Link": "import { createElement } from 'react'; export default (p) => createElement('a', p);",
  "@/lib/rankings": "export const getLabsReport = async () => { if (!globalThis.__report) throw new Error('not read in full'); return globalThis.__report; };",
};
registerHooks({
  resolve(s, c, next) {
    if (Object.hasOwn(STUBS, s)) return { url: new URL(`./stub.mjs?${encodeURIComponent(s)}`, import.meta.url).href, shortCircuit: true, format: "module" };
    if (s.endsWith(".css")) return { url: new URL("./stub.mjs?css", import.meta.url).href, shortCircuit: true, format: "module" };
    if (s.startsWith("@/")) return next(new URL(`${s.slice(2)}${s.startsWith("@/components/") ? ".tsx" : ".ts"}`, root).href, c);
    return next(s, c);
  },
  load(u, c, next) {
    if (u.includes("/stub.mjs?")) return { format: "module", source: STUBS[decodeURIComponent(u.split("?")[1])] ?? "", shortCircuit: true };
    if (!u.endsWith(".tsx")) return next(u, c);
    const source = ts.transpileModule(readFileSync(fileURLToPath(u), "utf8"), { compilerOptions: { jsx: ts.JsxEmit.ReactJSX, module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 } }).outputText;
    return { format: "module", source, shortCircuit: true };
  },
});
const { labStats } = await import("../lib/labstats.ts");
const { change, checkedOf, inOrder, labsView, lateSince, mainModels, readView, share, totalOf, VIEWS } = await import("../lib/labsview.ts");
const { renderToStaticMarkup } = await import("react-dom/server");
const { createElement } = await import("react");
const { default: Page, generateMetadata } = await import("../app/live/labs/page.tsx");
const { default: LabsRanking } = await import("../components/LabsRanking.tsx");

const NOW = Date.parse("2026-12-24T12:00:00Z"), DAY = 86_400_000;
let k = 0;
/** n rows of one outcome: the id says it. */
const rows = (n, outcome, model, daysAgo = 3, agent = "codex") => Array.from({ length: n }, () => ({ problem_id: `${outcome}-${++k}`, handle: `u${k % 7}`, agent, model, points: 1, created_at: new Date(NOW - daysAgo * DAY).toISOString() }));
const LIST = [
  ...rows(40, "open", "claude-opus-5-5", 20), ...rows(10, "pending", "claude-opus-5-5", 10), ...rows(60, "step", "claude-opus-5-5", 10),
  ...rows(20, "open", "gpt-6.2-sol", 20), ...rows(80, "pending", "gpt-6.2-sol", 3), ...rows(5, "known", "gpt-6.2-sol", 10),
  ...rows(1, "step", "qwen3.8-flash", 3), ...rows(7, "open", null, 3), ...rows(3, "step", null, 3, "reduction"), ...rows(2, "open", "gpt-6 + claude-opus-5-5", 3), ...rows(2, "step", "<b>The Council</b>", 3),
];
const outcome = (id) => id.split("-")[0];
const report = labStats(LIST, outcome, NOW, () => "Logic"), v = labsView(report);
const html = async (by) => { globalThis.__report = report; return renderToStaticMarkup(await Page({ searchParams: Promise.resolve({ by }) })); };

test("the lines add up to the report's totals, for each choice", () => {
  for (const by of VIEWS) assert.equal(totalOf(v, by), report.total[by === "proofs" ? "total" : by], by);
  for (const l of v.labs) assert.equal(l.open + l.pending + l.known + l.steps + l.rest, l.proofs, l.name || l.kind);
});
test("the order follows the choice, never a preference; the lines without a lab have no place in it", () => {
  assert.deepEqual(inOrder(v, "open").map((l) => l.name), ["Anthropic", "OpenAI", "Alibaba (Qwen)"]);
  assert.deepEqual(inOrder(v, "problems").map((l) => l.name), ["OpenAI", "Anthropic", "Alibaba (Qwen)"]);
  assert.deepEqual(inOrder(v, "week").map((l) => l.name), ["OpenAI", "Alibaba (Qwen)", "Anthropic"]);
  const a = v.labs[0], same = { ...v, labs: [{ ...a, name: "B" }, { ...a, name: "A" }] };
  assert.deepEqual(inOrder(same, "open").map((l) => l.name), ["A", "B"]);
});
test("shares: never 0% for something, never 100% for less than all", () => {
  assert.deepEqual([share(0, 9), share(1, 5000), share(43, 1000), share(4, 100), share(1969, 3921), share(9999, 10000), share(7, 7), share(3, 0)], ["0%", "<1%", "4.3%", "4%", "50%", "99%", "100%", "0%"]);
});
test("a change is not given for small numbers; a model of a few proofs is not named under the lab", () => {
  const l = v.labs.find((x) => x.name === "Anthropic");
  assert.equal(l.before, 70); assert.equal(change(l), -100);
  assert.equal(change({ ...l, before: 29 }), null);
  assert.deepEqual(mainModels({ ...l, proofs: 100, models: [["Claude (model not given)", 60], ["Claude Opus 5.5", 36], ["Claude Opus 5.6", 4]] }), ["Claude Opus 5.5"]);
});
test("the part of the statements checked is that of each lab, in its opened part", async () => {
  assert.equal(checkedOf([v.labs.find((l) => l.name === "Anthropic")]), "80%");
  assert.equal(checkedOf([v.labs.find((l) => l.name === "OpenAI")]), "20%");
  const h = await html(undefined);
  assert.match(h, /Statements checked so far<\/dt><dd>80%/); assert.match(h, /Statements checked so far<\/dt><dd>20%/);
  assert.doesNotMatch(h, /<details[^>]* open/); // every row is closed until asked for
});
test("the page: a sentence with the real figures, the lines without a model, and links that work without JavaScript", async () => {
  const h = await html(undefined);
  assert.match(h, /Anthropic’s models have solved the most open problems so far: 40 of 69\./);
  assert.match(await html("problems"), /OpenAI’s models have proved the most problems here: 105 of 164\./);
  assert.match(await html(["week", "x"]), /Anthropic’s models have solved/); // a repeated or unknown ?by= is the first choice
  assert.match(h, /No model declared/); assert.match(h, /Not counted for a lab/);
  assert.match(h, /href="\/live\/labs\?by=week"/); assert.match(h, /aria-current="true"[^>]*>Open problems solved/);
  assert.match(h, /None yet: Alibaba \(Qwen\)\./);
  assert.match(h, /href="\/labs"/);
  assert.doesNotMatch(h, /The Council/); // a contributor's own words are not on the page
});
test("two labs with the same number: no lab is named first", () => {
  const a = v.labs[0], h = renderToStaticMarkup(createElement(LabsRanking, { v: { ...v, labs: [{ ...a, name: "B" }, { ...a, name: "A" }] }, by: "open" }));
  assert.match(h, /Several labs share the first place, with 40 of 80 each\./); assert.doesNotMatch(h, /models have solved the most/);
});
test("the list not read in full: said so, no zeros", async () => {
  globalThis.__report = null;
  const h = renderToStaticMarkup(await Page({ searchParams: Promise.resolve({}) }));
  assert.match(h, /cannot be read just now/); assert.doesNotMatch(h, /lr-row/);
});
test("late figures carry their date; fresh ones do not", async () => {
  const at = Date.parse("2026-12-24T19:02:18Z");
  assert.equal(lateSince(at, at + 1_700_000), null); assert.equal(lateSince(at, at + 1_800_000), "2026-12-24 19:02");
  globalThis.__report = { ...report, at }; assert.match(renderToStaticMarkup(await Page({ searchParams: Promise.resolve({}) })), Date.now() - at < 1_800_000 ? /lr-row/ : /Last counted: 2026-12-24 19:02 UTC\./);
  globalThis.__report = { ...report, at: Date.now() }; assert.doesNotMatch(renderToStaticMarkup(await Page({ searchParams: Promise.resolve({}) })), /Last counted/);
});
test("only the page itself is indexed, not its other orders", async () => {
  assert.equal((await generateMetadata({ searchParams: Promise.resolve({}) })).robots, undefined);
  assert.deepEqual((await generateMetadata({ searchParams: Promise.resolve({ by: "week" }) })).robots, { index: false, follow: true });
  assert.equal(readView("<script>"), "open");
});
test("nothing proved at all: no headline that names a lab", () => {
  const empty = labsView(labStats([], outcome, NOW, () => null));
  assert.match(renderToStaticMarkup(createElement(LabsRanking, { v: empty, by: "open" })), /No proof yet\./);
});
