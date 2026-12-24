// Where the figures of the labs pages come from (lib/rankings.ts getLabsReport, getLabRanking) and what /labs shows: the whole
// solved list or nothing, one copy for the network. Needs typescript and react (npm install). No network.
// Run: node --experimental-strip-types --no-warnings --test tests/labsreport.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { registerHooks } from "node:module";
import ts from "typescript";

const root = new URL("../", import.meta.url);
const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = {};",
  "@/components/Link": "import { createElement } from 'react'; export default (p) => createElement('a', p);",
  "@/lib/edgecache": "export const inBackground = () => {}; export const cachedJSON = (k, ttl, f, o) => { (globalThis.__keys ??= []).push([k, ttl, o]); return f(); };",
  "@/lib/db": "export const getSolved = async () => { throw new Error('the list that may be incomplete'); }; export const getSolvedWhole = async () => globalThis.__solved;",
  "@/lib/catalog": "export const getProblem = (id) => (/\\.R\\d/.test(id) ? undefined : { kind: 'open' });",
  "@/lib/outcome": "export const outcomeOf = (kind, id) => (!kind ? 'step' : id.startsWith('o') ? 'open' : 'pending');",
  "@/lib/weekranksmake": "export const infoReader = () => () => ({ outcome: 'step', field: 'Logic' });",
  "@/lib/ghcountry": "export const countryStore = () => ({});", "@/lib/country": "export const COUNTRY_NAMES = {};",
  "@/lib/supporters": "export const workerSecret = () => null;", "@/lib/countryenv": "export const countryDeclarations = {};",
};
registerHooks({
  resolve(s, c, next) {
    if (Object.hasOwn(STUBS, s)) return { url: new URL(`./stub.mjs?${encodeURIComponent(s)}`, import.meta.url).href, shortCircuit: true, format: "module" };
    if (s.endsWith(".json")) return { ...next(new URL(s.slice(2), root).href, c), importAttributes: { type: "json" } };
    return next(s.startsWith("@/lib/") ? new URL(`${s.slice(2)}.ts`, root).href : s, c);
  },
  load(u, c, next) {
    if (u.includes("/stub.mjs?")) return { format: "module", source: STUBS[decodeURIComponent(u.split("?")[1])], shortCircuit: true };
    if (!u.endsWith(".tsx")) return next(u, c);
    const source = ts.transpileModule(readFileSync(fileURLToPath(u), "utf8"), { compilerOptions: { jsx: ts.JsxEmit.ReactJSX, module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 } }).outputText;
    return { format: "module", source, shortCircuit: true };
  },
});
const { getLabsReport, getLabRanking } = await import("../lib/rankings.ts");
const { renderToStaticMarkup } = await import("react-dom/server");
const { default: Labs } = await import("../app/labs/page.tsx");

const at = new Date(Date.now() - 3_600_000).toISOString();
const row = (problem_id, model, agent = "codex") => ({ problem_id, handle: "ann", agent, model, points: 1, created_at: at });
const LIST = [row("o1", "gpt-6.2-sol"), row("o2", "claude-opus-5-5"), row("p1", "gemini-4-neon"), row("p1.R1.H1", null), row("p2", null, "reduction"), row("p3", "gpt-6 + claude-opus-5-5"), row("p4", "The Council")];

test("the report is made from the whole list, one copy for the network, at most every 10 minutes", async () => {
  globalThis.__solved = LIST; globalThis.__keys = [];
  const r = await getLabsReport();
  assert.deepEqual(globalThis.__keys, [["labs-report:v1", 600, { global: true, staleFor: 1200 }]]);
  assert.equal(r.total.total, LIST.length); assert.equal(r.total.day, LIST.length);
  assert.deepEqual(r.labs[0].fields, [["Logic", 1]]);
});
test("the list not read in full: an error, never a smaller count", async () => {
  globalThis.__solved = null;
  await assert.rejects(getLabsReport(), /not read in full/);
  await assert.rejects(getLabRanking(), /not read in full/);
});
test("/labs says how many proofs belong to no lab, and why", async () => {
  globalThis.__solved = LIST;
  const h = renderToStaticMarkup(await Labs());
  assert.match(h, /4 proofs \(0 open problems solved\) are in none of these lines: no model declared, a problem closed by the proofs of its steps, models of several labs/);
  assert.doesNotMatch(h, /first one named/);
});
