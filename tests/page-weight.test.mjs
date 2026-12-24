// The weight of /solved, /contributors, /physics, /biology and /status: what a page sends a second time for React (the props of its
// browser components) stays small, and says the same as before. Needs typescript and react (npm install); no network.
// Run: node --experimental-strip-types --no-warnings --test tests/page-weight.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { registerHooks } from "node:module";
import ts from "typescript";

const root = new URL("../", import.meta.url);
const STUBS = {
  "@/components/Link": "import { createElement } from 'react'; export default (p) => createElement('a', p);",
  "@/app/solved/solved.module.css": "export default new Proxy({}, { get: (_, k) => String(k) });",
};
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS) return { url: new URL(`./stub.mjs?${encodeURIComponent(s)}`, import.meta.url).href, shortCircuit: true, format: "module" };
    if (s.startsWith("@/components/")) return next(new URL(`${s.slice(2)}.tsx`, root).href, c);
    return next(s.startsWith("@/lib/") ? new URL(`${s.slice(2)}.ts`, root).href : s, c);
  },
  load(u, c, next) {
    if (u.includes("/stub.mjs?")) return { format: "module", source: STUBS[decodeURIComponent(u.split("?")[1])], shortCircuit: true };
    if (!u.endsWith(".tsx")) return next(u, c);
    const source = ts.transpileModule(readFileSync(fileURLToPath(u), "utf8"), { compilerOptions: { jsx: ts.JsxEmit.ReactJSX, module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 } }).outputText;
    return { format: "module", source, shortCircuit: true };
  },
});
const { createElement: h } = await import("react");
const { renderToStaticMarkup } = await import("react-dom/server");
const { searchText } = await import("../lib/searchtext.ts");
const { default: SolvedRows, XMark } = await import("../components/SolvedRows.tsx");
const { default: ShareX } = await import("../components/ShareX.tsx");
const { default: ContributorsTable } = await import("../components/ContributorsTable.tsx");
const { default: AuditorsTable } = await import("../components/AuditorsTable.tsx");
const { default: StatusList } = await import("../components/StatusList.tsx");
const html = (c, p) => renderToStaticMarkup(h(c, p));
const read = (f) => readFileSync(new URL(f, root), "utf8");
const bytes = (x) => Buffer.byteLength(JSON.stringify(x));

test("the search of /physics and /biology finds the same problems with each word sent once", () => {
  let whole = 0, sent = 0, asked = 0, found = 0;
  for (const kind of ["physics", "biology"]) {
    const dir = new URL(`content/${kind}/problems/`, root);
    const texts = readdirSync(dir).filter((f) => f.endsWith(".json")).map((f) => JSON.parse(readFileSync(new URL(f, dir), "utf8")))
      .map((p) => `${p.title} ${p.plain_statement ?? ""} ${p.statement} ${(p.fields ?? []).join(" ")} ${(p.authors ?? []).join(" ")} ${p.id}`);
    assert.ok(texts.length > 20, kind);
    const full = texts.map((t) => t.toLowerCase()), short = texts.map(searchText);
    whole += bytes(full); sent += bytes(short);
    // Every word of every fifth problem, whole and cut on both sides, looked for in all of them.
    const words = new Set(full.filter((_, i) => i % 5 === 0).flatMap((t) => t.split(/\s+/).filter(Boolean).flatMap((w) => [w, w.slice(0, 3), w.slice(-4), w.slice(1, -1)])).filter(Boolean));
    for (const w of [...words, "zzzz", "$", "\\", "é"]) full.forEach((t, i) => {
      asked++; found += t.includes(w) ? 1 : 0;
      if (t.includes(w) !== short[i].includes(w)) assert.fail(`${kind} ${i}: ${w}`);
    });
  }
  assert.ok(asked > 10_000 && found > 1_000);
  assert.ok(sent < 0.75 * whole, `${sent} of ${whole} bytes`);
  assert.equal(searchText("The the\n THEOREM of  a"), "theorem of a");
  assert.equal(searchText(""), "");
});

const ROW = { id: "Erdos7.erdos_7", html: "A &lt;title&gt;", badge: "Known result", source: "Erdős Problems", post: "Proved by “x” & y", handle: "sample", agent: "codex", model: "m",
  points: 45, at: "2026-12-24T10:00:00.000Z", ago: "3 h ago", pr: "https://github.com/lefttosolve2/open-math-agents/pull/1" };
test("a line of /solved: every link, figure and word is there, and React's copy is under a third of the markup", () => {
  const out = html(SolvedRows, { rows: [ROW] });
  for (const s of ['href="/p/Erdos7.erdos_7"', "A &lt;title&gt;", "Known result", " · Erdős Problems", 'href="/a/sample"', "@sample", "codex · m", ">45<", 'dateTime="2026-12-24T10:00:00.000Z"', "3 h ago", `href="${ROW.pr}"`, ">proof<", "Share on X"]) assert.ok(out.includes(s), s);
  // The same link to X as components/ShareX.tsx makes.
  const share = html(ShareX, { small: true, text: ROW.post, url: "https://lefttosolve.com/p/Erdos7.erdos_7" }).match(/href="([^"]+)"/)[1];
  assert.ok(out.includes(share), share);
  assert.ok(bytes(ROW) < 500 && bytes(ROW) < out.length / 3, `${bytes(ROW)} of ${out.length}`);
  // The drawing of the X mark is in the page once, and is the one ShareX draws.
  const path = html(ShareX, { text: "", url: "" }).match(/ d="([^"]+)"/)[1];
  assert.ok(html(XMark).includes(path) && !out.includes(path));
  assert.match(read("app/solved/page.tsx"), /<XMark \/>/);
});
test("a line of /solved: what is absent is said or left out", () => {
  const out = html(SolvedRows, { rows: [{ ...ROW, post: undefined, agent: undefined, model: undefined, refuted: true, others: "@a, @b", variant: "A variant (special case) of X." }] });
  for (const s of ["not declared", "refutation", "with @a, @b", "A variant (special case) of X."]) assert.ok(out.includes(s), s);
  assert.ok(!out.includes("x.com/intent"));
  assert.ok(html(SolvedRows, { rows: [{ ...ROW, agent: "reduction" }] }).includes("via reduction"));
});

test("/contributors: 500 people in under 50 KB, the ranks and figures as given", () => {
  const lines = Array.from({ length: 500 }, (_, i) => [`person-${i}`, "Claude Code · claude-opus-5-6", 100_000 - i, 2000 - i, i % 3, 500, "2 h ago", 1798130686000]);
  lines[1].push({ handle: "person-1", since: "2026-12", via: "Ko-fi" });
  assert.ok(bytes(lines) < 50_000, `${bytes(lines)}`);
  const out = html(ContributorsTable, { lines });
  assert.equal(out.match(/class="c-owner"/g).length, 25);
  assert.match(out, /c-rank"[^>]*>1<\/td>.*?@person-0<.*?100,000.*?2,000/s);
  assert.equal(out.match(/♥ Supporter/g).length, 1);
  assert.match(out, /25 of 500 contributors shown/);
});
test("/contributors: the auditors' figures are in their columns", () => {
  const out = html(AuditorsTable, { rows: [["sample", 6, 1, 2, 3, 7, 8, 12345]] });
  assert.match(out, /href="\/a\/sample"/);
  assert.match(out, /title="1 mis-stated or loophole · 2 already known · 3 settled elsewhere".*?<\/span>6<\/td>.*?<\/span>7<\/td>.*?<\/span>8<\/td>.*?12,345/s);
});
test("/status: both lists, with their links and sources", () => {
  const r = { id: "p 1", title: "T <b>", date: "2026-12-01", summary: "S.", sources: ["https://a.example/1", "https://a.example/2"] };
  assert.equal(html(StatusList, { rows: [r] }), '<ul><li id="p 1"><b>T &lt;b&gt;</b> · 2026-12-01<br/><span style="color:var(--muted)">S.</span> <span><a href="https://a.example/1" target="_blank" rel="noreferrer">source 1</a></span><span> · <a href="https://a.example/2" target="_blank" rel="noreferrer">source 2</a></span></li></ul>');
  const out = html(StatusList, { claimed: true, rows: [{ ...r, proved: true }, { ...r, id: "q", gone: true }] });
  assert.match(out, /<li><a href="\/p\/p%201">T &lt;b&gt;<\/a> · 2026-12-01<b> · a Lean proof has since been checked here<\/b><br\/>/);
  assert.match(out, /<li>q · 2026-12-01<br\/>/);
});
test("the pages send rows, not finished markup", () => {
  assert.doesNotMatch(read("app/solved/page.tsx"), /<td|ShareX/);
  assert.doesNotMatch(read("app/contributors/page.tsx"), /<td/);
  assert.doesNotMatch(read("app/status/page.tsx"), /<li/);
  for (const f of ["app/physics/page.tsx", "lib/biology-rows.ts"]) assert.match(read(f), /haystack: searchText\(/);
});
