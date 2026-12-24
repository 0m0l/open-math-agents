#!/usr/bin/env node
// The site's other languages (docs/languages.md). English lives in the code, in the calls of lib/i18n.ts; each other language
// in content/i18n/<code>.json, English sentence -> translation (null: not translated yet, shown in English).
//   node scripts/build_i18n.mjs           writes data/gen/i18n/<code>.js, the static file a translated page loads (also run by build_data.mjs)
//   node scripts/build_i18n.mjs --todo    adds the new sentences to every language as null, removes the ones no longer used, and lists what waits
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { i18nClient } from "../lib/i18n-client.js";
import { LANGS, sentenceId } from "../lib/i18n.ts";

const ROOT = path.join(path.dirname(fileURLToPath(import.meta.url)), "..");
export const CODES = LANGS.map((l) => l.code).filter((c) => c !== "en");
const file = (code) => path.join(ROOT, "content", "i18n", `${code}.json`);
export const readLang = (code) => JSON.parse(fs.readFileSync(file(code), "utf8"));

const CALLS = { tx: 0, tr: 0, trs: 0, N: 0, ta: 1, texts: 0 };
/** Every English sentence given to tx, tr, trs, ta, texts or N in app/, components/ and lib/: English -> the files it is in. */
export async function sentences() {
  const ts = (await import("typescript")).default;
  const out = new Map(), odd = [];
  const add = (s, f) => { if (!out.has(s)) out.set(s, new Set()); out.get(s).add(f); };
  const walk = (dir) => fs.readdirSync(path.join(ROOT, dir), { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? walk(`${dir}/${e.name}`) : /\.tsx?$/.test(e.name) ? [`${dir}/${e.name}`] : []));
  for (const f of ["app", "components", "lib"].flatMap(walk)) {
    if (f === "lib/i18n.ts") continue;
    const text = fs.readFileSync(path.join(ROOT, f), "utf8");
    if (!text.includes("lib/i18n\"") && !text.includes("/i18n.ts\"")) continue;
    const src = ts.createSourceFile(f, text, ts.ScriptTarget.Latest, true, f.endsWith("x") ? ts.ScriptKind.TSX : ts.ScriptKind.TS);
    const take = (a) => {
      if (!a) return;
      if (ts.isStringLiteralLike(a)) add(a.text, f);
      else if (ts.isConditionalExpression(a)) { take(a.whenTrue); take(a.whenFalse); }
      else if (ts.isParenthesizedExpression(a)) take(a.expression);
      else if (ts.isArrayLiteralExpression(a)) a.elements.forEach(take);
      else if (ts.isBinaryExpression(a) && a.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken) take(a.right);
      else if (ts.isTemplateExpression(a) || ts.isBinaryExpression(a)) odd.push(`${f}: ${a.getText().slice(0, 80)}`);
    };
    const visit = (n) => {
      if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && Object.hasOwn(CALLS, n.expression.text)) take(n.arguments[CALLS[n.expression.text]]);
      ts.forEachChild(n, visit);
    };
    visit(src);
  }
  if (odd.length) throw new Error(`A sentence is put together in the code: give its values as {name} instead.\n${odd.join("\n")}`);
  // Tables of sentences in files that this feature does not edit.
  const { ERRORS } = await import("../lib/authcore.ts");
  for (const s of [...Object.values(ERRORS), "Something went wrong. Please try again."]) add(s, "lib/authcore.ts");
  const outcomes = fs.readFileSync(path.join(ROOT, "lib/outcome.ts"), "utf8").split("const TEXT:")[1].split("export const outcomeText")[0];
  for (const m of outcomes.matchAll(/\b(?:badge|refuted|verb|short|explain|section):\s*("(?:[^"\\]|\\.)*")/g)) if (!m[0].startsWith("short")) add(JSON.parse(m[1]), "lib/outcome.ts");
  const states = fs.readFileSync(path.join(ROOT, "lib/profileHistory.ts"), "utf8").split("export const states")[1].split("};")[0];
  for (const m of states.matchAll(/\w+: ("[^"]+")/g)) add(JSON.parse(m[1]), "lib/profileHistory.ts");
  const tasks = fs.readFileSync(path.join(ROOT, "lib/catalog.ts"), "utf8").split("export const KIND_LABEL")[1].split("export const isProvable")[0];
  for (const m of tasks.replace(/\/\*[^]*?\*\//g, "").matchAll(/"(?:[^"\\\n]|\\.)*"/g)) if (m[0].includes(" ")) add(JSON.parse(m[0]), "lib/catalog.ts");
  const left = fs.readFileSync(path.join(ROOT, "lib/signout.ts"), "utf8").split("const NOTE:")[1].split("};")[0];
  for (const m of left.matchAll(/\w+: ("(?:[^"\\]|\\.)*")/g)) add(JSON.parse(m[1]), "lib/signout.ts");
  const { LEVELS, SORTS, STATES } = await import("../lib/searchwords.ts");
  for (const [, name] of [...LEVELS, ...SORTS, ...STATES]) add(name, "lib/searchwords.ts");
  const held = fs.readFileSync(path.join(ROOT, "lib/find.ts"), "utf8").split("const HELD_TEXT = {")[1].split("} as const")[0];
  for (const m of held.matchAll(/\w+: ("(?:[^"\\]|\\.)*")/g)) add(JSON.parse(m[1]), "lib/find.ts");
  return out;
}

/** The elements of a sentence, in its order: "b a1 a2". Empty: none. */
export const tagsOf = (s) => [...s.matchAll(/<([a-z]+\d*)>/g)].map((m) => m[1]).join(" ");
export const varsOf = (s) => [...new Set([...s.matchAll(/\{(\w+)\}/g)].map((m) => m[1]))].sort().join(" ");

/** The static file of one language. */
export function langFile(code, table) {
  const d = {}, g = {};
  for (const [s, v] of Object.entries(table)) {
    if (v === null) continue;
    d[sentenceId(s)] = v;
    const tags = tagsOf(s);
    if (tags) g[sentenceId(s)] = tags;
  }
  const js = i18nClient.toString().replace(/^\s*\/\/.*\n/gm, "").replace(/\n\s+/g, "\n");
  return `(${js})(${JSON.stringify(LANGS.find((l) => l.code === code).tag)},${JSON.stringify(code)},${JSON.stringify(d)},${JSON.stringify(g)});\n`;
}

/** The sentences of the votes for the next fields (docs/vote.md) that nothing else uses: the 100 fields, their questions and groups (about
 * 5 KB compressed of each file, which every reader of that language loads) and the words of the page. Left out while the votes are off. */
const VOTE_FILES = ["app/vote/page.tsx", "lib/votefields.ts", "lib/votecore.ts", "components/VoteBoard.tsx", "components/VoteHome.tsx", "components/VoteHomeCards.tsx"];
export function voteWords() {
  const walk = (dir) => fs.readdirSync(path.join(ROOT, dir), { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? walk(`${dir}/${e.name}`) : /\.tsx?$/.test(e.name) ? [`${dir}/${e.name}`] : []));
  const text = (f) => fs.readFileSync(path.join(ROOT, f), "utf8");
  const others = ["app", "components", "lib"].flatMap(walk).filter((f) => !VOTE_FILES.includes(f)).map(text).join("\n");
  return [...new Set(VOTE_FILES.flatMap((f) => [...text(f).matchAll(/"(?:[^"\\\n]|\\.)*"/g)].map((m) => m[0])))].filter((s) => !others.includes(s)).map((s) => JSON.parse(s));
}

export function build(vote = process.env.NEXT_PUBLIC_VOTE === "1") {
  const dir = path.join(ROOT, "data", "gen", "i18n"), skip = new Set(vote ? [] : voteWords());
  fs.mkdirSync(dir, { recursive: true });
  for (const code of CODES) fs.writeFileSync(path.join(dir, `${code}.js`), langFile(code, Object.fromEntries(Object.entries(readLang(code)).filter(([s]) => !skip.has(s)))));
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  if (process.argv.includes("--todo")) {
    const all = [...(await sentences()).keys()];
    for (const code of CODES) {
      const old = fs.existsSync(file(code)) ? readLang(code) : {};
      const now = Object.fromEntries(all.map((s) => [s, old[s] ?? null]));
      fs.mkdirSync(path.dirname(file(code)), { recursive: true });
      fs.writeFileSync(file(code), JSON.stringify(now, null, 1) + "\n");
      const wait = all.filter((s) => now[s] === null);
      console.log(`${code}: ${all.length} sentences, ${wait.length} waiting for a translation${wait.length && wait.length <= 30 ? `:\n  ${wait.join("\n  ")}` : ""}`);
    }
  } else build();
}
