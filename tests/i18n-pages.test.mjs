// The pages' own words in the other languages (docs/languages.md): what the sciences call their kinds, fields and states,
// and several whole sentences in one element (trs() of lib/i18n.ts). Run: node --experimental-strip-types --no-warnings --test tests/i18n-pages.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
process.env.NEXT_PUBLIC_LANGS = "1";
const { sentenceId, trs } = await import("../lib/i18n.ts");
const { sentences } = await import("../scripts/build_i18n.mjs");
const source = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");

test("the fields of the four sciences are in the language files", async () => {
  const used = await sentences();
  const fields = new Set(["cs", "chemistry"].flatMap((k) => { const d = JSON.parse(source(`content/${k}/problems.json`)); return (Array.isArray(d) ? d : d.problems).map((p) => p.field); }));
  for (const [f, name] of [["lib/physics-core.ts", "PHYSICS_FIELDS"], ["lib/biology-core.ts", "BIOLOGY_FIELDS"]])
    for (const [, s] of source(f).split(`export const ${name} = [`)[1].split("]")[0].matchAll(/"([^"]+)"/g)) fields.add(s);
  assert.ok(fields.size > 60);
  for (const s of fields) assert.ok(used.has(s), `lib/sciencewords.ts: ${s}`);
});

test("several sentences in one element: a condition leaves one out, each keeps its own values and elements", () => {
  const t = trs([["One {n}.", {}, { n: 1200 }], null, ["Two <a>x</a> {n}.", { a: "/q" }, { n: 3 }]]);
  assert.equal(t["data-t"], `${sentenceId("One {n}.")} ${sentenceId("Two <a>x</a> {n}.")}`);
  assert.deepEqual(JSON.parse(t["data-v"]), { n_0: 1200, n_1: 3 });
  assert.equal(t.dangerouslySetInnerHTML.__html, 'One 1,200. Two <a href="/q">x</a> 3.');
});

test("one sentence alone in trs() keeps the names of its values, as the browser part expects of a single mark", () => {
  for (const t of [trs([["{word}, {n}.", {}, { word: "Physics", n: 3 }]]), trs([null, ["{word}, {n}.", {}, { word: "Physics", n: 3 }]])]) {
    assert.equal(t["data-t"], sentenceId("{word}, {n}."));
    assert.deepEqual(JSON.parse(t["data-v"]), { word: "Physics", n: 3 });
    assert.equal(t.dangerouslySetInnerHTML.__html, "Physics, 3.");
  }
});

test("a country is written in the reader's language by the browser part, from its code", () => {
  assert.match(source("lib/i18n-client.js"), /\^country/);
  assert.match(source("app/live/countries/page.tsx"), /tx\("\{country\}", \{ country: x\.code \}\), children: x\.name/);
});

test("the page for an address that does not exist is translated, and says so to the browser part", () => {
  const s = source("app/not-found.tsx");
  assert.match(s, /tx\("/);
  assert.doesNotMatch(s, /lang="en"/);
});
