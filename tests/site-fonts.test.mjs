// app/fonts/fonts.css: every letter still has a file, one file only among the three cut from a family's latin-ext one, and the letters most
// pages need stay in the light files.
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync, existsSync } from "node:fs";

const dir = new URL("../app/fonts/", import.meta.url);
const css = readFileSync(new URL("fonts.css", dir), "utf8").replace(/\/\*[\s\S]*?\*\//g, "");
const rules = [...css.matchAll(/@font-face \{([^}]*)\}/g)].map((m) => m[1]).filter((r) => r.includes("url(")).map((r) => ({
  family: r.match(/font-family: '([^']+)'/)[1], file: r.match(/url\(\.\/([^)]+)\)/)[1], display: r.match(/font-display: (\w+)/)?.[1], weight: r.match(/font-weight: ([\d ]+);/)[1],
  ranges: r.match(/unicode-range: ([^;]+);/)[1].split(",").map((x) => { const [a, b] = x.trim().slice(2).split("-"); return [parseInt(a, 16), parseInt(b ?? a, 16)]; }),
}));
const has = (r, c) => r.ranges.some(([a, b]) => c >= a && c <= b);
/** The file a browser asks for: the last rule of the family that names the letter. */
const fileFor = (family, ch) => rules.filter((r) => r.family === family && has(r, ch.codePointAt(0))).at(-1)?.file;

test("the files exist, never hide the text while they load, and share one weight range per family", () => {
  for (const r of rules) { assert.ok(existsSync(new URL(r.file, dir)), r.file); assert.equal(r.display, "swap", r.file); }
  // (a browser joins the files of a family letter by letter only when their rules say the same weights)
  for (const f of new Set(rules.map((r) => r.family))) assert.equal(new Set(rules.filter((r) => r.family === f).map((r) => r.weight)).size, 1, f);
});

test("latin-ext and the files cut from it cover the same letters as before, without overlap", () => {
  const before = "0100-02BA,02BD-02C5,02C7-02CC,02CE-02D7,02DD-02FF,0304,0308,0329,1D00-1DBF,1E00-1E9F,1EF2-1EFF,2020,20A0-20AB,20AD-20C4,2113,2C60-2C7F,A720-A7FF";
  const all = before.split(",").flatMap((x) => { const [a, b] = x.split("-").map((y) => parseInt(y, 16)); return Array.from({ length: (b ?? a) - a + 1 }, (_, i) => a + i); });
  for (const f of new Set(rules.map((r) => r.family))) {
    const parts = rules.filter((r) => r.family === f && r.file.includes("latin-ext"));
    for (const c of all) assert.equal(parts.filter((r) => has(r, c)).length, 1, `${f} U+${c.toString(16)}`);
  }
});

test("a name or an index does not bring the big file", () => {
  for (const ch of "őű") assert.equal(fileFor("Inter", ch), "inter-latin-ext-hu.woff2");
  for (const ch of "łćščřžğış") assert.match(fileFor("Inter", ch), /^inter-latin-ext-a|^inter-latin\.woff2$/, ch);
  for (const ch of "ᵢⱼ") assert.equal(fileFor("Inter", ch), "inter-latin-ext-idx.woff2");
  for (const ch of "éñçãœ") for (const f of ["Inter", "Newsreader", "JetBrains Mono"]) assert.match(fileFor(f, ch), /-latin\.woff2$/);
});
