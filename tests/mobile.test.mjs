// The phone layout (last block of app/globals.css) and the long formulas of the statements (lib/render.ts markLong).
// Run: node --experimental-strip-types --no-warnings --test tests/mobile.test.mjs   (Node 22.6+)
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { stripTypeScriptTypes } from "node:module";
import katex from "katex";

const read = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const css = read("app/globals.css");
const START = "/* Phones, second pass";

test("the phone block changes nothing on a wider screen: one media query holds all of it", () => {
  assert.equal(css.split(START).length, 2);
  const block = css.slice(css.indexOf(START)).replace(/\/\*[\s\S]*?\*\//g, "").trim();
  assert.ok(block.startsWith("@media (max-width: 640px) {"));
  let depth = 0;
  const closed = [];
  [...block].forEach((c, i) => { if (c === "{") depth++; else if (c === "}" && --depth === 0) closed.push(i); });
  assert.deepEqual(closed, [block.length - 1]);
});

test("zoom is never blocked", () => {
  assert.doesNotMatch(read("app/layout.tsx"), /maximumScale|userScalable|maximum-scale|user-scalable/);
  assert.doesNotMatch(css, /touch-action:\s*none/);
});

const src = read("lib/render.ts");
const markLong = await import("data:text/javascript," + encodeURIComponent(stripTypeScriptTypes(src.slice(src.indexOf("const LONG"), src.indexOf(": html;", src.indexOf("const LONG")) + 7)))).then((m) => m.markLong);
const tex = (s) => katex.renderToString(s, { output: "html", throwOnError: false });

test("a formula with a part too long for a phone may scroll, the others are left as they were", () => {
  const long = tex("p_{12}/p_4,p_{13}/p_4,p_{14}/p_4,p_{15}/p_4,p_{16}/p_4,p_{17}/p_4");
  assert.equal(markLong(long), long.replace('<span class="katex">', '<span class="katex long">'));
  for (const s of ["x", "a(x) = 8", "x \\ge 2", "\\sum_{i=1}^n x_i", "a + b + c + d + e + f + g + h + i + j + k + l + m + n + o + p + q"]) assert.equal(markLong(tex(s)), tex(s), s);
});

test("the full protocol of /join can be scrolled with the keyboard", () => {
  assert.match(read("app/join/page.tsx"), /<pre className="protocol" tabIndex=\{0\} role="region" \{\.\.\.ta\("aria-label", "[^"]+"\)\} lang="en">/);
});
