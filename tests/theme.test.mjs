// Light and dark (lib/theme.ts, app/globals.css): the script that runs before the first paint, and the two lists of colours.
// Run: node --experimental-strip-types --no-warnings --test tests/theme.test.mjs   (Node 22.6+)
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import vm from "node:vm";
import { SYSTEM_DARK, THEME_FOLLOWS_SYSTEM, THEME_SCRIPT } from "../lib/theme.ts";

const read = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const css = read("app/globals.css").replace(/\/\*[\s\S]*?\*\//g, "");

/** What the script does for a browser that kept `kept` on a computer set to dark or light. */
function run(script, kept, systemDark, blocked = false) {
  const documentElement = { dataset: {} };
  vm.runInNewContext(script, {
    document: { documentElement },
    localStorage: { getItem: () => { if (blocked) throw new Error("denied"); return kept; } },
    matchMedia: (q) => ({ matches: q === "(prefers-color-scheme: dark)" && systemDark }),
  });
  return documentElement.dataset.theme ?? "light";
}
const following = THEME_SCRIPT.replace(SYSTEM_DARK, "(prefers-color-scheme: dark)");
const staying = THEME_SCRIPT.replace(SYSTEM_DARK, "not all");

test("the site is light until the button is used", () => {
  assert.equal(THEME_FOLLOWS_SYSTEM, false);
  assert.equal(THEME_SCRIPT, staying);
  for (const system of [true, false]) {
    assert.equal(run(staying, null, system), "light");
    assert.equal(run(staying, "dark", system), "dark");
    assert.equal(run(staying, "light", system), "light");
    assert.equal(run(staying, "dark", system, true), "light");
  }
});

test("the other setting follows the computer until the button is used", () => {
  assert.equal(run(following, null, true), "dark");
  assert.equal(run(following, null, false), "light");
  assert.equal(run(following, "light", true), "light");
  assert.equal(run(following, "dark", false), "dark");
  assert.equal(run(following, null, true, true), "dark");
});

const vars = (block) => Object.fromEntries([...block.matchAll(/(--[\w-]+):\s*([^;]+);/g)].map((m) => [m[1], m[2].trim()]));
const blocks = (re) => Object.assign({}, ...[...css.matchAll(re)].map((m) => vars(m[1])));
const light = blocks(/(?:^|\n):root \{([^}]*)\}/g), dark = blocks(/:root\[data-theme="dark"\] \{([^}]*)\}/g);

test("every colour has a dark value", () => {
  const colours = Object.keys(light).filter((k) => /^(#|rgba?\()/.test(light[k]));
  assert.ok(colours.length > 40);
  // white on a filled blue, green or red in both
  assert.deepEqual(colours.filter((k) => !(k in dark)), ["--accent-ink"]);
  assert.deepEqual(Object.keys(dark).filter((k) => !(k in light)), []);
});

const lum = (hex) => {
  const [r, g, b] = [1, 3, 5].map((i) => parseInt(hex.slice(i, i + 2), 16) / 255).map((v) => (v <= 0.04045 ? v / 12.92 : ((v + 0.055) / 1.055) ** 2.4));
  return 0.2126 * r + 0.7152 * g + 0.0722 * b;
};
const contrast = (a, b) => { const [x, y] = [lum(a), lum(b)].sort((p, q) => q - p); return (x + 0.05) / (y + 0.05); };

test("text is readable in dark mode: at least 4.5 to 1", () => {
  const c = { ...light, ...dark };
  const pairs = [
    ...["--text", "--muted", "--faint", "--accent", "--accent-hover", "--ok", "--live"].flatMap((t) => ["--bg", "--bg-2", "--card", "--accent-tint"].map((b) => [t, b])),
    ...["--accent-bg", "--accent-bg-hover", "--ok-bg"].map((b) => ["--accent-ink", b]),
    ["--ok", "--ok-chip"], ["--warn", "--warn-tint"], ["--x-ink", "--x-bg"], ["--x-ink", "--x-hover"],
    ["--gh-ink", "--gh-bg"], ["--gh-ink", "--gh-hover"], ["--google-ink", "--google-bg"],
    ["--wall-ink", "--wall"], ["--wall-muted", "--wall"], ["--wall-link", "--wall"],
    ...["--gold", "--silver", "--bronze"].flatMap((m) => [["--medal-ink", m], ["--text", `${m}-tint`], ["--faint", `${m}-tint`]]),
  ];
  assert.deepEqual(pairs.map(([t, b]) => [t, b, +contrast(c[t], c[b]).toFixed(2)]).filter(([, , k]) => k < 4.5), []);
});
