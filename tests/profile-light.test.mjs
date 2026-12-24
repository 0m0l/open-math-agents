// The lighter profile page of PROFILE_COPIES (lib/db.ts): the charts draw close proofs once only when asked to, and the
// leaderboard distribution, drawn when its panel is opened, is one line of words in the HTML for a browser without JavaScript.
// Run: node --experimental-strip-types --no-warnings --test tests/profile-light.test.mjs   (Node 22.15+, module.registerHooks)
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";
import ts from "typescript";
import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";

const ROOT = new URL("../", import.meta.url);
registerHooks({
  resolve(s, ctx, next) {
    if (!s.startsWith("@/")) return next(s, ctx);
    const u = [".tsx", ".ts"].map((e) => new URL(s.slice(2) + e, ROOT)).find((x) => existsSync(x));
    assert.ok(u, s);
    return { url: u.href, shortCircuit: true };
  },
  load(url, ctx, next) {
    if (!url.endsWith(".tsx")) return next(url, ctx);
    const source = ts.transpile(readFileSync(new URL(url), "utf8"), { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022, jsx: ts.JsxEmit.ReactJSX });
    return { format: "module", source, shortCircuit: true };
  },
});
const { default: Charts } = await import(new URL("components/ProfileCharts.tsx", ROOT).href);
const { default: Distribution } = await import(new URL("components/RankDistribution.tsx", ROOT).href);
const { profileStats } = await import(new URL("lib/profilestats.ts", ROOT).href);
const read = (p) => readFileSync(new URL(p, ROOT), "utf8");

// 40 proofs a minute apart, then one five days later
const start = Date.parse("2026-12-10T00:00:00Z");
const solutions = [...Array(40).keys(), 7200].map((m, i) => ({ problem_id: `p${i}`, polarity: "proof", points: 10, created_at: new Date(start + m * 60_000).toISOString() }));
const s = profileStats({ solutions, events: [], info: () => ({ outcome: "open", fields: ["algebra"], source: null }) });
const html = (light) => renderToStaticMarkup(createElement(Charts, { s, handle: "ann", light }));
const all = (re, x) => [...x.matchAll(re)].map((m) => m[1]);
const marks = (x) => all(/class="hit"><title>([^<]*)</g, x);

test("without the switch the chart has one mark and one hover text for each proof", () => {
  const m = marks(html());
  assert.equal(m.length, 2 * 41); // (the desktop and the phone drawing)
  assert.ok(m.every((t, i) => t.includes(`+10 for p${i % 41} · `)), m[0]);
  assert.equal(html(false), html());
});

test("with it close proofs share a mark, and the names, the totals and the last point are the same", () => {
  const a = html(), b = html(true);
  assert.ok(marks(b).length <= 6);
  assert.ok(marks(b).some((t) => t.includes("proofs, the last p")));
  assert.deepEqual(all(/aria-label="([^"]*)"/g, b), all(/aria-label="([^"]*)"/g, a));
  const gained = (x) => marks(x).reduce((k, t) => k + Number(/\+(\d+) for/.exec(t)[1]), 0);
  assert.equal(gained(b), gained(a));
  const rest = (x) => x.replace(/<circle[^>]*class="hit"[^>]*>.*?<\/circle>/g, "").replace(/ d="[^"]*"/g, "");
  assert.equal(rest(b), rest(a));
});

test("the closed distribution says in words what the bars show, for a browser without JavaScript, and sends no bar", () => {
  const words = (rows, me) => /<noscript><p class="dist-cap">(.*)<\/p><\/noscript>/s.exec(renderToStaticMarkup(createElement(Distribution, { rows, me })))?.[1];
  const rows = [["ann", 3000], ["bob", 20], ["<i>", 1]];
  assert.equal(words(rows, 1), "3 people on this board: highest 3,000 points, median 20 points, lowest 1 point. This contributor is #2 with 20 points.");
  assert.equal(words([...rows, ["cid", 0]], -1), "4 people on this board: highest 3,000 points, median 10.5 points, lowest 0 points. This contributor is not listed.");
  assert.doesNotMatch(renderToStaticMarkup(createElement(Distribution, { rows, me: 1 })), /<svg|<rect/);
  assert.equal(words([], -1), undefined);
});

test("the page asks for the lighter drawing with the switch only", () => {
  assert.match(read("app/a/[handle]/page.tsx"), /light=\{profileCopiesOn\(\)\}/);
  const view = read("components/ProfileView.tsx");
  for (const part of ["const dots = !light ? ev :", "light ? <RankDistribution", ": <RankBars", "handle={h} light={light}", ": <Footprint touched={touched} solved={proofs.map(s => s.problem_id)} />"]) assert.ok(view.includes(part), part);
});
