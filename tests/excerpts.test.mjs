// The statement excerpts of list rows (lib/d1.ts excerpts): the two tables are asked at once, a row already read is not asked again for ten minutes,
// and one table failing leaves the rows of the other.
// Run: node --experimental-strip-types --no-warnings --test tests/excerpts.test.mjs
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

const asked = [];
let down = null, open = 0, most = 0;
globalThis.__env = { CATALOG: { prepare: (sql) => ({ bind: (...ids) => ({ all: async () => {
  asked.push(ids);
  most = Math.max(most, ++open);
  await new Promise((r) => setTimeout(r, 5));
  open--;
  if (down && sql.includes(down)) throw new Error("D1 is down");
  return { results: sql.includes("mo_detail") ? [{ data: JSON.stringify({ "mo-5": { statement: "five" } }) }] : ids.filter((id) => id !== "none").map((id) => ({ id, s: `text of ${id}` })) };
} }) }) } };
const STUBS = { "server-only": "export {};", "cloudflare:workers": "export const env = globalThis.__env;" };
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(STUBS, name)) return { url: `stub:${name}`, shortCircuit: true, format: "module" };
    if (!name.startsWith("@/")) return next(name, ctx);
    const json = name.endsWith(".json");
    const got = next(new URL(`../${name.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, ctx);
    return json ? { ...got, importAttributes: { type: "json" } } : got;
  },
  load: (url, ctx, next) => (url.startsWith("stub:") ? { source: STUBS[url.slice(5)], format: "module", shortCircuit: true } : next(url, ctx)),
});
let now = 1e12;
Date.now = () => now;
const { excerpts } = await import("../lib/d1.ts");
const rows = [{ id: "mo-5", shard: 1 }, { id: "a", shard: 0 }, { id: "none", shard: 0 }];

test("both tables at once, then only what was not found, then all again after ten minutes", async () => {
  const want = { "mo-5": "five", a: "text of a" };
  assert.deepEqual(Object.fromEntries(await excerpts(rows, 97)), want);
  assert.equal(most, 2);
  asked.length = 0;
  assert.deepEqual(Object.fromEntries(await excerpts(rows, 97)), want);
  assert.deepEqual(asked, [["none"]]);
  now += 600_000;
  asked.length = 0;
  await excerpts(rows, 97);
  assert.equal(asked.length, 2);
});

test("one table down: the rows of the other keep their text", async () => {
  down = "mo_detail";
  now += 600_000;
  assert.deepEqual(Object.fromEntries(await excerpts(rows, 97)), { a: "text of a" });
});
