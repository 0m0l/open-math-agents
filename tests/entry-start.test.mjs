// The Worker's start: worker/entry.ts loads the application only for a request that must be rendered.
import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import ts from "typescript";

const source = fs.readFileSync(new URL("../worker/entry.ts", import.meta.url), "utf8");
const code = ts.transpileModule(source, { compilerOptions: { module: ts.ModuleKind.CommonJS, target: ts.ScriptTarget.ES2022, esModuleInterop: true } }).outputText;

function worker({ broken = false } = {}) {
  const seen = { loads: 0, renders: 0, puts: 0 }, kept = new Map(), waits = [];
  const cache = {
    match: async (k) => kept.get(k.url)?.clone(),
    put: async (k, r) => { seen.puts++; kept.set(k.url, new Response(await r.text(), r)); },
  };
  const module = { exports: {} };
  const require = (s) => {
    if (s === "virtual:vite-rsc/assets-manifest") return { a: 1 };
    assert.equal(s, "vinext/server/fetch-handler");
    seen.loads++;
    if (broken) throw new Error("not loaded"); // (at each import: the runtime keeps a file's error as long as the isolate lives)
    return { __esModule: true, default: { fetch: async () => { seen.renders++; return new Response("<p>page</p>", { headers: { "content-type": "text/html", "cache-control": "s-maxage=60" } }); } } };
  };
  new Function("module", "exports", "require", "process", "globalThis", "console", code)(module, module.exports, require, { env: {} }, { caches: { default: cache } }, { ...console, error() {} });
  const get = async (path, headers) => {
    const r = await module.exports.default.fetch(new Request(`https://lefttosolve.com${path}`, { headers }), {}, { waitUntil: (p) => waits.push(p) });
    const text = await r.text();
    await Promise.all(waits.splice(0));
    return { status: r.status, text, cache: r.headers.get("x-page-cache") };
  };
  return { get, seen, kept };
}

test("only the scripts' list is imported at the top", () => {
  const at = [...source.matchAll(/^(?:import|export)\s[^;]*?from\s+"([^"]+)"/gm)].map((m) => m[1]);
  assert.deepEqual(at, ["virtual:vite-rsc/assets-manifest"]);
});

test("a stored page and a redirect never load the application", async () => {
  const first = worker();
  await first.get("/prizes");
  assert.deepEqual([first.seen.loads, first.seen.renders, first.seen.puts], [1, 1, 1]);
  const fresh = worker(); // (a new isolate, with the data centre's cache)
  for (const [k, v] of first.kept) fresh.kept.set(k, v);
  const r = await fresh.get("/prizes", { cookie: "lts_session=x" });
  assert.deepEqual([r.status, r.cache, r.text], [200, "HIT", "<p>page</p>"]);
  assert.equal((await fresh.get("/prizes.")).status, 308);
  assert.deepEqual([fresh.seen.loads, fresh.seen.renders], [0, 0]);
});

test("the pages of one person still reach the application each time, and are not stored", async () => {
  const w = worker();
  await w.get("/account", { cookie: "lts_session=x" });
  await w.get("/account", { cookie: "lts_session=y" });
  assert.deepEqual([w.seen.renders, w.seen.puts], [2, 0]);
});

test("an application that cannot be loaded: 503 for what must be rendered, stored pages and redirects as before", async () => {
  const good = worker(), w = worker({ broken: true });
  await good.get("/prizes");
  for (const [k, v] of good.kept) w.kept.set(k, v);
  for (const p of ["/about", "/about", "/api/stats"]) assert.equal((await w.get(p)).status, 503, p);
  assert.deepEqual([(await w.get("/prizes")).text, (await w.get("/prizes.")).status, w.seen.puts], ["<p>page</p>", 308, 0]);
});
