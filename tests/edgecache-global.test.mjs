// The global tier of cachedJSON (lib/edgecache.ts, opts.global): a value one data centre computed is kept in Workers KV
// and used by the others within its ttl, instead of each data centre recomputing it (for the merges with the ledger, a
// whole ledger rebuild). Its `at` still decides freshness; a fallback (cachedIfOk, ok false) never reaches KV; keys
// without `global` never touch KV. Each isolate() is a fresh copy of the module (a fresh isolate, or another data
// centre: there is no Cache API here, so the only shared store is the KV stub).
// Run: node --experimental-strip-types --no-warnings --test tests/edgecache-global.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

registerHooks({
  resolve(specifier, context, next) {
    if (specifier === "cloudflare:workers") return { url: "stub:cloudflare-workers", shortCircuit: true, format: "module" };
    return next(specifier, context);
  },
  load(url, context, next) {
    if (url === "stub:cloudflare-workers") {
      return {
        format: "module", shortCircuit: true,
        source: "export const env = globalThis.__env; export function waitUntil(p) { globalThis.__pending.push(p); }",
      };
    }
    return next(url, context);
  },
});

const kvData = new Map();
const kvLog = { gets: 0, puts: [] };
globalThis.__env = {
  DESK_KV: {
    async get(k, o) {
      kvLog.gets++;
      assert.equal(o?.type, "text");
      return kvData.has(k) ? kvData.get(k) : null;
    },
    async put(k, v, o) {
      kvLog.puts.push({ k, o });
      kvData.set(k, v);
    },
  },
};
globalThis.__pending = [];
/** Runs what the responses left in waitUntil (the KV writes). */
const settle = async () => {
  while (globalThis.__pending.length) await Promise.allSettled(globalThis.__pending.splice(0));
};

let now = Date.parse("2026-12-09T12:00:00Z");
Date.now = () => now;
let iso = 0;
async function isolate() {
  const mod = await import(`../lib/edgecache.ts?global=${++iso}`);
  const runs = new Map();
  const tag = iso;
  const compute = (key, ok = true) => async () => {
    runs.set(key, (runs.get(key) ?? 0) + 1);
    return { value: { key, by: tag, n: runs.get(key) }, ok };
  };
  return {
    ...mod,
    tag,
    runs: (key) => runs.get(key) ?? 0,
    get: (key, ttl = 300, opts = { global: true }, ok = true) => mod.cachedIfOk(key, ttl, compute(key, ok), opts),
  };
}

test("a merge computed in one data centre is used by another within its ttl", async () => {
  const a = await isolate();
  const r1 = await a.get("g:stats");
  assert.equal(r1.value.by, a.tag);
  await settle();
  assert.equal(kvLog.puts.at(-1).k, "json1:g:stats");
  assert.ok(kvLog.puts.at(-1).o.expirationTtl >= 60);
  now += 200_000;
  const b = await isolate();
  const r2 = await b.get("g:stats");
  assert.deepEqual(r2, { value: { key: "g:stats", by: a.tag, n: 1 }, ok: true });
  assert.equal(b.runs("g:stats"), 0);
});

test("a network copy past its ttl is not used as fresh: the value is computed again", async () => {
  const a = await isolate();
  await a.get("g:lb2:60", 60);
  await settle();
  now += 61_000;
  const b = await isolate();
  const r = await b.get("g:lb2:60", 60);
  assert.equal(r.value.by, b.tag);
  assert.equal(b.runs("g:lb2:60"), 1);
});

test("with staleFor, a stale network copy is shown at once and refreshed after the response", async () => {
  const a = await isolate();
  await a.get("g:lb2:1440", 60, { global: true, staleFor: 900 });
  await settle();
  now += 120_000;
  const b = await isolate();
  const r = await b.get("g:lb2:1440", 60, { global: true, staleFor: 900 });
  assert.equal(r.value.by, a.tag); // the stale copy, at once
  await settle(); // the background refresh
  assert.equal(b.runs("g:lb2:1440"), 1);
  const c = await isolate();
  assert.equal((await c.get("g:lb2:1440", 60, { global: true, staleFor: 900 })).value.by, b.tag);
  assert.equal(c.runs("g:lb2:1440"), 0);
});

test("a fallback (ok false) is never written to KV", async () => {
  const a = await isolate();
  const before = kvLog.puts.length;
  const r = await a.get("g:fallback", 300, { global: true }, false);
  assert.equal(r.ok, false);
  await settle();
  assert.equal(kvLog.puts.length, before);
  assert.equal(kvData.has("json1:g:fallback"), false);
});

test("keys without global never read or write KV", async () => {
  const a = await isolate();
  const gets = kvLog.gets, puts = kvLog.puts.length;
  await a.get("local:problem?x", 300, {});
  await settle();
  now += 301_000;
  await a.get("local:problem?x", 300, {});
  await settle();
  assert.equal(kvLog.gets, gets);
  assert.equal(kvLog.puts.length, puts);
  assert.equal(a.runs("local:problem?x"), 2);
});

test("an unreadable or malformed network copy is ignored", async () => {
  kvData.set("json1:g:bad", "{not json");
  kvData.set("json1:g:noat", JSON.stringify({ value: 1 }));
  const a = await isolate();
  assert.equal((await a.get("g:bad")).value.by, a.tag);
  assert.equal((await a.get("g:noat")).value.by, a.tag);
});

test("a network copy within ttl is also stored in the data centre's cache for its other isolates", async () => {
  const colo = new Map();
  globalThis.caches = { default: {
    async match(req) { const t = colo.get(req.url); return t === undefined ? undefined : new Response(t); },
    async put(req, res) { colo.set(req.url, await res.text()); },
    async delete(req) { return colo.delete(req.url); },
  } };
  try {
    const a = await isolate();
    await a.get("g:colo");
    await settle();
    colo.clear(); // another data centre: only KV has it
    now += 10_000;
    const b = await isolate();
    assert.equal((await b.get("g:colo")).value.by, a.tag);
    await settle();
    const stored = [...colo.entries()].find(([u]) => u.includes(encodeURIComponent("g:colo")));
    assert.ok(stored, "stored in the data centre's cache");
    assert.equal(JSON.parse(stored[1]).value.by, a.tag);
    // A second isolate of that data centre now reads it from there, KV untouched.
    const gets = kvLog.gets;
    const c = await isolate();
    assert.equal((await c.get("g:colo")).value.by, a.tag);
    assert.equal(kvLog.gets, gets);
  } finally {
    delete globalThis.caches;
  }
});

test("the public queue counter keeps the original 30s expiry across isolates, even with a 60s KV minimum", async () => {
  const count = async i => i.cachedJSON("submit-counts-v1", 30, async () => ({ queued: i.tag }), { global: true });
  const a = await isolate();
  assert.equal((await count(a)).queued, a.tag);
  await settle();
  now += 29999;
  assert.equal((await count(await isolate())).queued, a.tag);
  now++;
  const b = await isolate();
  assert.equal((await count(b)).queued, b.tag);
  await settle();
});
