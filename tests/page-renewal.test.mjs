// A stored page past its time: served at once, and made again once it has left (worker/entry.ts afterAnswer, claim, madeMeanwhile).
// Run: node --experimental-strip-types --no-warnings --test tests/page-renewal.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { runInNewContext } from "node:vm";
import ts from "typescript";

const source = ts.transpile(readFileSync(new URL("../worker/entry.ts", import.meta.url), "utf8"), { module: ts.ModuleKind.CommonJS, esModuleInterop: true, target: ts.ScriptTarget.ES2022 });
const ORIGIN = "https://lefttosolve.com", WORD = Symbol.for("lts.marks");
const PERSON = { "User-Agent": "Mozilla/5.0" };

/** One build of the Worker on a shared page cache. */
function worker(stored, { assets = "a.js", env = {}, at = () => Date.now(), answer = (p) => ({ body: `${assets} ${p}` }) } = {}) {
  const renders = [], queued = [], module = { exports: {} };
  const handler = { fetch: async (req) => {
    const p = new URL(req.url).pathname, a = answer(p);
    renders.push(p);
    if (a.wait) await a.wait;
    return new Response(a.status === 308 ? null : `<html>${a.body}`, { status: a.status ?? 200, headers: { "Content-Type": "text/html", "Cache-Control": "no-store", "x-vinext-cache": "MISS", ...a.headers } });
  } };
  const cache = {
    async match(req) {
      const h = stored.get(req.url);
      if (!h || at() >= h.gone) return undefined;
      return new Response(h.body, { headers: h.headers });
    },
    async put(req, res) {
      const headers = Object.fromEntries(res.headers), life = Number(/max-age=(\d+)/.exec(headers["cache-control"])[1]);
      stored.set(req.url, { body: await res.text(), headers, gone: at() + life * 1000 });
    },
    async delete(req) { return stored.delete(req.url); },
  };
  class Clock extends Date { static now() { return at(); } }
  const box = { exports: module.exports, module, Headers, Request, Response, URL, setTimeout, console: { error() {}, log() {} }, Date: Clock, TransformStream, TextDecoder, TextEncoder,
    caches: { default: cache }, process: { env }, require: (name) => (name === "vinext/server/fetch-handler" ? handler : { js: assets }) };
  Object.defineProperty(box, WORD, { get: () => globalThis[WORD], set: (v) => { globalThis[WORD] = v; } });
  runInNewContext(source, box);
  const get = async (p, headers = PERSON, wait = true) => {
    const res = await module.exports.default.fetch(new Request(ORIGIN + p, { headers }), {}, { waitUntil: (x) => queued.push(x) });
    const seen = { status: res.status, body: await res.text(), cache: res.headers.get("x-page-cache"), headers: res.headers };
    if (wait) while (queued.length) await Promise.all(queued.splice(0));
    return seen;
  };
  return { get, renders, settle: async () => { while (queued.length) await Promise.all(queued.splice(0)); } };
}
test("a stored page past its time leaves before its render begins; two visits, one render", async () => {
  let now = Date.parse("2026-12-24T12:00:00Z");
  const stored = new Map(), one = worker(stored, { at: () => now });
  await one.get("/board");
  now += 130_000;
  assert.equal((await one.get("/board", PERSON, false)).cache, "STALE");
  assert.equal((await one.get("/board", PERSON, false)).cache, "STALE");
  assert.equal(one.renders.length, 1);
  await one.settle();
  assert.equal(one.renders.length, 2);
  assert.equal((await one.get("/board")).cache, "HIT");
});

test("a renewal that was cut off does not stop the next ones, and a page another isolate made is not made twice", async () => {
  let now = Date.parse("2026-12-24T12:00:00Z"), wait = null;
  const stored = new Map(), at = () => now, one = worker(stored, { at, answer: (p) => ({ body: p, wait }) }), pause = () => new Promise((r) => setTimeout(r, 500));
  await one.get("/board");
  now += 130_000;
  wait = new Promise(() => {}); // (Cloudflare cancels it: it never ends)
  assert.equal((await one.get("/board", PERSON, false)).cache, "STALE");
  await pause();
  assert.equal(one.renders.length, 2);
  wait = null;
  now += 61_000;
  assert.equal((await one.get("/board", PERSON, false)).cache, "STALE");
  await pause();
  assert.equal(one.renders.length, 3, "made again");
  assert.equal((await one.get("/board", PERSON, false)).cache, "HIT");
  now += 130_000;
  const a = worker(stored, { at }), b = worker(stored, { at });
  assert.equal((await b.get("/board", PERSON, false)).cache, "STALE");
  stored.clear();
  await a.get("/board"); // (stored while b waits)
  await b.settle();
  assert.deepEqual([a.renders.length, b.renders.length], [1, 0]);
});
