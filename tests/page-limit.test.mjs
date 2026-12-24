import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { runInNewContext } from "node:vm";
import ts from "typescript";

// The limit on what is made for each request: certificates and searches (worker/entry.ts pageLimited).
const source = readFileSync(new URL("../worker/entry.ts", import.meta.url), "utf8");
const code = ts.transpile(source, { module: ts.ModuleKind.CommonJS, esModuleInterop: true });

function worker(max, broken = false) {
  const module = { exports: {} }, used = new Map(), renders = [];
  const handler = { fetch: (req) => { renders.push(new URL(req.url).pathname); return new Response("made", { headers: { "Content-Type": "text/html" } }); } };
  runInNewContext(code, {
    exports: module.exports, module, Headers, Request, Response, URL, setTimeout, console, TransformStream, TextDecoder, TextEncoder,
    caches: { default: { match: async () => undefined, put: async () => undefined } },
    require: (s) => (s === "vinext/server/fetch-handler" ? handler : s === "virtual:vite-rsc/assets-manifest" ? {} : assert.fail(s)),
  });
  const PAGE_RL = { async limit({ key }) { if (broken) throw new Error("down"); used.set(key, (used.get(key) ?? 0) + 1); return { success: used.get(key) <= max }; } };
  const get = (path, { ip = "192.0.2.1", ua = "Mozilla/5.0", method = "GET", env = { PAGE_RL } } = {}) => module.exports.default.fetch(
    new Request("https://lefttosolve.com" + path, { method, headers: { "User-Agent": ua, ...(ip ? { "CF-Connecting-IP": ip } : {}) } }), env, { waitUntil() {} });
  return { get, used, renders };
}

test("an address past its number gets 429 without a render, and another address does not", async () => {
  const w = worker(4);
  for (const p of ["/c/erdos-1/someone", "/search?q=prime", "/api/search?q=prime", "/api/certificate?problem=erdos-1&handle=someone"]) assert.equal((await w.get(p)).status, 200, p);
  const page = await w.get("/c/erdos-2/someone"), api = await w.get("/api/search?q=other");
  assert.deepEqual([page.status, api.status, page.headers.get("retry-after")], [429, 429, "60"]);
  assert.equal((await api.json()).error, "rate_limited");
  assert.equal((await w.get("/c/erdos-2/someone", { method: "HEAD" })).status, 429);
  assert.equal(w.renders.length, 4);
  assert.equal((await w.get("/c/erdos-2/someone", { ip: "192.0.2.2" })).status, 200);
});

test("crawlers share one number, whatever their address", async () => {
  const w = worker(2), ua = "Mozilla/5.0 (compatible; GPTBot/1.2)";
  const got = [];
  for (let i = 0; i < 4; i++) got.push((await w.get(`/c/erdos-${i}/someone`, { ip: `192.0.2.${i}`, ua })).status);
  assert.deepEqual(got, [200, 200, 429, 429]);
  assert.deepEqual([...w.used.keys()], ["crawlers"]);
});

test("the preview of a shared certificate does not fail because crawlers used up their number", async () => {
  const w = worker(1);
  for (const ip of ["192.0.2.1", "192.0.2.2"]) await w.get("/c/erdos-1/someone", { ip, ua: "Mozilla/5.0 (compatible; GPTBot/1.2)" });
  const previews = ["Twitterbot/1.0", "facebookexternalhit/1.1 (+http://www.facebook.com/externalhit_uatext.php)", "Mozilla/5.0 (compatible; Discordbot/2.0; +https://discordapp.com)",
    "Slackbot-LinkExpanding 1.0 (+https://api.slack.com/robots)", "LinkedInBot/1.0 (compatible; Mozilla/5.0)", "TelegramBot (like TwitterBot)", "WhatsApp/2.23.20.0"];
  for (const [i, ua] of previews.entries()) {
    assert.equal((await w.get("/c/erdos-1/someone", { ip: `198.51.100.${i}`, ua })).status, 200, ua);
    assert.equal((await w.get("/c/erdos-1/someone", { ip: `198.51.100.${i}`, ua })).status, 429, ua); // (still limited, each address for itself)
  }
});

test("every other page and the desk never ask the limiter", async () => {
  const w = worker(0);
  for (const p of ["/", "/live", "/live/status", "/search", "/contributors", "/p/erdos-1", "/a/someone", "/api/live", "/api/submit", "/api/queue", "/api/desk/next?handle=x", "/chemistry", "/login"]) {
    assert.equal((await w.get(p)).status, 200, p);
  }
  assert.equal((await w.get("/api/desk/claim", { method: "POST" })).status, 200);
  assert.equal(w.used.size, 0);
});

test("no binding, no address or a limiter that fails: no limit", async () => {
  assert.equal((await worker(0).get("/c/a/b", { env: {} })).status, 200);
  assert.equal((await worker(0).get("/c/a/b", { ip: null })).status, 200);
  assert.equal((await worker(0, true).get("/c/a/b")).status, 200);
});
