// What a click costs (worker/entry.ts, scripts/stable_compat_id.mjs): the shared pages stored from their first render, and the id of
// client navigations the same as long as the scripts are, so that a page stored before a deploy still takes the next page's data.
import assert from "node:assert/strict";
import fs, { readFileSync } from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { runInNewContext } from "node:vm";
import ts from "typescript";
import { clientId, layoutSources, replaceId, stableCompatId } from "../scripts/stable_compat_id.mjs";

const source = readFileSync(new URL("../worker/entry.ts", import.meta.url), "utf8");
const ORIGIN = "https://lefttosolve.com";

/** One build of the Worker on a shared page cache. */
function worker(stored, { id = "client-a", identity = "build-1", assets = { a: "x.js" }, answer = {}, on = "1", payload = () => "0:payload" } = {}) {
  const renders = [], queued = [], module = { exports: {} };
  const handler = { fetch: (req) => {
    const rsc = req.headers.get("rsc") === "1";
    renders.push(`${rsc ? "data" : "page"} ${new URL(req.url).pathname}`);
    return new Response(rsc ? payload() : "<html>", { status: 200, headers: { "Content-Type": rsc ? "text/x-component" : "text/html", "Cache-Control": "no-store, must-revalidate",
      "x-vinext-cache": "MISS", ...(rsc ? { "x-vinext-rsc-compatibility-id": id } : {}), ...answer } });
  } };
  const cache = {
    async match(req) { const h = stored.get(req.url); return h ? new Response(h.body, { headers: h.headers }) : undefined; },
    async put(req, res) { stored.set(req.url, { body: await res.text(), headers: Object.fromEntries(res.headers) }); },
  };
  runInNewContext(ts.transpile(source, { module: ts.ModuleKind.CommonJS, esModuleInterop: true }), {
    exports: module.exports, module, Headers, Request, Response, URL, setTimeout, console, caches: { default: cache },
    process: { env: { NEXT_PUBLIC_FAST_CLICKS: on, __VINEXT_RSC_COMPATIBILITY_ID: id, __VINEXT_RSC_BUILD_IDENTITY: identity } },
    require: (name) => name === "vinext/server/fetch-handler" ? handler : assets,
  });
  const get = async (p, headers = {}) => {
    const res = await module.exports.default.fetch(new Request(ORIGIN + p, { headers: { "User-Agent": "Mozilla/5.0", ...headers } }), {}, { waitUntil: (x) => queued.push(x) });
    await res.text();
    await Promise.all(queued.splice(0));
    return res;
  };
  return { get, click: (p) => get(`${p}?_rsc=abc`, { rsc: "1" }), renders };
}

const SHARED = ["/status", "/join", "/about", "/faq", "/impact", "/map", "/privacy", "/sponsors", "/support", "/terms", "/verify",
  "/papers", "/papers/how", "/papers/wanted", "/letters", "/letters/x", "/news", "/news/x"];

test("a page the same for everybody is rendered once, opened or clicked", async () => {
  for (const p of SHARED) {
    const w = worker(new Map());
    await w.get(p);
    assert.equal((await w.get(p)).headers.get("x-page-cache"), "HIT", p);
    await w.click(p);
    assert.equal((await w.click(p)).headers.get("x-page-cache"), "HIT", p);
    assert.deepEqual(w.renders, [`page ${p}`, `data ${p}`]);
  }
});

test("what belongs to one person, and what is no plain page, is still never stored", async () => {
  for (const p of ["/account", "/account/work", "/login", "/submit", "/proposed", "/owner/proposals", "/c/x/y", "/api/stats", "/join.txt"]) {
    const stored = new Map(), w = worker(stored);
    await w.get(p); await w.click(p); await w.get(p);
    assert.equal(stored.size, 0, p);
  }
  for (const answer of [{ "Set-Cookie": "a=1" }, { "x-vinext-cache": "STALE" }]) {
    const stored = new Map(), w = worker(stored, { answer });
    await w.click("/faq");
    assert.equal(stored.size, 0, JSON.stringify(answer));
  }
  const stored = new Map(), dynamic = worker(stored, { answer: { "x-vinext-cache": "" } });
  await dynamic.get("/faq");
  assert.equal(stored.size, 0, "a page vinext calls dynamic");
});

test("a deploy that changes no script keeps the pages, and renders the clicks again: their copies are never older than the build", async () => {
  const stored = new Map();
  const one = worker(stored);
  await one.get("/status"); await one.click("/status");
  const data = worker(stored, { identity: "build-2" });
  await data.get("/status"); await data.click("/status");
  assert.deepEqual(data.renders, ["data /status"]);
  const scripts = worker(stored, { id: "client-b", identity: "build-3", assets: { a: "y.js" } });
  await scripts.get("/status"); await scripts.click("/status");
  assert.deepEqual(scripts.renders, ["page /status", "data /status"]);
});

function build(dir, { id, buildId, script = "client", manifest = "export default {}", layout = "export default 1;" }) {
  const at = (p, text) => { const f = path.join(dir, p); fs.mkdirSync(path.dirname(f), { recursive: true }); fs.writeFileSync(f, text); };
  at("app/layout.tsx", layout);
  at("client/_next/static/chunks/a.js", script);
  at(`client/_next/static/${buildId}/_buildManifest.js`, "self.x=1");
  at("rsc/__vite_rsc_assets_manifest.js", manifest);
  at("rsc/index.js", `const id=\`${id}\``);
  at("rsc/index.js.map", id);
  at("rsc/ssr/index.js", `{compatibilityId:"${id}"}`);
  const env = (name) => ({ config: { root: dir, define: { "process.env.__VINEXT_RSC_COMPATIBILITY_ID": JSON.stringify(id) }, build: { outDir: name } } });
  return { environments: { client: env("client"), rsc: env("rsc"), ssr: env("rsc/ssr") } };
}
const ONE = "e260c45e-2409-4b0b-80f9-0b25d638b31a", TWO = "671f8682-3443-41ed-80fa-761154777b40";
const temp = (t) => { const d = fs.mkdtempSync(path.join(os.tmpdir(), "compat-")); t.after(() => fs.rmSync(d, { recursive: true, force: true })); return d; };

test("two builds with the same scripts get the same id, in every server file; another script or list, another id", async (t) => {
  const idOf = async (o) => {
    const dir = temp(t);
    await stableCompatId().buildApp.handler(build(dir, o));
    const [a, b] = ["rsc/index.js", "rsc/ssr/index.js"].map((f) => /client-[0-9a-f]{32}/.exec(readFileSync(path.join(dir, f), "utf8"))?.[0]);
    assert.ok(a);
    assert.equal(a, b);
    assert.ok(!readFileSync(path.join(dir, "rsc/index.js"), "utf8").includes(o.id));
    return a;
  };
  const first = await idOf({ id: ONE, buildId: "one" });
  assert.equal(await idOf({ id: TWO, buildId: "two" }), first);
  assert.notEqual(await idOf({ id: TWO, buildId: "two", script: "changed" }), first);
  assert.notEqual(await idOf({ id: TWO, buildId: "two", manifest: "export default {b:1}" }), first);
  assert.notEqual(await idOf({ id: TWO, buildId: "two", layout: "export default 2;" }), first);
});

test("a changed layout, header, section style or switch gives another id: a click would keep the old one around the new page", (t) => {
  const dir = temp(t), at = (p, text) => { const f = path.join(dir, p); fs.mkdirSync(path.dirname(f), { recursive: true }); fs.writeFileSync(f, text); };
  const site = {
    "app/layout.tsx": 'import Nav from "@/components/Nav";\nimport "./globals.css";\nimport META from "@/data/gen/site_meta.json";',
    "components/Nav.tsx": 'import SignOut from "./SignOut";\nimport { HINT } from "@/lib/hint";\nimport { login } from "@/lib/auth";',
    "components/SignOut.tsx": 'import { WORDS } from "@/lib/words";',
    "lib/words.ts": "export const WORDS = 1;", "lib/hint.ts": "export const HINT = 1;", "lib/auth.ts": 'import "@/lib/catalog";',
    "app/cs/layout.tsx": 'import {\n  CSS,\n} from "../../lib/cs-style";', "lib/cs-style.ts": "export const CSS = 1;",
    "app/cs/deep/template.tsx": "export default 1;",
    "cloudflare.config.ts": 'ACCOUNT_SIGNOUT: bindings.text("0")',
  };
  const other = { "lib/catalog.ts": "export const N = 1;", "app/cs/page.tsx": "export default 1;", "app/globals.css": "a{}", "data/gen/site_meta.json": "{}" };
  for (const [p, text] of Object.entries({ ...site, ...other })) at(p, text);
  const now = () => JSON.stringify(layoutSources(dir)), first = now();
  assert.equal(now(), first);
  for (const p of Object.keys(site)) {
    at(p, `${site[p]} // changed`);
    assert.notEqual(now(), first, p);
    at(p, site[p]);
  }
  for (const p of Object.keys(other)) at(p, `${other[p]} `);
  assert.equal(now(), first, "the catalogue, a page, a figure of the footer: the id stays");
  process.env.NEXT_PUBLIC_CLICK_COST_TEST = "1";
  try { assert.notEqual(now(), first); } finally { delete process.env.NEXT_PUBLIC_CLICK_COST_TEST; }
  at("client/a.js", "x"); at("m.js", "y");
  const id = (l) => clientId(path.join(dir, "client"), path.join(dir, "m.js"), l);
  assert.notEqual(id([["a", "1"]]), id([["a", "2"]]));
  // The site's own header: its sign-out button and the inline script are found, the catalogue is not.
  const real = layoutSources(new URL("..", import.meta.url).pathname).map(([f]) => f);
  for (const f of ["app/layout.tsx", "app/cs/layout.tsx", "components/Nav.tsx", "lib/loginhint.ts", "lib/cs-style.ts", "cloudflare.config.ts"]) assert.ok(real.includes(f), f);
  if (/components\/SignOut/.test(readFileSync(new URL("../components/Nav.tsx", import.meta.url), "utf8"))) for (const f of ["components/SignOut.tsx", "lib/signout.ts"]) assert.ok(real.includes(f), f);
  assert.ok(!real.some((f) => /^(data|content)\/|lib\/(catalog|db)\.ts$/.test(f)), real.join(" "));
});

test("when the build is not as expected the random id stays, and the build goes on", async (t) => {
  const dir = temp(t), b = build(dir, { id: ONE, buildId: "one" }), warn = console.warn, said = [];
  console.warn = (m) => said.push(m);
  try {
    b.environments.rsc.config.define = {};
    await stableCompatId().buildApp.handler(b);
  } finally { console.warn = warn; }
  assert.equal(said.length, 1);
  assert.ok(readFileSync(path.join(dir, "rsc/index.js"), "utf8").includes(ONE));
  assert.equal(replaceId([path.join(dir, "rsc")], TWO, "x"), 0);
  assert.match(clientId(path.join(dir, "client/_next/static"), path.join(dir, "rsc/__vite_rsc_assets_manifest.js")), /^client-[0-9a-f]{32}$/);
});

test("switched off (unset or 0), nothing changes", async () => {
  for (const on of ["", "0"]) {
    const stored = new Map(), w = worker(stored, { on });
    for (const p of SHARED) { await w.get(p); await w.click(p); }
    assert.equal(stored.size, 0);
  }
  assert.match(readFileSync(new URL("../vite.config.ts", import.meta.url), "utf8"), /process\.env\.NEXT_PUBLIC_FAST_CLICKS === "1" \? \[stableCompatId\(\)\] : \[\]/);
});

test("a click on a page that threw (a 200 whose payload has an error row) is not stored, and leaves the last good copy", async () => {
  const stored = new Map();
  let body = '0:{"a":"$1"}\n2:T3,abc1:E{"digest":"123"}\n'; // (a text row has no line end)
  const w = worker(stored, { payload: () => body });
  await w.click("/a/alice");
  assert.equal(stored.size, 0);
  body = "0:good";
  await w.click("/a/alice");
  assert.equal(stored.size, 1);
  const [k, v] = [...stored][0];
  stored.set(k, { ...v, headers: { ...v.headers, "x-page-cache-fresh-until": "1" } }); // (past its time: rendered again in the background)
  body = '1:E{"digest":"123"}\n';
  assert.equal((await w.click("/a/alice")).headers.get("x-page-cache"), "STALE");
  assert.equal(stored.get(k).body, "0:good");
});
