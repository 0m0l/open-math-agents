// The marks of the other languages leave only for the browsers that asked for one (worker/entry.ts render): the page of everyone
// else is the page without them, in the shared copies too. Run: node --experimental-strip-types --no-warnings --test tests/i18n-cache.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { runInNewContext } from "node:vm";
import ts from "typescript";
process.env.NEXT_PUBLIC_LANGS = "1";
const { agoT, dayT, langHead, num, ta, tr, tx } = await import("../lib/i18n.ts");
const code = ts.transpile(readFileSync(new URL("../worker/entry.ts", import.meta.url), "utf8"), { module: ts.ModuleKind.CommonJS, esModuleInterop: true, target: ts.ScriptTarget.ES2022 });
const WORD = Symbol.for("lts.marks");

const esc = (s) => String(s).replace(/&/g, "&amp;").replace(/"/g, "&quot;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
// What a person may write, with the shape of a mark: it must come out as it went in, in every form.
const EVIL = 'a "data-t":"1x","suppressHydrationWarning":true, \\"data-t\\":\\"1x\\", data-t="1x" ~ é 证明 \\ end';
const els = () => [["h1", tx("New here")], ["p", { ...tr("See <a>{who}</a> \\ {n}", { a: "/feed" }, { who: 'x"<y>\\', n: 4 }), title: "t" }], ["input", ta("title", "Menu", { n: 2 })],
  ["b", { ...tx("Menu"), ...ta("title", "Search") }], ["i", num(1234)], ["i", agoT("5 min ago")], ["i", dayT("2026-12-24")], ["p", { children: EVIL }], ["script", langHead({ fr: "/fr.js" })]];
const plain = (props) => (props.dangerouslySetInnerHTML?.__html.includes("lts_lang") ? { dangerouslySetInnerHTML: { __html: "" } }
  : Object.fromEntries(Object.entries(props).filter(([k]) => !k.startsWith("data-") && k !== "suppressHydrationWarning")));
/** The page (tags, then the payload in scripts) or the payload alone, as vinext writes them. `with`: which props are kept. */
function page(rsc, keep = (p) => p) {
  const list = els().map(([tag, p]) => [tag, keep(p)]);
  const row = `0:${JSON.stringify(list.map(([tag, p]) => ["$", tag, null, p]))}\n1:T${Buffer.byteLength(EVIL).toString(16)},${EVIL}2:"end"\n`;
  if (rsc) return row;
  const attrs = (p) => Object.entries(p).filter(([k]) => k === "title" || k.startsWith("data-")).map(([k, v]) => ` ${k}="${esc(v)}"`).join("");
  return `<html>${list.map(([tag, p]) => `<${tag}${attrs(p)}>${p.dangerouslySetInnerHTML?.__html ?? esc(p.children ?? "")}</${tag}>`).join("")}<script>push(${JSON.stringify(row).replace(/</g, "\\u003c").replace(/>/g, "\\u003e")})</script></html>`;
}

function worker(langs, cut) {
  const stored = new Map(), queued = [], module = { exports: {} };
  let renders = 0;
  const w = { answer: "" };
  const handler = { fetch: (req) => {
    renders++;
    const rsc = req.headers.get("rsc") === "1", bytes = new TextEncoder().encode(w.answer || page(rsc));
    const body = new ReadableStream({ start(c) { for (let i = 0; i < bytes.length; i += cut) c.enqueue(bytes.slice(i, i + cut)); c.close(); } });
    return Promise.resolve(new Response(body, { headers: { "Content-Type": rsc ? "text/x-component" : "text/html; charset=utf-8", "Cache-Control": "s-maxage=60", "Content-Length": String(bytes.length) } }));
  } };
  const cache = {
    async match(req) { const h = stored.get(req.url); return h ? new Response(h.body, { headers: h.headers }) : undefined; },
    async put(req, res) { stored.set(req.url, { body: await res.text(), headers: Object.fromEntries(res.headers) }); },
  };
  // the page's own code and the entry share one global object in a Worker: the word is handed over here
  const box = { exports: module.exports, module, Headers, Request, Response, URL, TransformStream, TextDecoder, TextEncoder, setTimeout, console, caches: { default: cache }, process: { env: langs === undefined ? {} : { NEXT_PUBLIC_LANGS: langs, LANGS_BUILD: "b1" } },
    require: (s) => (s === "vinext/server/fetch-handler" ? handler : {}) };
  Object.defineProperty(box, WORD, { get: () => globalThis[WORD], set: (v) => { globalThis[WORD] = v; } });
  runInNewContext(code, box);
  const get = async (path, headers = {}) => {
    const res = await module.exports.default.fetch(new Request(`https://lefttosolve.com${path}`, { headers }), {}, { waitUntil: (p) => queued.push(p) });
    const text = await res.text();
    await Promise.all(queued.splice(0));
    return { res, text };
  };
  return Object.assign(w, { get, stored, renders: () => renders });
}
const FR = { cookie: "x=1; lts_in=1; lts_lang=fr" }, HI = { cookie: "lts_lang=hi; lts_in=1" }, RSC = { rsc: "1" };
const clear = () => { delete globalThis[WORD]; };

for (const cut of [1, 7, 64, 1 << 20]) test(`marks for the readers of a language, none for the others (pieces of ${cut} bytes)`, async () => {
  clear();
  const marked = [page(false), page(true)], bare = [page(false, plain), page(true, plain)]; // no word yet: what a browser should get
  const w = worker("1", cut);
  for (const [i, h] of [[0, {}], [1, RSC]]) {
    for (const cookie of [{}, { cookie: "lts_in=1" }, { cookie: "lts_in=1; lts_lang=xx" }, { cookie: "lts_in=1; lts_lang=" }, { cookie: "xlts_lang=fr" }]) assert.equal((await w.get("/faq", { ...h, ...cookie })).text, bare[i]);
    const { res, text } = await w.get("/faq", { ...h, ...FR });
    assert.equal(text, marked[i]);
    assert.equal(res.headers.get("content-length"), null);
  }
  assert.ok(globalThis[WORD]?.length === 12);
  for (const { body } of w.stored.values()) assert.ok(!body.includes(globalThis[WORD]), "the word never leaves");
  clear();
});

test("a payload cut anywhere between two scripts: the word is gone, and what the scripts add up to is what a browser should get", async () => {
  clear();
  const next = '")</script><script>((self[Symbol.for("vinext.navigationRuntime")]??={bootstrap:{routeManifest:null},functions:{}}).bootstrap.rsc??={rsc:[]}).rsc.push("';
  const w = worker("1", 1 << 20);
  await w.get("/faq");
  const row = page(true), good = page(true, plain), word = globalThis[WORD], at = row.indexOf(word);
  const bare = (x) => x.replace(/"data-[a-z]+":"(?:[^"\\]|\\.)*",|"suppressHydrationWarning":true,/g, ""); // what is left of the cut mark
  assert.ok(at > 0);
  for (let i = at - 30; i < at + 240; i++) {
    const lit = (x) => JSON.stringify(x).slice(1, -1).replace(/</g, "\\u003c");
    w.answer = `<html><script>push("${lit(row.slice(0, i))}${next}${lit(row.slice(i))}")</script></html>`;
    for (const h of [{}, FR]) {
      const { text } = await w.get(`/about?${i}${h.cookie ? "f" : ""}`, h);
      assert.ok(!text.includes(word), `cut at ${i}`);
      const said = JSON.parse(`"${text.split('push("').slice(1).map((x) => x.split('")</script>')[0]).join("")}"`);
      assert.ok(!said.includes(word), `cut at ${i}`);
      if (h.cookie) assert.equal(said, row.replaceAll(word, "")); else JSON.parse(said.split("\n")[0].slice(2)), assert.equal(bare(said), bare(good));
    }
  }
  clear();
});

test("one more copy of a page, for all the languages together, and only once one of them asks", async () => {
  const w = worker("1", 4096);
  await w.get("/"); await w.get("/", { cookie: "lts_in=1" });
  assert.deepEqual([w.stored.size, w.renders()], [1, 1]);
  const fr = await w.get("/", FR), hi = await w.get("/", HI);
  assert.deepEqual([w.stored.size, w.renders(), hi.res.headers.get("x-page-cache")], [2, 2, "HIT"]);
  assert.equal(fr.text, hi.text);
  // out of date: each copy is made again as what it is
  for (const e of w.stored.values()) e.headers["x-page-cache-fresh-until"] = "1";
  const before = [...w.stored.values()].map((e) => e.body);
  await w.get("/"); await w.get("/", FR);
  assert.equal(w.renders(), 4);
  assert.deepEqual([...w.stored.values()].map((e) => e.body), before);
  await w.get("/solved", RSC); await w.get("/solved", { ...RSC, ...FR });
  for (const e of w.stored.values()) e.headers["x-page-cache-fresh-until"] = "1";
  const both = [...w.stored.values()].map((e) => e.body);
  await w.get("/solved", RSC); await w.get("/solved", { ...RSC, ...HI });
  assert.deepEqual([...w.stored.values()].map((e) => e.body), both);
  clear();
});

test("switched off, the page passes as it is and the cookies change nothing", async () => {
  for (const off of [undefined, "0"]) {
    const w = worker(off, 4096), text = page(false);
    assert.equal((await w.get("/")).text, text);
    assert.equal((await w.get("/", FR)).res.headers.get("x-page-cache"), "HIT");
    assert.equal(w.stored.size, 1);
    assert.equal(globalThis[WORD], undefined);
  }
});

test("a sentence with a very long value is not marked: its value would leave its props", () => {
  assert.deepEqual(tx("Hello {who}", { who: "x".repeat(1000) }), { children: `Hello ${"x".repeat(1000)}` });
});
