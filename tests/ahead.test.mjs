// lib/ahead.ts: which links are fetched before the click, and when.
import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import ts from "typescript";
const code = ts.transpileModule(fs.readFileSync(new URL("../lib/ahead.ts", import.meta.url), "utf8"), { compilerOptions: { module: ts.ModuleKind.CommonJS, target: ts.ScriptTarget.ES2022 } }).outputText;
const here = { origin: "https://lefttosolve.com", pathname: "/solved" };
function load(saveData = false) {
  const on = {}, timers = new Map(), asked = [];
  let n = 0;
  const document = { addEventListener: (k, f) => { on[k] = f; }, removeEventListener: (k) => { delete on[k]; } };
  const module = { exports: {} };
  new Function("module", "exports", "process", "document", "window", "navigator", "location", "clearTimeout", code)(module, module.exports, { env: { NEXT_PUBLIC_AHEAD: "1" } }, document,
    { setTimeout: (f) => { timers.set(++n, f); return n; } }, { connection: { saveData } }, here, (t) => timers.delete(t));
  const stop = module.exports.startAhead((p) => asked.push(p));
  const tick = () => { const f = [...timers.values()]; timers.clear(); f.forEach((g) => g()); };
  const a = (path) => { const el = { href: here.origin + path, closest: () => el }; return el; };
  return { ...module.exports, on, asked, tick, stop, a };
}
const mouse = (target, more) => ({ target, pointerType: "mouse", button: 0, ...more });

test("never a personal page, a search, a minute-fresh page, another site or this page", () => {
  const { aheadKind } = load();
  for (const p of ["/account", "/account/work", "/login", "/submit", "/c/1/x", "/search", "/track", "/live/status", "/live/queue", "/", "/solved", "/api/live", "/contributors?by=week", "/join#api", "/owner", "/proposed", "/r/12"])
    assert.equal(aheadKind({ href: here.origin + p }, here), null, p);
  assert.equal(aheadKind({ href: "https://example.org/prizes" }, here), null);
  assert.equal(aheadKind({ href: here.origin + "/prizes", target: "_blank" }, here), null);
  assert.equal(aheadKind({ href: here.origin + "/prizes" }, here), "menu");
  assert.equal(aheadKind({ href: here.origin + "/p/Erdos7.erdos_7" }, here), "one");
});

test("a menu link after a rest, once; passing over it asks nothing", () => {
  const t = load(), link = t.a("/prizes");
  t.on.pointerover(mouse(link)); t.on.pointerover(mouse({ closest: () => null })); t.tick();
  assert.deepEqual(t.asked, []);
  t.on.pointerover(mouse(link)); t.on.pointerover(mouse(link)); t.tick();
  assert.deepEqual(t.asked, ["/prizes"]);
});

test("a problem only when the button goes down, and not to open it in a new tab", () => {
  const t = load(), link = t.a("/p/Erdos7.erdos_7");
  t.on.pointerover(mouse(link)); t.tick();
  t.on.pointerdown(mouse(link, { metaKey: true })); t.on.pointerdown(mouse(link, { button: 1 }));
  assert.deepEqual(t.asked, []);
  t.on.pointerdown(mouse(link));
  assert.deepEqual(t.asked, ["/p/Erdos7.erdos_7"]);
});

test("a finger that scrolls asks nothing; with data saving nothing is listened to", () => {
  const t = load(), touch = { target: t.a("/prizes"), pointerType: "touch", button: 0 };
  t.on.pointerdown(touch); t.on.pointercancel(touch); t.tick();
  assert.deepEqual(t.asked, []);
  t.on.pointerdown(touch); t.tick();
  assert.deepEqual(t.asked, ["/prizes"]);
  t.stop();
  assert.deepEqual(Object.keys(t.on), []);
  assert.deepEqual(Object.keys(load(true).on), []);
});
