// The other languages of the site (lib/i18n.ts, docs/languages.md): every sentence is in every language file, with the same
// values and elements, and the browser part puts it in place. Run: node --experimental-strip-types --no-warnings --test tests/i18n.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import vm from "node:vm";
process.env.NEXT_PUBLIC_LANGS = "1";
const { fit, isLang, langCookie, langHead, LANGS, sentenceId, ta, tas, tr, tx, num } = await import("../lib/i18n.ts");
const { CODES, langFile, readLang, sentences, tagsOf, varsOf } = await import("../scripts/build_i18n.mjs");
const source = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const used = await sentences(), all = [...used.keys()];
const tables = Object.fromEntries(CODES.map((c) => [c, readLang(c)]));
const forms = (v) => (v === null ? [] : typeof v === "string" ? [v] : Object.values(v));
const sorted = (s) => s.split(" ").sort().join(" ");

test("every sentence of the site is in every language file, and nothing else is", () => {
  assert.ok(all.length > 600, `only ${all.length} sentences found`);
  for (const c of CODES) {
    const missing = all.filter((s) => !Object.hasOwn(tables[c], s)), extra = Object.keys(tables[c]).filter((s) => !used.has(s));
    assert.deepEqual(missing, [], `${c}: run node scripts/build_i18n.mjs --todo`);
    assert.deepEqual(extra, [], `${c}: no longer used, run node scripts/build_i18n.mjs --todo`);
  }
});

test("a translation has the values and the elements of the English sentence, and is not empty", () => {
  for (const c of CODES) for (const [s, v] of Object.entries(tables[c])) {
    if (v !== null && typeof v !== "string") assert.ok(varsOf(s).split(" ").includes("n") && typeof v.other === "string", `${c}: forms need {n} and "other": ${s}`);
    for (const t of forms(v)) {
      assert.ok(t.trim(), `${c}: empty: ${s}`);
      assert.equal(varsOf(t), varsOf(s), `${c}: other {values}: ${s}`);
      assert.equal(sorted(tagsOf(t)), sorted(tagsOf(s)), `${c}: other elements: ${s}`);
      const open = [];
      for (const [, end, name] of t.matchAll(/<(\/?)([a-z]+\d*)>/g)) if (!end) { if (!name.startsWith("br")) open.push(name); } else assert.equal(open.pop(), name, `${c}: elements crossed: ${s}`);
      assert.deepEqual(open, [], `${c}: an element is not closed: ${s}`);
      assert.ok(!/<(?!\/?(?:a|b|em|code|span|br)\d*>)/.test(t), `${c}: another element: ${s}`);
    }
  }
});

test("the words of the glossary are used", () => {
  const RE = { proof: /\bproofs?\b/i, reduction: /\breductions?\b/i, statement: /\bstatements?\b/i, points: /\bpoints\b/i, credit: /\bcredit(?:s|ed)?\b/i, queue: /\bqueue\b/i };
  for (const c of CODES) {
    const g = JSON.parse(source(`content/i18n/glossary/${c}.json`));
    assert.deepEqual(Object.keys(g.check), Object.keys(RE));
    for (const [term, re] of Object.entries(RE)) {
      assert.ok(g.terms[term], `${c}: no word for ${term}`);
      for (const [s, v] of Object.entries(tables[c])) if (s.split(/<[^>]*>|\{\w+\}/).some((part) => re.test(part))) for (const t of forms(v))
        assert.ok(g.check[term].some((w) => t.toLowerCase().includes(w.toLowerCase())), `${c}: "${term}" is not said as in the glossary: ${s}`);
    }
  }
});

test("no two sentences share a mark", () => {
  assert.equal(new Set(all.map(sentenceId)).size, all.length);
});

test("what a page is given: the English text, marked, escaped", () => {
  assert.deepEqual(tx("{n} results", { n: 1234 }), { "data-t": sentenceId("{n} results"), "data-v": '{"n":1234}', suppressHydrationWarning: true, children: "1,234 results" });
  assert.equal(num(12345).children, "12,345");
  const r = tr("See <a>{who}</a> & more", { a: '/x?"<' }, { who: "<img src=x onerror=1>" });
  assert.equal(r.dangerouslySetInnerHTML.__html, 'See <a href="/x?&quot;&lt;">&lt;img src=x onerror=1&gt;</a> &amp; more');
  for (const bad of ["javascript:alert(1)", "//evil.example", "http://a.example"]) assert.throws(() => tr("<a>x</a>", { a: bad }));
  assert.match(tr("<a>x</a>", { a: "https://example.org" }).dangerouslySetInnerHTML.__html, /target="_blank" rel="noreferrer"/);
  assert.equal(ta("title", "Menu").title, "Menu");
  assert.equal(tas({ title: "Menu", "aria-label": "Search" })["data-ta"], `title:${sentenceId("Menu")};aria-label:${sentenceId("Search")}`);
});

test("a value says how it is read: a day, a duration, another sentence of the file", () => {
  assert.equal(tx("Since {day}", { day: "2026-12-21" }).children, "Since 21 December");
  assert.equal(tx("“{q}”", { q: "2026-12-21" }).children, "“2026-12-21”"); // (what a person typed is never read)
  assert.equal(tx("{dur} old", { dur: "3 h 20 min" }).children, "3 h 20 min old");
  const js = source("lib/i18n-client.js"), text = js.slice(js.indexOf("  function text(k, x)"), js.indexOf("  function put("));
  const say = (tag, k, x) => vm.runInNewContext(`${text}; text(k, x)`, { TAG: tag, k, x, D: { a: "Géométrie" }, id: (s) => (s === "Geometry" ? "a" : "z"), has: Object.hasOwn, Intl }).replace(/[\u00a0\u202f]/g, " ");
  assert.equal(say("fr", "day", "2026-12-21"), "21 décembre");
  assert.equal(say("fr", "dur", "45 minutes"), "45 minutes");
  assert.equal(say("es", "dur", "2 days"), "2 días");
  assert.equal(say("pt-BR", "dur", "1 hour"), "1 hora");
  assert.equal(say("fr", "dur", "3 h 20 min"), "3 h 20 min");
  assert.equal(say("fr", "word", "Geometry"), "Géométrie");
  assert.equal(say("fr", "word", "Knots"), "Knots");
  assert.equal(say("fr", "q", "Geometry"), "Geometry");
});

test("a text put together elsewhere is found again with its values, or stays as it is", () => {
  const list = ["Last merge {time}. {n} files are waiting.", "{q}, by its number"];
  assert.deepEqual(fit("Last merge 12:04 UTC. 1,234 files are waiting.", list), tx(list[0], { time: "12:04 UTC", n: 1234 }));
  assert.equal(fit("Erdős 535 (a.b), by its number", list).children, "Erdős 535 (a.b), by its number");
  assert.deepEqual(fit("Something else <b>", list), { children: "Something else <b>" });
});

test("the header's script asks for a file only with the cookie, signed in or not, and only for a language of the site", () => {
  const files = Object.fromEntries(CODES.map((c) => [c, `/x/${c}.js`]));
  const run = (cookie) => { let out = ""; vm.runInNewContext(langHead(files).dangerouslySetInnerHTML.__html, { document: { cookie, write: (s) => { out += s; } } }); return out; };
  assert.equal(run("lts_in=1; lts_lang=fr"), '<script charset="utf-8" src="/x/fr.js"></script>');
  assert.equal(run("lts_lang=hi"), '<script charset="utf-8" src="/x/hi.js"></script>');
  for (const c of ["", "lts_in=1", "lts_in=1; lts_lang=xx", "lts_in=1; lts_lang=en", 'lts_in=1; lts_lang="><b', "lts_in=1; xlts_lang=fr"]) assert.equal(run(c), "", c);
  assert.doesNotMatch(langHead(files).dangerouslySetInnerHTML.__html, /[<>]/);
  // from 1,024 characters on, React writes a text apart with its length, where worker/entry.ts must not cut
  assert.ok(langHead(Object.fromEntries(CODES.map((c) => [c, `/_next/static/media/${c}.12345678.js`]))).dangerouslySetInnerHTML.__html.length < 900);
});

test("the cookie says the language and nothing else; English removes it", () => {
  assert.match(langCookie("hi"), /^lts_lang=hi; Path=\/; Max-Age=31536000; Secure; SameSite=Lax$/);
  assert.match(langCookie("en"), /^lts_lang=; .*Max-Age=0;/);
  assert.ok(isLang("zh") && !isLang("de") && !isLang(null) && !isLang(["fr"]));
  assert.deepEqual(LANGS.map((l) => l.code), ["en", ...CODES]);
});

test("a language file is one script; a sentence that waits is left out of it", () => {
  const js = langFile("fr", { "Menu": "Menu", "New here": null });
  new vm.Script(js);
  assert.ok(js.includes(sentenceId("Menu")) && !js.includes(sentenceId("New here")));
  for (const c of CODES) new vm.Script(langFile(c, tables[c]));
});

test("off by default, and a page stored with the other setting is not served", () => {
  assert.match(source("lib/flags.ts"), /LANGS_ENABLED = process\.env\.NEXT_PUBLIC_LANGS === "1"/);
  assert.match(source("vite.config.ts"), /"process\.env\.LANGS_BUILD": JSON\.stringify\(LANGS_BUILD\)/);
  assert.match(source("worker/entry.ts"), /NEXT_PUBLIC_LANGS === "1" \? `\|langs=1\$\{process\.env\.LANGS_BUILD\}`/);
});
