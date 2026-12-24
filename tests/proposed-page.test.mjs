// The public pages of approved proposals (app/proposed, app/proposed/[ref]), rendered with made-up rows: a row whose note
// links to the catalogue shows that link and the note, never what the sender wrote; the others are shown as sent.
// Run: node --experimental-strip-types --no-warnings --test tests/proposed-page.test.mjs   (Node 22.15+, module.registerHooks)
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";
import ts from "typescript";
import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";

const ROOT = new URL("../", import.meta.url);
const stub = (code) => ({ url: "data:text/javascript," + encodeURIComponent(code), shortCircuit: true });
registerHooks({
  resolve(s, ctx, next) {
    if (s === "next/navigation") return stub("export const notFound = () => { throw new Error('NOT_FOUND'); };");
    if (s === "@/lib/flags") return stub("export const SUBMIT_ENABLED = true;");
    if (s === "@/lib/seocore") return stub("export const shortTitle = (t) => t;");
    if (s === "@/lib/proposals")
      return stub("export const proposalsDb = () => ({}); export const approvedProposals = async () => globalThis.ROWS; export const approvedProposal = async (_db, ref) => globalThis.ROWS.find((r) => r.ref === ref) ?? null;");
    if (s.startsWith("@/")) {
      const u = new URL(s.slice(2) + ".ts", ROOT);
      assert.ok(existsSync(u), s);
      return { url: u.href, shortCircuit: true };
    }
    return next(s, ctx);
  },
  load(url, ctx, next) {
    if (!url.endsWith(".tsx")) return next(url, ctx);
    const source = ts.transpile(readFileSync(new URL(url), "utf8"), { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022, jsx: ts.JsxEmit.ReactJSX });
    return { format: "module", source, shortCircuit: true };
  },
});
const list = await import(new URL("app/proposed/page.tsx", ROOT).href);
const page = await import(new URL("app/proposed/%5Bref%5D/page.tsx", ROOT).href);

const row = (ref, more) => ({
  n: 1, ref, domain: "math", title: `Title of ${ref}`, statement: "SENT-STATEMENT", why_open: "SENT-WHY", references: ["https://example.org/sent-link"],
  area: "SENT-AREA", posed_by: "SENT-POSER", proposer: null, status: "approved", note: null, created_at: "2026-12-20T00:00:00Z", decided_at: "2026-12-23T00:00:00Z", ...more,
});
const LINK = "https://lefttosolve.com/p/some-id-p-0001";
const NOTE = `Thank you. Your problem is in the catalogue: ${LINK} (edited: one link removed)`;
const SENT = /SENT-|sent-link/;
const showPage = async (ref) => renderToStaticMarkup(await page.default({ params: Promise.resolve({ ref }) }));
const showList = async () => renderToStaticMarkup(createElement("div", null, await list.default({ searchParams: Promise.resolve({}) })));

test("in the catalogue: the link and the note, nothing the sender wrote, the name only if given", async () => {
  globalThis.ROWS = [row("P-0001", { note: NOTE, proposer: "A. Sender" }), row("P-0002", { note: NOTE.replace("/p/", "/physics/p/") })];
  for (const html of [await showPage("P-0001"), await showPage("P-0002"), await showList()]) {
    assert.match(html, /This problem is in the catalogue/);
    assert.match(html, /edited: one link removed/);
    assert.doesNotMatch(html, SENT);
    assert.doesNotMatch(html, /Not in the main catalogue yet|anonymous visitor/);
  }
  assert.ok((await showPage("P-0001")).includes(`href="${LINK}"`));
  assert.match(await showPage("P-0001"), /Proposed by A\. Sender · accepted 2026-12-23/);
  assert.doesNotMatch(await showPage("P-0002"), /Proposed by/);
  assert.equal((await showList()).match(/proposed by/g).length, 1);
  const meta = await page.generateMetadata({ params: Promise.resolve({ ref: "P-0001" }) });
  assert.doesNotMatch(JSON.stringify(meta), SENT);
});

test("not in the catalogue: shown as sent, with or without a note", async () => {
  globalThis.ROWS = [row("P-0003"), row("P-0004", { note: "Thank you. See https://example.org/p/x", proposer: "B. Sender" })];
  for (const [ref, who] of [["P-0003", "an anonymous visitor"], ["P-0004", "B. Sender"]]) {
    const html = await showPage(ref);
    for (const s of ["SENT-STATEMENT", "SENT-WHY", "https://example.org/sent-link", "SENT-AREA", "posed by SENT-POSER", `Proposed by ${who}`, "Not in the main catalogue yet"]) assert.ok(html.includes(s), `${ref}: ${s}`);
    assert.doesNotMatch(html, /This problem is in the catalogue|Thank you/);
  }
  const html = await showList();
  assert.equal(html.match(/Read the problem/g).length, 2);
  assert.doesNotMatch(html, /This problem is in the catalogue|Thank you/);
  assert.equal((await page.generateMetadata({ params: Promise.resolve({ ref: "P-0003" }) })).description, "SENT-STATEMENT");
});
