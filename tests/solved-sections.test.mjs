// Run: node --test tests/solved-sections.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { registerHooks } from "node:module";

const page = readFileSync(new URL("../app/solved/page.tsx", import.meta.url), "utf8");

test("the proofs page never turns pending PRs into accepted proofs", () => {
  // Even a proof-labelled PR can contain rejected files. The snapshot has no file verdicts.
  assert.doesNotMatch(page, /proof accepted by Lean|These proofs passed|awaiting merge review|Every proof below/i);
  assert.match(page, /Open problems with related pull requests/);
  assert.match(page, /href="#awaiting-review"/);
  assert.match(page, /id="awaiting-review"/);
  assert.match(page, /related\.byId\.get\(id\)/);
  assert.match(page, /!solvedIds\.has\(id\)/);
  assert.ok(page.includes('href={`${REPO_URL}/pull/${x.pr}`}'));
  assert.match(page, /List as of/);
  const related = page.slice(page.indexOf('<section id="awaiting-review">'));
  assert.doesNotMatch(related, /api\/solved/);
  assert.match(related, /Showing 30 of/);
});

test("full lists still share the page, including real results pending statement review", () => {
  const full = readFileSync(new URL("../app/solved/[kind]/page.tsx", import.meta.url), "utf8");
  assert.match(full, /export \{ default \} from "\.\.\/page"/);
  assert.match(page, /pending: "Results under review"/);
  assert.match(full, /pending: \["Lean results under review"/);
  assert.match(page, /getSolvedForPage\(\)/);
  assert.match(page, /s\.pr_url/);
});

test("an empty section reports only the displayed results", () => {
  assert.doesNotMatch(page, /No open problem has been solved|The first one will appear|None yet|No step proved yet/);
  assert.match(page, /No confirmed open-problem solves are shown in this view/);
});

test("the problem page defers to recorded solutions and makes no verdict from a listing", () => {
  const problem = readFileSync(new URL("../app/p/[id]/page.tsx", import.meta.url), "utf8");
  assert.doesNotMatch(problem, /Proof accepted by the Lean checker · awaiting review|A formalization of this statement in Lean was submitted and compiles|Nobody yet\. Be first/);
  assert.match(problem, /solution \? null : await soft\(getRelatedPrs\(\), null\)/);
  assert.match(problem, /related && pending\.length > 0/);
  assert.ok(problem.includes('href={`/track?q=${x.pr}`}'));
});

// Substitute only the merger feed. Exercise the same age, grouping and label logic as both pages.
registerHooks({
  resolve(name, context, next) {
    if (name === "@/lib/submissions") return next("data:text/javascript,export let list;export function set(x){list=x}export async function getPrList(){return list}", context);
    if (name.startsWith("@/")) return next(new URL(`../${name.slice(2)}.ts`, import.meta.url).href, context);
    return next(name, context);
  },
});
const { set } = await import("@/lib/submissions");
const { getRelatedPrs, submissionLabel } = await import("../lib/pending.ts");

test("one index per snapshot, exact IDs, latest PR state and no inference of acceptance", async () => {
  const at = new Date().toISOString();
  const row = { pr: 10, by: "Demo", id: "P", since: at };
  set({ at, prs: [
    row, { ...row, st: "rejected" },
    { ...row, pr: 11, f: "statements/P.lean", st: "checking" },
    { ...row, pr: 12, kind: "proof", st: "verdict" },
    { ...row, pr: 13, f: "proofs/Q.lean" },
    { ...row, pr: 14, id: "p" },
    { ...row, pr: 15, id: "P.R1.H1" },
  ] });
  const { byId, asOf } = await getRelatedPrs();
  assert.equal(asOf, at.slice(0, 19).replace("T", " ") + " UTC");
  assert.equal((await getRelatedPrs()).byId, byId);
  assert.deepEqual(byId.get("P").map(x => x.pr), [11, 12]);
  assert.deepEqual(byId.get("P").map(submissionLabel), ["Statement · Checking", "Proof · Awaiting verdict"]);
  assert.equal(submissionLabel(byId.get("p")[0]), "Submission");
  assert.equal(submissionLabel({ ...row, kind: "reduction", st: "review" }), "Reduction · Manual review");
  set({ at, prs: [] });
  assert.equal((await getRelatedPrs()).byId.size, 0, "a fresh empty list replaces earlier links");
});

test("missing and expired snapshots are unavailable even after a successful read", async () => {
  const list = { at: new Date().toISOString(), prs: [] };
  set(list);
  assert.ok(await getRelatedPrs());
  list.at = new Date(Date.now() - 30 * 60_000).toISOString();
  assert.equal(await getRelatedPrs(), null);
  set(null);
  assert.equal(await getRelatedPrs(), null);
});
