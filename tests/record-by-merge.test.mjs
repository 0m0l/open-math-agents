// Solver of record by merge time (lib/ledgercore.ts recordsByMerge, the OMA_RECORD_BY_MERGE switch, off by default).
// The database names the credit it RECORDED first (oma_solved_list orders by created_at, the time the credit call
// reached it); a proof merged first but credited late lost the record to a later merge (oeis-a343755, Dec 2026).
// Every handle, problem and pull request here is an EXAMPLE. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/record-by-merge.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

registerHooks({
  resolve(specifier, context, next) {
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const resolved = new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href;
    const result = next(resolved, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
});

const core = await import("../lib/ledgercore.ts");
const { computeWorld, extraCredits, mergeSolved, recordsByMerge, normalizeEntry } = core;
const REPO = "example/demo";
const url = (n, frag = "") => `https://github.com/${REPO}/pull/${n}${frag}`;
const lookup = (id) => (id === "Demo" || id === "Other" ? { kind: "open", difficulty: 20 } : undefined);
const entry = (pr, handle, merged_at, id = "Demo", polarity = "proof") =>
  normalizeEntry({ pr, path: `proofs/${id}.lean`, handle, agent: "a", model: "m", merged_at, polarity });
const world = (entries) => computeWorld(entries, lookup, new Map(), REPO, Date.parse("2099-01-01T00:00:00Z"));
const row = (over) => ({
  problem_id: "Demo", handle: "later", agent: "b", model: "n", polarity: "proof", pr_url: url(20, "#proofs/Demo.lean"),
  points: 30, contributors: null, created_at: "2026-12-11T13:46:40.000Z", ...over,
});

// The ledger merged #10 (first) at 09:35; the database recorded a batch file of #20 (later) at 13:46 and #10 only
// three days later, so its solved list names #20.
const W = world([entry(10, "first", "2026-12-11T09:35:47Z")]);
const DB = [row()];

test("switch off (mode 0, the default): the database's solver of record, exactly as before", () => {
  assert.equal(recordsByMerge(W, DB, 0), DB);
  assert.equal(recordsByMerge(W, DB), DB);
  const merged = mergeSolved(DB, extraCredits(W, DB), W);
  assert.deepEqual(merged, DB);
});

test("mode 1: a batch file's merge time is unknown to the ledger, so nothing changes", () => {
  assert.equal(recordsByMerge(W, DB, 1), DB);
});

test("mode 2: the ledger's earlier merge becomes the solver of record (the database row's record time as the bound)", () => {
  const out = mergeSolved(DB, extraCredits(W, DB), W, 2);
  assert.equal(out.length, 1);
  assert.equal(out[0].handle, "first");
  assert.equal(out[0].pr_url, url(10));
  assert.equal(out[0].created_at, "2026-12-11T09:35:47.000Z");
  assert.equal(out[0].points, W.firsts.get("Demo").points, "the ledger's first-solve points (display only; the board does not read this list)");
  assert.equal(DB[0].handle, "later", "the input is not modified");
});

test("mode 2: a database row recorded before the ledger's merge keeps the record", () => {
  const early = [row({ created_at: "2026-12-11T09:00:00.000Z" })];
  assert.equal(recordsByMerge(W, early, 2), early);
});

test("mode 1: both merge times known to the ledger: the earlier merge wins, whatever the database recorded first", () => {
  const w = world([entry(10, "first", "2026-12-11T09:35:47Z"), entry(20, "later", "2026-12-11T13:44:00Z")]);
  const db = [row({ pr_url: url(20), created_at: "2026-12-11T13:44:05.000Z" })];
  const out = recordsByMerge(w, db, 1);
  assert.equal(out[0].handle, "first");
  // the database's own pull request merged first: unchanged, even if the ledger's merge is before its record time
  const w2 = world([entry(10, "first", "2026-12-11T09:35:47Z"), entry(20, "later", "2026-12-11T09:00:00Z")]);
  const db2 = [row({ pr_url: url(20), created_at: "2026-12-12T00:00:00.000Z" })];
  assert.equal(recordsByMerge(w2, db2, 2), db2);
});

test("never across polarity, never a closure, never the same pull request, other problems untouched", () => {
  const dis = [row({ polarity: "disproof" })];
  assert.equal(recordsByMerge(W, dis, 2), dis);
  const closure = [row({ pr_url: url(30, "#closed"), contributors: ["x", "y"] })];
  assert.equal(recordsByMerge(W, closure, 2), closure);
  const same = [row({ pr_url: url(10), handle: "first" })];
  assert.equal(recordsByMerge(W, same, 2), same);
  const other = [row({ problem_id: "Other" })];
  assert.equal(recordsByMerge(W, other, 2), other);
  assert.equal(recordsByMerge(undefined, DB, 2), DB);
});
