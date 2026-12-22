// lib/settled.ts + lib/ledgercore.ts: work on an already solved problem earns 0, forward only (owner, 21 Dec 2026).
// node --experimental-strip-types --no-warnings --test tests/settled-zero.test.mjs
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

const { computeWorld, normalizeEntry, ESCROW_FROM } = await import("../lib/ledgercore.ts");
const { SETTLED_ZERO_FROM, lineage } = await import("../lib/settled.ts");

// The ledger takes no merge time in the future, so the cutoff is moved back for the test (FROM); the real one is checked below.
const FROM = Date.parse("2026-12-10T00:00:00Z");
const T0 = Date.parse("2026-12-01T00:00:00Z");            // existing-style rows: merged before the rule
const T1 = Date.parse("2026-12-15T00:00:00Z");            // rows merged after it
const at = (base, n) => new Date(base + n * 1000).toISOString();
const entry = (pr, path, handle, when, hyps = null) => normalizeEntry({ pr, path, polarity: "proof", hyps, handle, merged_at: when });
const red = (pr, id, handle, when) => entry(pr, `reductions/${id}.lean`, handle, when, 2);
const proof = (pr, id, handle, when) => entry(pr, `proofs/${id}.lean`, handle, when);
// Demo: open, difficulty 40 (38 points before scoring v2: steps of 19). Twins: Green59.green_59 / erdos-334.
const lookup = (id) => (["Demo", "Green59.green_59", "erdos-334"].includes(id) ? { kind: "open", difficulty: 40 } : undefined);
const world = (entries, from) => computeWorld(entries, lookup, new Map(), "example/demo", ESCROW_FROM, [], [], from);
const paid = (w) => w.credits.map((c) => [c.problem_id, c.handle, c.points, c.held ?? 0]);
const total = (w, h) => (w.byHandle.get(h) ?? []).reduce((a, c) => a + c.points, 0);

test("the real cutoff is after every row merged when the rule was written (21 Dec 2026)", () => {
  assert.equal(SETTLED_ZERO_FROM, Date.parse("2026-12-22T00:00:00Z"));
});

test("lineage: the target, its ancestors, then their twins", () => {
  assert.deepEqual(lineage("Demo.R1.H2.R1.H1"), ["Demo.R1.H2.R1.H1", "Demo.R1.H2", "Demo"]);
  assert.deepEqual(lineage("erdos-334"), ["erdos-334", "Green59.green_59"]);
});

// Every pattern the rule targets, merged BEFORE the cutoff (existing rows): identical to a ledger without the rule.
const OLD = [
  proof(1, "Demo", "alice", at(T0, 1)),
  red(2, "Demo.R1", "bob", at(T0, 2)), proof(3, "Demo.R1.H1", "carol", at(T0, 3)), proof(4, "Demo.R1.H2", "carol", at(T0, 4)),
  red(5, "Demo.R1.H1.R1", "dave", at(T0, 5)), proof(6, "Demo.R1.H1.R1.H1", "dave", at(T0, 6)),
  proof(7, "erdos-334", "erin", at(T0, 7)), proof(8, "Green59.green_59", "frank", at(T0, 8)),
  red(9, "Green59.green_59.R1", "gina", at(T0, 9)), proof(10, "Green59.green_59.R1.H1", "gina", at(T0, 10)),
];

test("old rows keep exactly their points (merged before SETTLED_ZERO_FROM)", () => {
  const withRule = world(OLD, FROM), without = world(OLD, Infinity);
  assert.deepEqual(paid(withRule), paid(without));
  assert.deepEqual(withRule.escrowTable(), without.escrowTable());
  // and they are real points: the twin and the steps are paid as today
  const full = withRule.firsts.get("erdos-334").points;
  assert.ok(full > 0);
  assert.ok(withRule.firsts.get("Green59.green_59").points > 0);            // the twin pays its points, as today
  const h1 = withRule.firsts.get("Demo.R1.H1");
  assert.ok((h1.held ?? 0) + h1.points > 0);                                // the step keeps its usual worth
});

test("old rows stay as they are when new rows land after them", () => {
  const before = paid(world(OLD, FROM));
  const later = world([...OLD, red(20, "Demo.R2", "hank", at(T1, 1)), proof(21, "Demo.R2.H1", "hank", at(T1, 2))], FROM);
  assert.deepEqual(paid(later).slice(0, before.length), before);
});

test("after the cutoff: steps of a solved target are worth 0 and never released", () => {
  const w = world([
    proof(1, "Demo", "alice", at(T1, 1)),
    red(2, "Demo.R1", "bob", at(T1, 2)), proof(3, "Demo.R1.H1", "carol", at(T1, 3)), proof(4, "Demo.R1.H2", "carol", at(T1, 4)),
  ], FROM);
  assert.equal(total(w, "carol"), 0);
  assert.equal(total(w, "bob"), 0);
  assert.ok(total(w, "alice") > 0);
  assert.deepEqual(w.escrowTable(), [["Demo.R1", 2, 0, "bob"]]);
});

test("after the cutoff: an ancestor solved counts, a sibling does not", () => {
  const base = [red(1, "Demo.R1", "bob", at(T1, 1)), proof(2, "Demo.R1.H1", "carol", at(T1, 2))];
  const w = world([...base, red(3, "Demo.R1.H1.R1", "dave", at(T1, 3)), proof(4, "Demo.R1.H1.R1.H1", "dave", at(T1, 4))], FROM);
  assert.equal(total(w, "dave"), 0);
  assert.equal(w.escrowTable().find((r) => r[0] === "Demo.R1.H1.R1")[2], 0);
  const v = world([...base, red(3, "Demo.R1.H2.R1", "dave", at(T1, 3))], FROM);   // H2 not solved
  assert.ok(v.escrowTable().length === 2);
  const v2 = world([...base, red(3, "Demo.R1.H2.R1", "dave", at(T1, 3)), proof(4, "Demo.R1.H2.R1.H1", "dave", at(T1, 4)),
    proof(5, "Demo.R1.H2.R1.H2", "dave", at(T1, 5))], FROM);
  assert.ok(total(v2, "dave") > 0);      // closes H2, then Demo: released and paid as before
});

test("after the cutoff: an unsolved target is unchanged", () => {
  const e = [red(1, "Demo.R1", "bob", at(T1, 1)), proof(2, "Demo.R1.H1", "carol", at(T1, 2)), proof(3, "Demo.R1.H2", "carol", at(T1, 3))];
  assert.deepEqual(paid(world(e, FROM)), paid(world(e, Infinity)));
  assert.ok(total(world(e, FROM), "carol") > 0);
});

test("after the cutoff: a twin whose twin was solved first is worth 0, its reductions too", () => {
  const w = world([
    proof(1, "erdos-334", "erin", at(T1, 1)), proof(2, "Green59.green_59", "frank", at(T1, 2)),
    red(3, "Green59.green_59.R1", "gina", at(T1, 3)), proof(4, "Green59.green_59.R1.H1", "gina", at(T1, 4)),
  ], FROM);
  assert.equal(w.firsts.get("Green59.green_59").points, 0);
  assert.equal(total(w, "frank"), 0);
  assert.equal(total(w, "gina"), 0);
  assert.ok(w.firsts.get("erdos-334").points > 0);
});
