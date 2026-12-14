// Run offline with node --test tests/evidence.test.mjs.
import test from "node:test";
import assert from "node:assert/strict";
import { checkIdentity, checkMerge, checkedPaths, mismatches } from "../scripts/export-evidence.mjs";

const verdict = {
  ok: true, verdict: "accepted", problem: "demo-1", file: "proofs/demo-1.lean",
  imports: "OMAStatements.S_demo_1", polarity: "proof", theorem: "OMA.solution",
};

test("offline comparison rejects swapped fields from a different result", () => {
  const expected = { pr: "pull/12", author: "alice", head: "head", merge: "merge", job: "job/34", checked: "checkout" };
  checkIdentity({ ...expected }, expected);
  for (const field of Object.keys(expected)) {
    assert.throws(() => checkIdentity({ ...expected, [field]: "other" }, expected), /identity mismatch/);
  }
});

test("a shared head alone cannot establish PR ownership", () => {
  const merge = message => ({ commit: { message }, parents: [{}, { sha: "head" }], files: [{}] });
  checkMerge(merge("demo (#12)"), "head", "12");
  checkMerge(merge("Merge pull request #12 from owner/branch"), "head", "12");
  assert.throws(() => checkMerge(merge("demo (#123)\nbody (#12)"), "head", "12"), /identify this PR/);
  assert.throws(() => checkMerge(merge("demo (#12)"), "other", "12"));
});

test("only infer the local target for a matching historical import", () => {
  const paths = changes => checkedPaths({ ...verdict, ...changes }, "demo-1");
  assert.equal(paths({})[1], "statements/demo-1.lean");
  assert.throws(() => paths({ imports: "FormalConjectures.Example" }), /Unsupported target/);
  assert.throws(() => paths({ prerequisite: "statements/other.lean" }));
  assert.throws(() => paths({ verdict: "rejected" }), /accepted verdict/);
  const step = { ...verdict, problem: "demo.R1.H2", file: "proofs/demo.R1.H2.lean",
    imports: "OMAReductions.R_demo_R1", prerequisite: "reductions/demo.R1.lean" };
  assert.equal(checkedPaths(step, step.problem)[1], step.prerequisite);
});

test("compare only complete Git blob IDs on both sides", () => {
  const file = { path: "data/catalog.json", checked: "a".repeat(40), merged: "b".repeat(40) };
  assert.deepEqual(mismatches([file]), [file.path]);
  for (const id of [undefined, null, "a".repeat(8), "g".repeat(40), ["a".repeat(40)]]) {
    for (const change of [{ checked: id }, { merged: id }, { checked: id, merged: id }]) {
      assert.throws(() => mismatches([{ ...file, ...change }]), /invalid Git blob ID/);
    }
  }
});
