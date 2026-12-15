// Run offline with node --test tests/evidence.test.mjs.
import test from "node:test";
import assert from "node:assert/strict";
import { checkout, checkMerge, checkedPaths, mismatches } from "../tools/export-evidence.mjs";

const verdict = {
  type: "proof", ok: true, verdict: "accepted", problem: "demo-1", file: "proofs/demo-1.lean",
  decl: "OMA.S_demo_1.main", target: "type_of% @OMA.S_demo_1.main",
  imports: "OMAStatements.S_demo_1", polarity: "proof", theorem: "OMA.solution",
};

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
  assert.throws(() => paths({ type: "statement" }));
  assert.throws(() => paths({ polarity: "disproof" }));
  assert.throws(() => paths({ target: "type_of% @OMA.S_other.main" }));
  assert.equal(paths({ polarity: "disproof", theorem: "OMA.disproof" })[1], "statements/demo-1.lean");
});

test("bind a step to its reduction and exact hypothesis", () => {
  const step = { ...verdict, type: "step", needsReduction: "demo.R1", target: "OMA.R_demo_R1.H2", problem: "demo.R1.H2", file: "proofs/demo.R1.H2.lean",
    imports: "OMAReductions.R_demo_R1", prerequisite: "reductions/demo.R1.lean" };
  assert.equal(checkedPaths(step, step.problem)[1], step.prerequisite);
  for (const change of [{ type: "proof" }, { target: "OMA.R_demo_R1.H1" }, { needsReduction: "demo.R2" }]) {
    assert.throws(() => checkedPaths({ ...step, ...change }, step.problem));
  }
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

test("bind checkout and upload to the ordered steps of one job", () => {
  const sha = "a".repeat(40);
  const start = "t ##[group]Run actions/checkout@v4\nt [command]/usr/bin/git log -1 --format=%H\nt " + sha + "\n";
  const end = "t ##[group]Run actions/upload-artifact@v4\nt Artifact verdict.zip successfully finalized. Artifact ID 123\n";
  assert.equal(checkout(start + end, 123), sha);
  for (const log of [start, end, end + start, start + start + end, start + end + end,
    "t ##[group]Run actions/checkout@v5\n" + start + end, start.replace("checkout", "other") + end]) assert.throws(() => checkout(log, 123));
  assert.throws(() => checkout(start + end, 124));
});
