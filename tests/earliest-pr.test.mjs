import test from "node:test";
import assert from "node:assert/strict";
import { earliestOpenPrs } from "../lib/earliest-pr.ts";

const P = "proofs/higman-porc-conjecture.lean", S = "statements/higman-porc-conjecture.lean";
const stmt = { pr: 168744, id: "higman-porc-conjecture", by: "Ylemski", since: "2026-12-01T13:11:38Z" };

test("#310271: an open statement pull request no longer holds the proof of the same problem", () => {
  const prs = [{ ...stmt, kind: "statement" }];
  assert.deepEqual(earliestOpenPrs(prs, [P], "alunik"), {});
  // it still holds a later statement of the same problem (the same file)
  assert.deepEqual(earliestOpenPrs(prs, [S], "alunik"), { [S]: { pr: 168744, by: "Ylemski", since: stmt.since } });
});

test("a proof, disproof or step pull request holds the proofs/ file only", () => {
  for (const kind of ["proof", "disproof", "step"]) {
    const r = earliestOpenPrs([{ ...stmt, kind }], [P, S], "alunik");
    assert.deepEqual(Object.keys(r), [P], kind);
  }
  const red = "reductions/foo.R1.lean";
  assert.deepEqual(Object.keys(earliestOpenPrs([{ pr: 5, id: "foo.R1", by: "x", since: "s", kind: "reduction" }], [red, "proofs/foo.R1.lean"], "me")), [red]);
});

test("a row with neither file nor kind (an older merger) matches every folder, as before", () => {
  assert.deepEqual(Object.keys(earliestOpenPrs([stmt], [P, S], "alunik")).sort(), [P, S]);
});

test("the file, when published, decides over the kind and the title", () => {
  const prs = [{ ...stmt, kind: "proof", f: S }];
  assert.deepEqual(Object.keys(earliestOpenPrs(prs, [P, S], "alunik")), [S]);
});

test("rejected rows and the asker's own rows are skipped; the lowest number wins; ids match case-insensitively", () => {
  const prs = [
    { pr: 9, id: "Higman-Porc-Conjecture", by: "b", since: "t9", kind: "proof" },
    { pr: 3, id: "higman-porc-conjecture", by: "c", since: "t3", kind: "proof", st: "rejected" },
    { pr: 2, id: "higman-porc-conjecture", by: "ALUNIK", since: "t2", kind: "proof" },
    { pr: 7, id: "higman-porc-conjecture", by: "d", since: "t7", kind: "proof" },
  ];
  assert.deepEqual(earliestOpenPrs(prs, [P], "alunik"), { [P]: { pr: 7, by: "d", since: "t7" } });
});

test("an unknown kind is read as no kind (every folder)", () => {
  assert.deepEqual(Object.keys(earliestOpenPrs([{ ...stmt, kind: "other" }], [P, S], "x")).sort(), [P, S]);
});
