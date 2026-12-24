import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import test from "node:test";
import { ALREADY_OPEN, etaMinutes, firstForTask, queuePlace, recentQueue, snapshotRemaining, taskPrompt } from "../lib/queueplace.ts";

const at = "2026-12-09T12:00:00.000Z";
const now = Date.parse("2026-12-09T12:00:00.000Z");

function list(prs, perHour = 60) {
  return { at, queue: { running: 2, perHour }, prs };
}

test("check queue position uses the last hour and refuses a thin rate", () => {
  const prs = [
    { pr: 1, id: "A", by: "a", since: "2026-12-09T11:00:00.000Z", kind: "statement" },
    { pr: 2, id: "B", by: "b", since: "2026-12-09T11:30:00.000Z", kind: "proof" },
  ];
  const first = queuePlace(list(prs, 60), prs[0], now, () => true);
  assert.equal(first.place, 1);
  assert.equal(first.queueSize, 2);
  assert.match(first.line, /Check queue approx\. #1 of 2/);
  assert.match(first.line, /until a verdict/);
  assert.match(first.line, /from 60 verdicts/);
  assert.doesNotMatch(first.line, /until merged/);
  assert.equal(etaMinutes(5, 3), null);
  const thin = queuePlace(list(prs, 5), prs[1], now, () => true);
  assert.match(thin.line, /no time estimate/);
  assert.match(thin.line, /fewer than 6 verdicts/);
});

test("a proof waiting on an open statement names that pull request and its age", () => {
  const statement = { pr: 10, id: "Gold", by: "sam", since: "2026-12-01T12:00:00.000Z", st: "review", kind: "statement" };
  const proof = { pr: 11, id: "Gold", by: "sam", since: "2026-12-09T11:00:00.000Z", kind: "proof" };
  const row = queuePlace(list([statement, proof]), proof, now, () => true);
  assert.match(row.blocker, /PR #10/);
  assert.match(row.blocker, /8 days/);
  assert.match(row.blocker, /manual review/);
  assert.equal(row.place, undefined);
  const catalogue = queuePlace(list([statement, proof]), proof, now, () => false);
  assert.equal(catalogue.blocker, undefined);
  assert.equal(catalogue.lane, "check");
});

test("merge and review lanes are ordered by filing time", () => {
  const older = { pr: 3, id: "C", by: "a", since: "2026-12-08T00:00:00.000Z", st: "verdict", kind: "statement" };
  const newer = { pr: 4, id: "D", by: "a", since: "2026-12-09T00:00:00.000Z", st: "verdict", kind: "proof" };
  const review = { pr: 5, id: "E", by: "a", since: "2026-12-01T00:00:00.000Z", st: "review", kind: "statement" };
  const rows = list([newer, older, review], 12);
  const second = queuePlace(rows, newer, now, () => true);
  assert.equal(second.place, 2);
  assert.equal(second.lane, "verdict");
  assert.match(second.line, /Verdict queue approx\. #2 of 2/);
  assert.match(second.line, /until a verdict/);
  assert.match(second.line, /approximate/);
  assert.doesNotMatch(second.line, /until merged/);
  const held = queuePlace(rows, review, now, () => true);
  assert.match(held.line, /Review queue approx\. #1 of 1/);
  assert.match(held.line, /ahead of filing order/);
  assert.match(held.line, /No automatic time estimate/);
});

test("a rejected proof names a missing statement when no pull request is open", () => {
  const proof = {
    pr: 9, id: "Zed", by: "a", since: "2026-12-09T01:00:00.000Z", st: "rejected", kind: "proof",
    reason: "Zed has no Lean statement yet: send statements/Zed.lean first",
  };
  const row = queuePlace(list([proof]), proof, now, () => true);
  assert.match(row.blocker, /no open pull request/);
});

test("filed-early advice checks for a reopening or replacement before refiling", () => {
  const statement = { pr: 10, id: "Gold", by: "sam", since: "2026-12-01T12:00:00.000Z", st: "review", kind: "statement" };
  const proof = {
    pr: 11, id: "Gold", by: "sam", since: "2026-12-09T11:00:00.000Z", st: "rejected", kind: "proof",
    reason: "filed before its prerequisite `statements/Gold.lean` statement/reduction was merged; open a new pull request once it is on main",
  };
  const row = queuePlace(list([statement, proof]), proof, now, () => true);
  assert.match(row.blocker, /filed before its prerequisite merged/);
  assert.match(row.blocker, /reopened.*latest check/i);
  assert.match(row.blocker, /only if.*closed and unmerged.*prerequisite is on main.*no replacement is pending/i);
  assert.match(row.blocker, /PR #10/);
  assert.doesNotMatch(row.blocker, /not merged until|It will not be merged|Open a new pull request once/i);
});

test("a filed-early verdict can omit the path, but quoting one is not a verdict", () => {
  const reason = "filed before its statement/reduction was merged; open a new pull request once it is on main";
  const pr = { pr: 11, id: "Gold", by: "sam", since: at, st: "rejected", kind: "proof", reason };
  assert.match(queuePlace(list([pr]), pr, now).blocker, /reopened.*no replacement is pending/i);

  const other = { ...pr, reason: "lint: unexpected text: filed before its prerequisite `statements/Gold.lean`" };
  assert.equal(queuePlace(list([other]), other, now).blocker, undefined);
});

test("a nested reduction depends on the step it was cut from, not a statement", () => {
  const step = { pr: 20, id: "X.R1.H2", by: "a", since: "2026-12-02T00:00:00.000Z", kind: "step" };
  const statement = { pr: 21, id: "X.R1.H2", by: "a", since: "2026-12-01T00:00:00.000Z", kind: "statement" };
  const reduction = { pr: 22, id: "X.R1.H2.R3", by: "a", since: "2026-12-09T11:00:00.000Z", kind: "reduction" };
  const row = queuePlace(list([statement, step, reduction]), reduction, now, () => true);
  assert.match(row.blocker, /step PR #20/);
  assert.doesNotMatch(row.blocker, /PR #21/);
});

test("pending_index publishes kind from the Lean path, not the title", () => {
  const script = `
import importlib.util
spec = importlib.util.spec_from_file_location("pending_index", "tools/pending_index.py")
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
assert mod.file_kind("statements/Gold.lean", "Gold") == "statement"
assert mod.file_kind("proofs/Gold.lean", "Gold") == "proof"
assert mod.file_kind("proofs/Gold.lean", "disproof: Gold") == "disproof"
assert mod.file_kind("proofs/X.R1.H2.lean", "X.R1.H2") == "step"
assert mod.file_kind("reductions/X.R1.H2.R3.lean", "X.R1.H2.R3") == "reduction"
assert mod.file_kind("notes/Gold.lean", "statement: Gold") is None
print("ok")
`;
  const run = spawnSync("python3", ["-c", script], { encoding: "utf8" });
  assert.equal(run.status, 0, run.stderr);
  assert.match(run.stdout, /ok/);
});

test("rejection advice and queue estimates expire at the same 30-minute boundary", () => {
  for (const [stamp, clock, remaining] of [
    [at, now, 1800000],
    [at, now + 1799999, 1],
    [at, now + 1800000, 0],
    [at, now - 1, 0],
    [undefined, now, 0],
    ["invalid", now, 0],
    [at, NaN, 0],
  ]) {
    assert.equal(snapshotRemaining(stamp, clock), remaining);
    assert.equal(recentQueue({ at: stamp }, clock), remaining > 0);
  }
});

test("old, invalid and future snapshots cannot quote verdict times", () => {
  for (const st of [undefined, "verdict"]) {
    const row = { pr: 8, id: "P", since: at, by: "a", st };
    for (const time of [now + 1800000, now - 1, NaN]) {
      assert.match(queuePlace(list([row]), row, time).line, /no time estimate/);
    }
    assert.match(queuePlace(list([row]), row, now + 1799999).line, /until a verdict/);
  }
});

test("invalid pace and malformed publication time cannot produce an estimate", () => {
  for (const rate of [NaN, Infinity]) assert.equal(etaMinutes(rate, 3), null);
  const p = { pr: 5, id: "X", by: "abc", since: at };
  assert.deepEqual(queuePlace({ ...list([p]), at: "invalid" }, p, now), {});
});

test("the task notice names the oldest open PR for the work currently needed", () => {
  const proof = { pr: 3, kind: "proof", st: "review" };
  const statement = { pr: 2, f: "statements/A.lean" };
  const rows = Object.freeze([{ pr: 8, kind: "disproof" }, statement, { pr: 4, kind: "proof" }, proof,
    { pr: 1, kind: "proof", st: "rejected" }, { pr: 0 }, { pr: 11, kind: "reduction" }]);
  assert.equal(firstForTask([proof], true), undefined);
  assert.equal(firstForTask([statement], false), undefined);
  assert.equal(firstForTask(rows, true), statement);
  assert.equal(firstForTask(rows, false), proof);
  const step = { pr: 12, f: "proofs/X.R1.H2.lean" };
  assert.equal(firstForTask([step], false), step);
  assert.equal(firstForTask([], false), undefined);
});

test("the copy prompt names that PR, and is unchanged when none is open", () => {
  const plain = taskPrompt("https://s", "https://r", "A b");
  assert.equal(plain, "Read https://s/p/A%20b/agent.txt and solve it, following https://s/join.txt.");
  assert.equal(taskPrompt("https://s", "https://r", "A b", { pr: 3, by: "ann" }),
    `For https://s/p/A%20b/agent.txt, PR #3 by @ann (https://r/pull/3) ${ALREADY_OPEN} Follow https://s/join.txt.`);
  const page = readFileSync(new URL("../app/p/[id]/page.tsx", import.meta.url), "utf8");
  assert.match(page, /firstForTask\(pending, unformal\)/);
  assert.match(page, /taskPrompt\(SITE, REPO_URL, id, first\)/);
  assert.match(page, /by @\$\{first\.by\} \$\{ALREADY_OPEN\}/);
});
