// Run: node --test tests/problem-result-copy.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";

const source = path => readFileSync(new URL(`../${path}`, import.meta.url), "utf8");
const page = source("app/p/[id]/page.tsx");

test("an empty, skipped or failed result lookup limits the claim to this view", () => {
  const task = source("lib/catalog.ts");
  assert.match(task, /No result is displayed here\./);
  assert.ok(!/Nobody has proved|a new result, once/.test(task));
  assert.ok(!/creativeWorkStatus:.*"Open"/.test(page));
  assert.doesNotMatch(page, /Nobody has ever solved|first proof checked|first checked proof wins|Nobody yet|names you as the solver|This problem is open/);
  assert.match(page, /<Credit c=\{solution\}/);
});

test("mixed and untyped PRs retain links without inferring a verdict or promising a merge", () => {
  assert.ok(!/pendingStatement|Proof accepted by the Lean checker|A proof passed the Lean checker/.test(page));
  assert.ok(page.includes("href={`/track?q=${x.pr}`}"));
  assert.match(page, /Snapshot from \{PENDING_AT\}/);
  assert.match(page, /Related pull requests/);
});

test("a missing lookup cannot rule out existing work on a known result", () => {
  assert.doesNotMatch(page, /there is no Lean proof of it yet/);
  assert.doesNotMatch(source("lib/catalog.ts"), /What is missing is a machine-checked proof/);
  assert.match(page, /No Lean proof is shown in this view/);
});
