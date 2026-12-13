// The compact list of every step (lib/steps.ts expandStepRow; supabase oma_steps_compact_raw), read since 11 Dec 2026
// instead of the 28 MB list of objects that made pages exceed the Worker's memory. Checked against 400 real rows of the
// old format on 11 Dec (no difference). Run: node --experimental-strip-types --no-warnings --test tests/steps-compact.test.mjs
import assert from "node:assert/strict";
import test from "node:test";
import { expandStepRow, parseStep, reductionModule } from "../lib/steps.ts";

const id = "Erdos470.erdos_470.parts.ii.R3.H2.R1.H2";
const red = "Erdos470.erdos_470.parts.ii.R3.H2.R1";

test("parent, reduction, k and module come from the id", () => {
  const s = expandStepRow([id, 9, 0, "someone", "2026-12-11T11:56:11.595739+00:00", "g:182318"]);
  assert.equal(s.parent, "Erdos470.erdos_470.parts.ii.R3.H2");
  assert.equal(s.parent, parseStep(id).parent);
  assert.equal(s.reduction, red);
  assert.equal(s.k, 2);
  assert.equal(s.module, reductionModule(red));
  assert.equal(s.statement, "");
  assert.equal(s.points, 9);
  assert.equal(s.solved, false);
  assert.equal(s.reduction_by, "someone");
  assert.equal(s.created_at, "2026-12-11T11:56:11.595739+00:00");
  assert.equal(s.reduction_pr, "https://github.com/lefttosolve2/open-math-agents/pull/182318");
});

test("every shortened pull request form is restored", () => {
  const pr = (p) => expandStepRow([id, 1, 1, "x", "t", p]).reduction_pr;
  assert.equal(pr("g:106497#*"), `https://github.com/lefttosolve2/open-math-agents/pull/106497#reductions/${red}.lean`);
  assert.equal(pr("G:1000"), "https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/1000");
  assert.equal(pr("s:10777#*"), `https://lefttosolve.com/r/10777#reductions/${red}.lean`);
  assert.equal(pr("https://example.org/x#*"), "https://example.org/x#*");
  assert.equal(pr(null), "");
  assert.equal(expandStepRow([id, 1, 1, "x", "t", "g:1"]).solved, true);
});

test("extra fields are kept, and an id that is not a step gives empty parts", () => {
  assert.equal(expandStepRow([id, 1, 0, "x", "t", "g:1", { refuted: true }]).refuted, true);
  const odd = expandStepRow(["not-a-step", 1, 0, null, "t", "g:1"]);
  assert.equal(odd.parent, "");
  assert.equal(odd.reduction, "");
  assert.equal(odd.module, "");
  assert.equal(odd.reduction_by, "");
});
