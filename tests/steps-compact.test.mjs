import { reductionHypotheses, trimHypothesisTail } from "../lib/auditstatic.ts";
// The compact list of every step (lib/steps.ts expandStepRow; supabase oma_steps_compact_raw), read since 11 Dec 2026
// instead of the 28 MB list of objects that made pages exceed the Worker's memory. Checked against 400 real rows of the
// old format on 11 Dec (no difference). Run: node --experimental-strip-types --no-warnings --test tests/steps-compact.test.mjs
import assert from "node:assert/strict";
import test from "node:test";
import { reductionNamespace, solvedStepLookup, stepTitles, ledgerStepIndex, touchesStep, snapshotRefutations, expandStepRow, parseStep, reductionModule } from "../lib/steps.ts";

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

test("parent checks match full expansion, including overrides and nested steps", () => {
  const simple = (x) => [x, 1, 0, "someone", "t", "g:1#*"];
  const rows = [simple(id), simple("X.R1.H10"), simple("Y.R2.H1.R1.H1"),
    [...simple("Hidden.R1.H1"), { id: "Override", parent: "Other" }], expandStepRow(simple("Z.R12.H4"))];
  for (const list of [[], rows, ...rows.map((r) => [r])]) {
    const full = list.map((r) => Array.isArray(r) ? expandStepRow(r) : r);
    for (const key of ["", id, parseStep(id).parent, "X", "Y", "Y.R2.H1", "Z", "Hidden", "Hidden.R1.H1", "Other", "Override", "missing"]) {
      assert.equal(touchesStep(list, key), full.some((s) => s.id === key || s.parent === key), key);
    }
  }
});

test("refutations are scoped to each published snapshot", () => {
  const a = [{ problem_id: id, polarity: "disproof" }];
  const b = [{ problem_id: id, polarity: "proof" }];
  assert.equal(snapshotRefutations(a), snapshotRefutations(a));
  assert.deepEqual([...snapshotRefutations(a)], [red]);
  assert.equal(snapshotRefutations(b).size, 0);
});

test("ledger and title indexes match expansion, without replacing the cached compact rows", () => {
  const row = [id, 9, 0, "x", "t", "g:1#*"];
  const rows = [row, ["odd", 1, 0, null, "t", null], expandStepRow(["X.R12.H4", 2, 1, "x", "t", "s:4"]),
    [...row, { id: "custom", parent: "Y", k: 3, reduction: "Y.R2", points: 18 }], [...row, { points: 7 }]];
  const full = rows.map((r) => Array.isArray(r) ? expandStepRow(r) : r);
  assert.deepEqual(ledgerStepIndex(rows), new Map(full.map((s) => [s.id, { points: s.points, reduction: s.reduction }])));
  assert.deepEqual(stepTitles(rows), new Map(full.map((s) => [s.id, { k: s.k, parent: s.parent }])));
  assert.equal(rows[0], row);
});


test("embedded reductions cannot replace the requested hypotheses", () => {
  const block = (n, v) => `namespace OMA.R_demo_R${n} /- the selected block -/
def H1 : Prop := ${v} < 2
def H2 : Prop := ${v} ≤ 3
end OMA.R_demo_R${n}
`;
  const src = block(2, 0) + block(4, 1) + block(3, 2) + "/-\n" + block(4, 9) + "-/";
  assert.deepEqual(reductionHypotheses(src, reductionNamespace("demo.R4")), ["1 < 2", "1 ≤ 3"]);
  assert.deepEqual(reductionHypotheses(src, reductionNamespace("demo.R2")), ["0 < 2", "0 ≤ 3"]);
  assert.deepEqual(reductionHypotheses(src, reductionNamespace("demo.R1")), []);
});

test("an anonymous end leaves the following hypothesis visible and gaps never renumber", () => {
  const ns = reductionNamespace("demo.R1");
  const src = `namespace ${ns}
section
end

/- end ${ns} -/
def H1 : Prop := True
/-
end ${ns}
-/
def H2 : Prop := False
end ${ns}`;
  assert.equal(reductionHypotheses(src, ns)[1], "False");
  assert.deepEqual(reductionHypotheses(src.replace("def H1", "def H3"), ns), []);
});

test("term-level open is part of the hypothesis", () => {
  const ns = reductionNamespace("demo.R1");
  const body = "open scoped Classical in\n  True";
  assert.deepEqual(reductionHypotheses(`namespace ${ns}\ndef H1 : Prop :=\n  ${body}\ndef H2 : Prop := False\nend ${ns}`, ns), [body, "False"]);
});

test("a stored hypothesis drops the next definition's comment", () => {
  assert.equal(trimHypothesisTail("RiemannHypothesis\n\n/-- Cramér's prime-in-short-interval theorem at natural starting points. -/"), "RiemannHypothesis");
  assert.equal(trimHypothesisTail("n ≠ 0\n\n/-- The finite check: every 0 < n < 10^8 outside Euler's 65 is ab + bc + ca. -/"), "n ≠ 0");
  assert.equal(trimHypothesisTail("RiemannHypothesis\n\n-- The classical zero-counting bound N(T) = O(T log T).\n-- It is not part of H1."), "RiemannHypothesis");
  assert.equal(trimHypothesisTail("s.re = 1 / 2\n\n/- The prime primitive root bound of McGown, Treviño and Trudgian. -/"), "s.re = 1 / 2");
  assert.equal(trimHypothesisTail("-- here\n  open Classical in\n  True"), "-- here\n  open Classical in\n  True");
});

test("a line comment before the next hypothesis is not part of the statement", () => {
  const ns = reductionNamespace("demo.R1");
  const src = `namespace ${ns}
def H1 : Prop := RiemannHypothesis

-- The classical zero-counting bound N(T) = O(T log T).
def H2 : Prop := True
end ${ns}`;
  assert.deepEqual(reductionHypotheses(src, ns), ["RiemannHypothesis", "True"]);
});

test("nested scopes and comments inside a term cannot alter selected hypotheses", () => {
  const ns = reductionNamespace("demo.R1");
  const body = `∀ x : ℕ, /-
end ${ns}
-/
  open scoped Classical in
  x < x+1`;
  const src = `namespace ${ns}
namespace Inner
def H1 : Prop := False
end Inner
def H1 : Prop := ${body}
/-- next -/
def H2 : Prop :=
  -- here
  open Classical in
  True
end ${ns}`;
  assert.deepEqual(reductionHypotheses(src, ns), [body, "-- here\n  open Classical in\n  True"]);
});

test("module comments and command-level open in delimit hypotheses", () => {
  const ns = reductionNamespace("demo.R1");
  const src = `namespace
  ${ns}
def H1 : Prop := True
/-!
lemma example
-/
def H2 : Prop := False
open Classical in
theorem main : True := by trivial
end ${ns}`;
  assert.deepEqual(reductionHypotheses(src, ns), ["True", "False"]);
});

test("later commands do not become hypotheses, while local directives stay inside them", () => {
  const ns = reductionNamespace("demo.R1");
  for (const command of ["private lemma next : True := trivial", "set_option maxHeartbeats 200000 in",
    "abbrev Witness := True", "universe u v", "attribute [local simp] Nat.add_zero", "noncomputable def f := 0"]) {
    const term = "set_option pp.universes true in\n  ∀ (T : Type) [Inhabited T], ∃ t : T, t = t";
    const src = `namespace ${ns}
def H1 : Prop :=
  ${term}
${command}
def H2 : Prop :=
open Nat in
  ∀ n : ℕ, succ n > n
end ${ns}`;
    assert.deepEqual(reductionHypotheses(src, ns), [term, "open Nat in\n  ∀ n : ℕ, succ n > n"]);
  }
});

test("only complete command names end a term and only trailing comments are trimmed", () => {
  const ns = reductionNamespace("demo.R1");
  const body = `∀ end₁ : Nat,
  end₁ < end₁ + 2 ∧ '"' ≠ '«' ∧ "--" = "--"`;
  const src = `namespace ${ns}
def H1 : Prop := ${body} -- followed by a directive
  open Nat in
def H2 : Prop := succ 0 = 1
/- nested /- credit -/ on the next helper -/
private theorem ok : True := trivial
end ${ns}`;
  assert.deepEqual(reductionHypotheses(src, ns), [body, "succ 0 = 1"]);
});

test("dotted namespaces can close one component at a time", () => {
  const ns = reductionNamespace("demo.R1");
  const src = `namespace ${ns}
namespace A.B
def H1 : Prop := False
end B
def H2 : Prop := False
end A
def H1 : Prop := True
def H2 : Prop := True
end ${ns}`;
  assert.deepEqual(reductionHypotheses(src, ns), ["True", "True"]);
});

test("chained directives bind to the following term or command", () => {
  const ns = reductionNamespace("demo.R1");
  const wrap = "open Nat in\n  set_option pp.universes true in\n  ";
  const term = wrap + "succ 0 = 1";
  const src = `namespace ${ns}
def H1 : Prop :=
  ${term}
${wrap}def H2 : Prop := True
end ${ns}`;
  assert.deepEqual(reductionHypotheses(src, ns), [term, "True"]);
});

test("mutual definitions and multiline open directives preserve scope", () => {
  const ns = reductionNamespace("demo.R1");
  const term = "open\n    Nat in\n  succ 2 < 5";
  const src = `namespace ${ns}
def H1 : Prop := 1 < 2
mutual
  def aux : Nat := 17
end
open
  Nat in
def H2 : Prop := aux < 20
def H3 : Prop :=
  ${term}
def H4 : Prop := 2 < 4
end ${ns}`;
  assert.deepEqual(reductionHypotheses(src, ns), ["1 < 2", "aux < 20", term, "2 < 4"]);
});

test("named sections participate in qualified ends without changing the namespace", () => {
  const ns = reductionNamespace("demo.R1");
  for (const gap of [" ", "\n  "]) {
    const src = `namespace ${ns}
namespace Tmp
section${gap}Inner
def leaf := 6
end${gap}Tmp.Inner
section Detail
def H1 : Prop := True
end Detail
def H2 : Prop := False
end ${ns}`;
    assert.deepEqual(reductionHypotheses(src, ns), ["True", "False"]);
  }
});

test("one dotted end may close multiple nested namespaces", () => {
  const ns = reductionNamespace("demo.R4");
  const src = `namespace ${ns}
namespace Tmp
namespace Aux
def leaf := 4
end Tmp.Aux
def H1 : Prop := 2 < 5
def H2 : Prop := 1 < 4
end ${ns}`;
  assert.deepEqual(reductionHypotheses(src, ns), ["2 < 5", "1 < 4"]);
});

test("public sections balance and inline commands end hypotheses without splitting binders", () => {
  const ns = reductionNamespace("demo.R5");
  const body = "∀ («def» public₁ variables : Nat),\n  «def» + public₁ < variables + 2";
  for (const prefix of ["public section", "public noncomputable section"]) {
    for (const boundary of ["\npublic def aux := 3", " def aux := 3", " public def aux := 3", "\nopen Nat in def aux := 3", ""]) {
      const src = `namespace ${ns}
${prefix}
def leaf := 4
end
def H1 : Prop := ${body}${boundary} def H2 : Prop := open Nat in succ 0 < 5
end ${ns}`;
      assert.deepEqual(reductionHypotheses(src, ns), [body, "open Nat in succ 0 < 5"]);
    }
  }
});

test("contextual names on their own lines are terms and later doc comments are separate", () => {
  for (const name of ["variables", "lemma", "universes"]) {
    const body = "∀ (" + name + " : Nat),\n    " + name + " ≠ 0 → " + name + " > 0";
    for (const next of ["\nlemma aux {x : Nat} (h : x > 0) : x > 0 := h", " /-- helper -/\ntheorem aux : True := trivial", "\n#check H1"]) {
      const src = "namespace Demo\ndef H1 : Prop := " + body + next + "\nend Demo";
      assert.deepEqual(reductionHypotheses(src, "Demo"), [body]);
    }
  }
});

test("inline helper attributes end the preceding hypothesis, except inside literals and comments", () => {
  const prop = "∀ n : Nat, n ≤ 2*n";
  const quoted = '"@[simp]" = "@[simp]" /- @[simp] -/ ∧ True';
  const local = "let rec @[simp] count : Nat → Nat | 0 => 0 | n+1 => count n + 1; ∀ n, count n = n";
  const nested = 's!"{"@[simp]"}" = "@[simp]"';
  for (const attr of ["@[simp]", "@[local simp]", "@[simp 100]", "\n@[simp 100]\n"]) {
    const src = `namespace Demo
def H1 : Prop := ${prop} ${attr} theorem aux (n : Nat) : n+0=n := rfl
def H2 : Prop := ${quoted}
def H3 : Prop := ${local}
def H4 : Prop := ${nested}
end Demo`;
    assert.deepEqual(reductionHypotheses(src, "Demo"), [prop, quoted, local, nested]);
  }
});

test("an inline Mathlib lemma belongs to the next declaration", () => {
  const term = "∀ lemma n : Nat, lemma = n";
  assert.deepEqual(reductionHypotheses("namespace Demo\ndef H1 : Prop := " + term + "\nend Demo", "Demo"), [term]);
  for (const attr of ["", "@[simp] ", "@[local simp] "]) {
    const src = `import Mathlib.Tactic.Lemma
namespace Demo
def H1 : Prop := True ${attr}lemma aux (n : Nat) : n+0=n := rfl
def H2 : Prop := False
end Demo`;
    assert.deepEqual(reductionHypotheses(src, "Demo"), ["True", "False"]);
  }
});

test("reject ambiguous closes and invalid or repeated slot numbers", () => {
  const pair = "def H1 : Prop := True\ndef H2 : Prop := False";
  for (const body of ["namespace Other\nend Wrong\n" + pair, pair + "\ndef H1 : Prop := False",
    pair + "\ndef H5 : Prop := True", pair + "\ndef H02 : Prop := False"]) {
    assert.deepEqual(reductionHypotheses("namespace Demo\n" + body + "\nend Demo", "Demo"), []);
  }
  const src = "namespace Demo.A\nnamespace B.C\nend A.B.C\n" + pair + "\nend Demo";
  assert.deepEqual(reductionHypotheses(src, "Demo"), ["True", "False"]);
});

test("slots follow their numbers even in reverse order and raw strings cannot change scope", () => {
  const prop = 'r#"end Demo namespace Other def H1 : Prop := Bad"# ≠ ""';
  const src = "namespace Demo\ndef H2 : Prop := " + prop + "\ndef H1 : Prop := False\nend Demo";
  assert.deepEqual(reductionHypotheses(src, "Demo"), ["False", prop]);
});

test("multiline binders and local attributes stay inside terms, inline commands do not", () => {
  const binder = "∀\n  lemma n : Nat, lemma = n";
  const local = "let rec\n  @[simp] count : Nat → Nat | 0 => 0 | n+1 => count n + 1\n∀ n, count n = n";
  for (const command of ["opaque helper : Nat := 1", "#check H1", "variable (a : Nat)", "universe u", "local instance : Inhabited Nat := ⟨0⟩"]) {
    const src = `namespace Demo
def H1 : Prop := ${binder}
def H2 : Prop := ${local}
def H3 : Prop := True ${command}
end Demo`;
    assert.deepEqual(reductionHypotheses(src, "Demo"), [binder, local, "True"]);
  }
});

test("the warm step index matches scans for mixed shapes, replacements and same-length refreshes", async () => {
  const { snapshotTouchesStep, snapshotDisproved } = await import("../lib/steps.ts");
  const rows = Array.from({length: 1200}, (_, n) => ["P"+n+".R1.H1", 9, 0, "x", "t", "g:1"]);
  rows.push(["Hidden.R1.H1", 1, 0, "a", "t", "g:1", {id:"special",parent:"actual"}],
    ["odd", 1, 0, "a", "t", "g:1"], expandStepRow([id, 1, 0, null, "t", "g:1"]));
  for (let round=0; round<6; round++) {
    for (const key of ["", "P40", "P41.R1.H1", "Hidden", "special", "actual", "odd", id, parseStep(id).parent, "absent"])
      assert.equal(snapshotTouchesStep(rows,key), touchesStep(rows,key), key);
    if (round === 2) rows[40] = expandStepRow(rows[40]);
  }
  const fresh = rows.slice();
  fresh[41] = ["New.R1.H1", 9, 0, "x", "t", "g:1"];
  assert.equal(snapshotTouchesStep(fresh,"P41"), false);
  assert.equal(snapshotTouchesStep(fresh,"New"), true);
  const a = [{problem_id:id,polarity:"disproof"},{problem_id:id,polarity:"proof"}];
  assert.equal(snapshotDisproved(a,id),false);
  assert.equal(snapshotDisproved([...a].reverse(),id),true);
  assert.equal(snapshotDisproved(a,id),false);
});

test("the compact step index verifies hash collisions against original ids and parents", async () => {
  const { snapshotTouchesStep } = await import("../lib/steps.ts");
  // Aa and BB have identical base-31 hashes. Parent and step probes must
  // both reach the right entry, even with multiple links in one bucket.
  const rows = Array.from({length: 1100}, (_, n) => ["Aa.R1.H1", 1, 0, "x", "t", "g:1"]);
  for (let n = 0; n < 16; n++) assert.equal(snapshotTouchesStep(rows, "Aa"), true);
  for (const id of ["BB", "BB.R1.H1", "Aa", "Aa.R1.H1"]) {
    assert.equal(snapshotTouchesStep(rows, id), touchesStep(rows, id));
  }
});

test("solved page derives ordinary titles and preserves registration and last-row overrides", () => {
  const row = [id, 1, 0, null, "t", null];
  const rows = [row, ["odd", 1, 0, null, "t", null], ["catalog.R1.H1", 1, 0, null, "t", null],
    [...row, { id: "custom", parent: "Y", k: 3 }], expandStepRow(["other.R1.H1", 1, 0, null, "t", null])];
  const inCatalog = key => key.startsWith("catalog");
  const override = [...row, { parent: "Z", k: 4 }];
  const expanded = rows.map(r => Array.isArray(r) ? expandStepRow(r) : r);
  for (const snapshot of [[], rows, expanded, [...rows, override], [...rows, override, row],
    [...expanded, expandStepRow(override)], [...expanded, override, expandStepRow(row)]]) {
    const expected = stepTitles(snapshot);
    const lookup = solvedStepLookup(snapshot, inCatalog);
    for (const key of [...expected.keys(), "missing.R1.H1", "catalog.R1.H2", "unknown", "catalog"]) {
      const step = expected.get(key) ?? (inCatalog(key) ? null : parseStep(key));
      assert.equal(lookup.has(key), !!step, key);
      assert.equal(lookup.get(key)?.parent, step?.parent, key);
      assert.equal(lookup.get(key)?.k, step?.k, key);
    }
  }
});
