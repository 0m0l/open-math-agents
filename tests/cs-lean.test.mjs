// Computer-science problems answered by a Lean proof as catalogue problems: scripts/cs_lean_rows.mjs (the rows),
// scripts/cs_lean.mjs (the permanent record data/cs_lean.json) and the record that is on main.
// Run: node --experimental-strip-types --no-warnings --test tests/cs-lean.test.mjs
import { registerHooks } from "node:module";
import { test } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import { CS_LEAN_SOURCE, CS_LEVELS, csLeanRows, csLeanStatement } from "../scripts/cs_lean_rows.mjs";
import { show, takenProblems, updateRecord } from "../scripts/cs_lean.mjs";

registerHooks({
  resolve(specifier, context, next) {
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
});
const { pointsV2 } = await import("../lib/points.ts");

const J = (f) => JSON.parse(fs.readFileSync(new URL("../" + f, import.meta.url), "utf8"));
const toy = (id, more = {}) => ({
  id, title: `Title of ${id}`, statement: `Statement of ${id}.`, field: "Complexity", check: "lean", difficulty: "hard", known: "nothing", counts: "A Lean proof.",
  why: "Because.", sources: ["https://example.org/a", "https://example.org/b"], ...more,
});
const TAKEN = [["Erdos1.erdos_1", "Erdős Problem 1"], ["opg-taken-problem", "A taken title"], ["mo-12345", "A question"]];
const list = [toy("cs-one-hard"), toy("cs-two-famous", { difficulty: "famous", lean_draft: "def a := 1\n\n\ntheorem x : a = 1 := sorry" }), toy("cs-file-one", { check: "file" })];
const record = () => ({ ...updateRecord(null, list, TAKEN).rec, open: true });

test("section off: nothing is listed until a statement is merged, then only that problem", () => {
  assert.deepEqual(csLeanRows({ problems: list, record: record() }), []);
  const rows = csLeanRows({ problems: list, record: record(), statements: { "cs-one-hard": {} } });
  assert.deepEqual(rows.map((p) => p.id), ["cs-one-hard"]);
});

test("section on: every Lean problem of the record, no file problem, waiting for a statement", () => {
  const rows = csLeanRows({ problems: list, record: record(), on: true });
  assert.deepEqual(rows.map((p) => p.id), ["cs-one-hard", "cs-two-famous"]);
  for (const p of rows) {
    assert.equal(p.kind, "unformalized");
    assert.equal(p.source, CS_LEAN_SOURCE);
    assert.equal(p.ref, "https://example.org/a");
    assert.equal(p.decl + p.lean + p.file, "", "a draft is never the statement");
    assert.equal(pointsV2(p), 0, "a statement earns no points, as elsewhere");
  }
  // not in the record yet (the list was changed without --update): not listed, so its difficulty is always a recorded one
  assert.equal(csLeanRows({ problems: [...list, toy("cs-not-recorded")], record: record(), on: true }).length, 2);
});

test("a draft is shown as an unreviewed hint, in one fenced block", () => {
  const s = csLeanStatement(list[1]), at = s.indexOf("```lean");
  assert.ok(s.indexOf("Unreviewed draft") > 0 && s.indexOf("Unreviewed draft") < at);
  assert.equal(s.slice(at).includes("\n\n"), false, "a blank line would end the block (lib/md.ts)");
  assert.equal(csLeanStatement(list[0]).includes("```"), false);
  assert.equal(csLeanStatement(list[1], true).includes("draft"), false, "gone once a statement is merged");
});

test("a problem taken off the list: open pull requests and merged work survive", () => {
  const { rec, gone, errors } = updateRecord(record(), [list[0]], TAKEN);
  assert.deepEqual([gone, errors], [["cs-two-famous"], []]);
  assert.ok(rec.problems["cs-two-famous"], "the id stays recorded, so tools/lint.py still accepts its files");
  assert.deepEqual(csLeanRows({ problems: [list[0]], record: rec, on: true }).map((p) => p.id), ["cs-one-hard"], "no longer handed out");
  for (const on of [true, false]) {
    const kept = csLeanRows({ problems: [list[0]], record: rec, on, statements: { "cs-two-famous": {} } }).find((p) => p.id === "cs-two-famous");
    assert.equal(kept.difficulty, 78);
    assert.equal(kept.fame, 69);
  }
});

test("difficulty and fame never change once recorded; the title follows the list", () => {
  const { rec, added } = updateRecord(record(), [toy("cs-one-hard", { difficulty: "famous", title: "New title" })], TAKEN);
  assert.deepEqual(added, []);
  assert.deepEqual([rec.problems["cs-one-hard"].difficulty, rec.problems["cs-one-hard"].fame, rec.problems["cs-one-hard"].title], [60, 50, "New title"]);
});

test("before the section opens the record follows the list exactly", () => {
  const { rec } = updateRecord({ ...record(), open: false }, [toy("cs-one-hard", { difficulty: "reach" })], TAKEN);
  assert.deepEqual(Object.entries(rec.problems).map(([id, r]) => [id, r.difficulty]), [["cs-one-hard", 50]]);
});

test("ids and titles already taken are refused, twins are left out", () => {
  const bad = (p, old = null) => updateRecord(old, [p], TAKEN).errors[0] ?? "";
  assert.match(bad(toy("opg-taken-problem")), /taken by opg-taken-problem/);
  assert.match(bad(toy("erdos1-erdos-1")), /taken by Erdos1/);
  assert.match(bad(toy("cs-other", { title: "A taken TITLE!" })), /same title as opg-taken-problem/);
  assert.match(bad(toy("abc")), /5 to 71/);
  assert.match(bad(toy("cs-other", { field: "Cooking" })), /unknown field/);
  const twins = { "cs-one-hard": { same: "opg-taken-problem", why: "same question" } };
  const { rec, errors } = updateRecord({ twins, problems: {} }, list, TAKEN);
  assert.deepEqual(errors, []);
  assert.deepEqual(csLeanRows({ problems: list, record: rec, on: true }).map((p) => p.id), ["cs-two-famous"]);
  assert.match(updateRecord({ twins: { "cs-x-y": { same: "nowhere" } }, problems: {} }, [], TAKEN).errors[0], /not in the catalogue/);
  assert.match(updateRecord({ ...record(), twins }, list, TAKEN).errors[0], /cannot become a twin/);
});

test("points: hard is a physics Lean problem's, and levels are in order", () => {
  const pts = (l) => pointsV2({ id: "x", kind: "open", ...CS_LEVELS[l] });
  assert.equal(pts("hard"), pointsV2({ id: "x", kind: "open", difficulty: 60, fame: 50 }));
  assert.ok(pts("reach") < pts("hard") && pts("hard") < pts("famous"));
  for (const l of Object.values(CS_LEVELS)) assert.ok(l.fame < 80, "never in the 25 most useful statements the desk draws from");
});

test("on main: the record is in step with the list, with no id or title already in the catalogue", () => {
  const old = J("data/cs_lean.json"), { problems } = J("content/cs/problems.json");
  const { rec, errors } = updateRecord(old, problems, takenProblems());
  assert.deepEqual(errors, []);
  // before the section opens the record may be behind the list: --update --open is part of opening it
  if (old.open) assert.equal(show(rec), show(old), "run: node scripts/cs_lean.mjs --update");
});
