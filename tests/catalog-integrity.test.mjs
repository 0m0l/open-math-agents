import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

test("the catalogue copies the original theorem signature without its proof", t => {
  const cwd = fs.mkdtempSync(path.join(os.tmpdir(), "oma-catalog-"));
  t.after(() => fs.rmSync(cwd, { recursive: true, force: true }));
  for (const dir of ["statements", "data"]) fs.mkdirSync(path.join(cwd, dir));

  const expected = {};
  function check(id, source, signature) {
    fs.writeFileSync(path.join(cwd, "statements", id + ".lean"), source);
    expected[id] = signature;
  }

  const target = 'theorem main : ∀ sorry₀ : ℕ, let x := sorry₀; let sorry℘ := x; let y := sorry℘; let h : 0 < 5 := by decide\n  "x := by sorry" = "x := by sorry" ∧ ∀ «n--m» : ℕ, «n--m» < 5';
  const comment = "/- 🧮 /- nested -/ theorem main : False := by sorry -/\n";
  for (const [i, body] of ["sorry", "by\n  sorry", "by /- reason -/ sorry"].entries())
    check("nested" + i, comment + target + " := " + body + "\n-- := sorry\n", target);

  const binders = "theorem main {α : Type} [Inhabited α] (n : α) : n = n";
  check("binders", "theorem main₁ : True := by trivial\n" + binders + " := by sorry", binders);
  const chars = `theorem main : ∀ c : Char, c ≠ '«' → c ≠ '"' → c.toNat ≠ 34`;
  check("chars", chars + " := by sorry", chars);
  const strings = 'theorem\n  main : "--" = "--"';
  check("strings", strings + " /- proof -/ := sorry", strings);
  const raw = "theorem main : quoted.length = 3";
  check("raw", 'def quoted : String := r#"a"b"#\n' + raw + " := by sorry", raw);

  const simple = "theorem main : (1 : Nat) < 2";
  check("opener", "/-/- test -/\n" + simple + " := by sorry", simple);
  for (const [i, next] of [
    "abbrev Bound := Nat", "private def Bound := Nat", "@[simp] def bound := 2", "section\nend",
    "open scoped Classical\nend OMA", "open Nat\nexample: True := by trivial", "example: True := by trivial",
  ].entries()) check("after" + i, simple + " := by sorry\n" + next, simple);
  for (const [i, next] of ["theorem main_aux : True", "example : True", "example: True", "example(n : Nat) : True", "abbrev Bound : Nat"].entries())
    check("neighbor" + i, simple + " := by decide\n" + next + " := by sorry", "");
  check("where", simple + " := by exact aux\nwhere\n  aux : (1 : Nat) < 2 := by sorry", "");
  check("local", "theorem main : let h : True := by sorry; True := by trivial", "");
  check("localOpen", "theorem main : let k : Nat := by sorry\nopen Nat in\nk < k + 1 := by exact Nat.lt_succ_self _", "");
  check("proof", "theorem main : True := by\n  have h : True := by sorry\n  exact h", "");
  check("two", "theorem main : let h : True := by sorry; True := by sorry", "");

  const script = fileURLToPath(new URL("../scripts/build_statements.mjs", import.meta.url));
  execFileSync(process.execPath, [script], { cwd });
  const result = JSON.parse(fs.readFileSync(path.join(cwd, "data/statements.json"), "utf8"));
  for (const [id, signature] of Object.entries(expected)) assert.equal(result[id].lean, signature, id);
});
