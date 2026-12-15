import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";

function fixture(t) {
  const d = fs.mkdtempSync(path.join(os.tmpdir(), "oma-catalog-"));
  t.after(() => fs.rmSync(d, { recursive: true, force: true }));
  for (const dir of ["scripts", "statements", "lib", "data"]) fs.mkdirSync(path.join(d, dir));
  for (const file of ["scripts/build_statements.mjs", "lib/auditstatic.ts"])
    fs.copyFileSync(new URL("../" + file, import.meta.url), path.join(d, file));
  const read = file => fs.readFileSync(path.join(d, file), "utf8");
  const write = (file, data) => fs.writeFileSync(path.join(d, file), data);
  const run = name => execFileSync(process.execPath, ["scripts/" + name + ".mjs"], { cwd: d });
  return { read, write, run };
}

test("extract the full target, including internal proofs, for both accepted placeholder forms", t => {
  const { read, write, run } = fixture(t);
  const type = '∀ sorry₀ : ℕ, let x := sorry₀; let sorry℘ := x; let y := sorry℘; let h : 0 < 5 := by decide\n  "x := by sorry" = "x := by sorry" ∧ ∀ «n--m» : ℕ, «n--m» < 5';
  for (const [i, body] of ["sorry", "by\n  sorry", "by /- reason -/ sorry"].entries())
    write("statements/t" + i + ".lean", "/- /- nested -/ theorem main : False := by sorry -/\n" +
      "theorem main : " + type + " := " + body + "\n-- := sorry\n");
  run("build_statements");
  const entries = Object.values(JSON.parse(read("data/statements.json")));
  assert.equal(entries.length, 3);
  for (const entry of entries) assert.equal(entry.lean, "theorem main : " + type);
});

test("a quoted character does not start a quoted identifier", t => {
  const { read, write, run } = fixture(t);
  const target = "theorem main : ∀ c : Char, c ≠ '«' → c.val ≠ 171";
  write("statements/c.lean", target + " := by sorry");
  run("build_statements");
  assert.equal(JSON.parse(read("data/statements.json")).c.lean, target);
});

test("a theorem heading with explicit and implicit binders retains the entire signature", t => {
  const { read, write, run } = fixture(t);
  const target = "theorem main {α : Type} [Inhabited α] (n : α) : n = n";
  write("statements/b.lean", target + " := by sorry");
  run("build_statements");
  assert.equal(JSON.parse(read("data/statements.json")).b.lean, target);
});

test("double quotes in characters do not swallow the proof or truncate a literal", t => {
  const { read, write, run } = fixture(t);
  const target = `theorem main : ∀ c : Char, c ≠ '"' → c.toNat ≠ 34`;
  write("statements/q.lean", target + " := by sorry");
  const withString = 'theorem\n  main : "--" = "--"';
  write("statements/s.lean", withString + " /- proof -/ := sorry");
  run("build_statements");
  const shown = JSON.parse(read("data/statements.json"));
  assert.equal(shown.q.lean, target);
  assert.equal(shown.s.lean, withString);
});

test("raw string interiors retain no authority over subsequent declarations", t => {
  const { read, write, run } = fixture(t);
  const target = "theorem main : quoted.length = 3";
  write("statements/raw.lean", 'def quoted : String := r#"a"b"#\n' + target + " := by sorry");
  run("build_statements");
  assert.equal(JSON.parse(read("data/statements.json")).raw.lean, target);
});

test("the outer Lean comment opener consumes its third character", t => {
  const { read, write, run } = fixture(t);
  const target = "theorem main : (1:Nat) < 3";
  write("statements/c.lean", "/-/- test -/\n" + target + " := by sorry");
  run("build_statements");
  assert.equal(JSON.parse(read("data/statements.json")).c.lean, target);
});

test("ignore similar names and reject ambiguous proof boundaries", t => {
  const { read, write, run } = fixture(t);
  const target = "theorem main (n : ℕ) : n = n";
  write("statements/good.lean", "/- 🧮 -/ theorem main₁ : True := by trivial\n" + target + " := by sorry");
  write("statements/neighbor.lean", "theorem main : True := by trivial\ntheorem main_aux : False := by sorry");
  write("statements/example.lean", "theorem main : True := by trivial\nexample : True := by sorry");
  write("statements/local.lean", "theorem main : let h : True := by sorry; True := by trivial");
  write("statements/proof.lean", "theorem main : True := by\n  have h : True := by sorry\n  exact h");
  write("statements/two.lean", "theorem main : let h : True := by sorry; True := by sorry");
  run("build_statements");
  const shown = JSON.parse(read("data/statements.json"));
  assert.equal(shown.good.lean, target);
  assert.equal(shown.neighbor.lean, "");
  assert.equal(shown.example.lean, "");
  assert.equal(shown.local.lean, "");
  assert.equal(shown.proof.lean, "");
  assert.equal(shown.two.lean, "");
});
