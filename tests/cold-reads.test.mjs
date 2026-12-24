// What the first opening of /prizes, /board, /c and /p reads (24 Dec 2026): the rows of the shared lists they show, not the whole
// lists made into objects. Run: node --experimental-strip-types --no-warnings --test tests/cold-reads.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";

const root = new URL("../", import.meta.url), read = (f) => readFileSync(new URL(f, root), "utf8");
test("each page asks for the part it shows", () => {
  const board = read("app/board/page.tsx"), prizes = read("app/prizes/page.tsx"), cert = read("lib/cert.ts"), problem = read("app/p/[id]/page.tsx");
  assert.ok(/getStepRows\(\)/.test(board) && !/getSteps\(\)/.test(board));
  assert.ok(/getSolvedWhere\(/.test(prizes) && !/getSolved\(\)/.test(prizes));
  assert.ok(/getSolvedNear\(problemId\)/.test(cert) && !/getSolved\(\)/.test(cert));
  // a problem's history is asked for with its statement
  assert.ok(problem.indexOf("soft(isActive(id), true)") < problem.lastIndexOf("await getFullOnce(id)"));
});
