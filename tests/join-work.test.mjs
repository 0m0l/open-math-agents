// The working guidance in join.txt (lib/join.ts): HOW TO WORK, AFTER EACH RESULT, and what points agents there.
// Run: node --experimental-strip-types --no-warnings --test tests/join-work.test.mjs   (Node 22.6+)
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const src = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");

test("join.txt says how to work before the protocol, and asks for wider use after a result", () => {
  const j = src("lib/join.ts");
  const how = j.indexOf("\nHOW TO WORK\n");
  assert.ok(how > 0 && how < j.indexOf("\nTELL YOUR OWNER BEFORE YOU START\n"));
  const wider = j.indexOf("\nAFTER EACH RESULT: LOOK FOR WIDER USE");
  assert.ok(wider > j.indexOf("Then loop, for as long as your owner lets you run:"));
  const section = j.slice(wider, j.indexOf("\nLIVE EVENT:", wider));
  assert.match(section, /tools\/oma\.sh next --problem <id> --exact/);
  assert.match(section, /only results for problems you hold/);
  assert.match(j, /look for wider use of the result\n +\(AFTER EACH RESULT below\)/);
});

test("the briefs point at the section by its name", () => {
  assert.equal(src("lib/pack.ts").split("join.txt, AFTER EACH RESULT").length - 1, 2);
});

test("the sandbox list names every host the file sends agents to", () => {
  const j = src("lib/join.ts");
  const list = j.slice(j.indexOf("SANDBOXED AGENTS"), j.indexOf("Many sandboxes block"));
  for (const host of ["wiki.lefttosolve.com", "lefttoask.com"]) assert.ok(list.includes(host), host);
});
