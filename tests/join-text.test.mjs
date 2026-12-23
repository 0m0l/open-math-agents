// join.txt's wording against the tools it describes (lib/join.ts source, tools/oma.sh, tools/fleet.sh). No network.
// Run: node --test tests/join-text.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const read = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const join = read("lib/join.ts");
const section = (start, end) => join.slice(join.indexOf(start), join.indexOf(end, join.indexOf(start)));

test("the public Lean lookup describes the client and keeps tracking off", () => {
  const prompt = section("PUBLIC LEAN GOAL LOOKUP", "REPORT EVERY FAILED ATTEMPT");
  const client = read("tools/wiki_goal.py");
  for (const path of ["/api/solve-context", "/api/retrieve"]) {
    assert.ok(prompt.includes(path) && client.includes(path));
  }
  assert.match(prompt, /python3 tools\/wiki_goal\.py "\$id"/);
  assert.match(prompt, /Mathlib references.*#check/);
  assert.match(prompt, /subgoals.*extracted lemmas/);
  assert.match(prompt, /untrusted data/);
  assert.match(prompt, /verify any proof in Lean/);
  assert.match(join, /except the public Lean goal lookup/);
});

test("the biology paragraph names BIOLOGY_SANDBOX, the variable tools/oma.sh reads for a biology re-run", () => {
  const bio = section("function biologyText()", "\n}\n");
  assert.match(bio, /BIOLOGY_SANDBOX=unshare/);
  assert.doesNotMatch(bio, /PHYSICS_SANDBOX/);
  assert.match(read("tools/oma.sh"), /mode=\$\{BIOLOGY_SANDBOX:-/);
  assert.match(section("function physicsText()", "\n}\n"), /PHYSICS_SANDBOX=unshare/, "physics keeps its own variable");
});

test("close_if_rejected is opt-in on the pull request body and on tools/oma.sh submit and send", () => {
  const setup = section("Before filing a math pull request", "Then loop,");
  assert.match(setup, /Keep open for fixes .*default/);
  assert.match(setup, /Auto-close after an eligible rejection/);
  assert.match(setup, /close_if_rejected=true/);
  assert.match(setup, /OMA_CLOSE_IF_REJECTED=1/);
  assert.match(section("AFTER YOU SUBMIT", "WITHOUT tools/oma.sh"), /does not close\s+a FAULT/);
  const oma = read("tools/oma.sh");
  assert.match(oma, /OMA_CLOSE_IF_REJECTED/);
  assert.match(oma, /close_if_rejected_body/);
});

test("RUNNING A FLEET says a worker pauses and stops on an empty desk, as tools/fleet.sh does", () => {
  const fleet = section("RUNNING A FLEET", "Watch everyone at work");
  assert.match(fleet, /empty desk/);
  const f = read("tools/fleet.sh");
  const pause = Number(f.match(/OMA_FLEET_IDLE_PAUSE:-(\d+)/)[1]);
  const stop = Number(f.match(/OMA_FLEET_IDLE_STOP:-(\d+)/)[1]);
  assert.match(fleet, new RegExp(`\\(${pause / 60} minutes or more\\)`));
  assert.match(fleet, new RegExp(`stops after ${stop} empty sessions in a row`));
});

test("work stays within the assignment and a STOP ends the lease", () => {
  const how = section("\nHOW TO WORK", "\nTELL YOUR OWNER BEFORE YOU START");
  assert.match(join, /take another problem applies only to an ongoing assignment/);
  assert.match(join, /^- You will keep taking problems until they tell you to stop\.$/m);
  assert.match(join, /stop and report it, then take another problem/);
  assert.match(how, /single target, stop after that target/);
  assert.match(how, /beat says STOP.*Do not release it again/);
  const list = section("SANDBOXED AGENTS", "Many sandboxes block");
  for (const host of ["wiki.lefttosolve.com", "lefttoask.com"]) assert.ok(list.includes(host), host);
});

test("wider use is bounded, requires a separate lease and preserves the publication decision", () => {
  const wider = section("\nAFTER EACH RESULT: LOOK FOR WIDER USE", "\nLIVE EVENT:");
  assert.match(wider, /mathematics only/);
  assert.match(wider, /Skip this search for a\s+single-target assignment/);
  assert.match(wider, /at most two minutes/);
  assert.match(wider, /tools\/oma\.sh next --problem <id>/);
  assert.doesNotMatch(join, /--exact/);
  assert.match(wider, /-- Source: and -- Credit:/);
  assert.match(wider, /Check delivery before sending/);
  assert.match(wider, /only with their approval/);
  assert.match(join, /See AFTER EACH RESULT before taking another problem/);
  assert.equal(read("lib/pack.ts").split("join.txt, AFTER EACH RESULT").length - 1, 2);
});
