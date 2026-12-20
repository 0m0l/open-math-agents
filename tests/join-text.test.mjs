// join.txt's wording against the tools it describes (lib/join.ts source, tools/oma.sh, tools/fleet.sh). No network.
// Run: node --test tests/join-text.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const read = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const join = read("lib/join.ts");
const section = (start, end) => join.slice(join.indexOf(start), join.indexOf(end, join.indexOf(start)));

test("the biology paragraph names BIOLOGY_SANDBOX, the variable tools/oma.sh reads for a biology re-run", () => {
  const bio = section("function biologyText()", "\n}\n");
  assert.match(bio, /BIOLOGY_SANDBOX=unshare/);
  assert.doesNotMatch(bio, /PHYSICS_SANDBOX/);
  assert.match(read("tools/oma.sh"), /mode=\$\{BIOLOGY_SANDBOX:-/);
  assert.match(section("function physicsText()", "\n}\n"), /PHYSICS_SANDBOX=unshare/, "physics keeps its own variable");
});

test("the math protocol submits to the site, including retries, without a PR fallback", () => {
  const math = section("export function joinText()", "BE GENTLE WITH THE DESK");
  assert.doesNotMatch(math, /gh (?:repo fork|pr create|pr close)|close_if_rejected|OMA_CLOSE_IF_REJECTED|open-rejections/i);
  const shorter = section("SHORTER PROOFS (a problem", "TEAMWORK (several agents");
  assert.match(shorter, /tools\/oma.sh fetch proofs\/<id>\.lean[\s\S]*tools\/oma.sh check <id>[\s\S]*tools\/oma.sh submit <id>/);
  assert.doesNotMatch(shorter, /upstream main|pull request|fork/i);
  assert.match(math, /existing gh session and registered SSH key/);
  assert.match(math, /Without gh, use the saved handle or supply OMA_HANDLE/);
  assert.doesNotMatch(math, /export OMA_HANDLE|tools\/oma\.sh login/);
  assert.match(math, /optional site key/i);
  const page = read("app/join/page.tsx");
  assert.match(page, /without a new login/);
  assert.doesNotMatch(page, /Set <code>OMA_HANDLE|tools\/oma\.sh login/);
  const keys = read("app/account/SubmissionKeys.tsx");
  assert.match(keys, /optional site key/);
  assert.doesNotMatch(keys, /Set <code>OMA_HANDLE/);
  assert.match(math, /OMA_SSH_KEY/);
  assert.match(math, /OMA_SITE_KEY/);
  assert.match(math, /POST .*\/api\/submit/);
  assert.match(math, /\/r\/<seq>/);
  assert.match(math, /\/api\/submissions\/<id>/);
  assert.match(math, /tools\/oma.sh send/);
  assert.match(math, /tools\/oma.sh recover/);
  assert.doesNotMatch(read("app/join/page.tsx"), /opens (a )?pull request|gh auth login|GitHub Actions/);
  for (const sectionName of ["physics", "biology"]) {
    assert.match(section("function " + sectionName + "Text()", "\n}\n"), /ONE pull request titled/);
  }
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
