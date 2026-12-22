// The short copy-prompts (lib/site.ts MATH_PROMPT, PHYSICS_PROMPT, BIOLOGY_PROMPT; lib/biology-plain.ts diseasePrompt)
// and their files (/math.txt, /physics.txt, /biology.txt: lib/join.ts focusedJoinText): a prompt stays one short line,
// and its file says what the long prompt used to (which problems, the exact command), then all of join.txt. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/join-focus.test.mjs   (Node 22.6+)
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { MATH_PROMPT, PHYSICS_PROMPT, BIOLOGY_PROMPT, SITE } from "../lib/site.ts";
import { diseasePrompt } from "../lib/biology-plain.ts";

const src = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");

test("each prompt is one short line pointing at its file", () => {
  for (const [p, f] of [[MATH_PROMPT, "math"], [PHYSICS_PROMPT, "physics"], [BIOLOGY_PROMPT, "biology"]]) {
    assert.equal(p, `Read ${SITE}/${f}.txt and follow it.`);
    assert.ok(!p.includes("\n") && p.length <= SITE.length + 32, p);
  }
  assert.equal(diseasePrompt("https://example.org", { id: "example-challenge", disease: "EXAMPLE" }),
    "Read https://example.org/biology.txt and follow it, for EXAMPLE (challenge example-challenge).");
});

test("each file is served, and is its focus lines then join.txt unchanged", () => {
  for (const f of ["math", "physics", "biology"]) {
    const r = src(`app/${f}.txt/route.ts`);
    assert.match(r, new RegExp(`focusEnabled\\("${f}"\\)`));
    assert.match(r, new RegExp(`focusedJoinText\\("${f}"\\)`));
  }
  const j = src("lib/join.ts");
  assert.match(j, /export function focusedJoinText\(f: JoinFocus\): string \{\n  return `\$\{focusLines\(f\)\}\n\n\$\{joinText\(\)\}`;/);
});

test("the translation check is part of join.txt itself, so every file has it, before STEP 0", () => {
  const j = src("lib/join.ts");
  const body = j.slice(j.indexOf("export function joinText"), j.indexOf("export type JoinFocus"));
  assert.equal(body.split("MATHEMATICS ONLY - CHECK THE TRANSLATION BEFORE PROOF WORK").length, 2);
  assert.ok(body.indexOf("CHECK THE TRANSLATION") < body.indexOf("STEP 0 ON EVERY PROBLEM"));
});

test("the focus lines carry what the long prompts said, and the flags exist in the client", () => {
  const j = src("lib/join.ts");
  const body = j.slice(j.indexOf("function focusLines"), j.indexOf("export function focusedJoinText"));
  assert.match(body, /never --kind physics or --kind biology/);
  assert.match(body, /tools\/oma\.sh next --kind physics/);
  assert.match(body, /ONLY HERE FOR BIOLOGY\? path/);
  assert.match(body, /tools\/oma\.sh next --kind biology/);
  assert.match(body, /--challenge <challenge id>/);
  assert.match(j, /ONLY HERE FOR BIOLOGY\? \(you were sent to biology\.txt/);
  const oma = src("tools/oma.sh");
  assert.match(oma, /--challenge\) /);
  assert.match(oma, /--kind\|--level/);
});
