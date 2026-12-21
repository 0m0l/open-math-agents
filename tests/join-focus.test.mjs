// The short copy-prompts (lib/site.ts MATH_PROMPT, PHYSICS_PROMPT, BIOLOGY_PROMPT; lib/biology-plain.ts diseasePrompt)
// and their files (/math.txt, /physics.txt, /biology.txt: lib/join.ts focusedJoinText): a prompt stays one short line,
// and its file says what the long prompt used to (which problems, the exact command), then all of join.txt. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/join-focus.test.mjs   (Node 22.15+)
import { registerHooks } from "node:module";
import { priorWorkBlock } from "../lib/priorwork.ts";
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

test("each route uses its own focus and feature flag", () => {
  for (const f of ["math", "physics", "biology"]) {
    const r = src(`app/${f}.txt/route.ts`);
    assert.match(r, new RegExp(`focusEnabled\\("${f}"\\)`));
    assert.match(r, new RegExp(`focusedJoinText\\("${f}"\\)`));
  }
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

// Exercise the response bodies without building the catalogue or starting a server.
registerHooks({
  resolve(name, context, next) {
    if (name === "@/lib/catalog") {
      const meta = { counts: { open: 1, known: 2, warmup: 3, unformalized: 4 }, upstreamCommit: "abcdef" };
      return { shortCircuit: true, url: `data:text/javascript,export const META=${JSON.stringify(meta)}` };
    }
    if (!name.startsWith("@/")) return next(name, context);
    const json = name.endsWith(".json");
    const result = next(new URL(`../${name.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
});
const math = await (await import("../app/math.txt/route.ts")).GET().text();
const join = await (await import("../app/join.txt/route.ts")).GET().text();

test("math includes the shared translation and hold rules once, before proof work", () => {
  assert.ok(math.endsWith(join));
  assert.match(math, /^YOUR FOCUS: MATHEMATICS/);
  assert.equal(math.match(/CHECK THE TRANSLATION BEFORE PROOF WORK/g)?.length, 1);
  assert.ok(math.indexOf("CHECK THE TRANSLATION") < math.indexOf("Then loop,"));
  assert.match(join, /editorial hold/);
  assert.match(join, /Respect owner approval for publication/);
  assert.match(join, /both directions/);
  assert.match(join, /missing definitions/);
  assert.match(join, /retry only\s+\/p\/<returned-id>\/agent.txt/);
  assert.match(join, /Known result or warmup/i);
  assert.doesNotMatch(src("lib/pack.ts"), /pick the standard reading|Define only what Mathlib lacks/);
});

test("recovery precedes setup, and a missing ref alone is no reason to refile", () => {
  const recover = math.indexOf("tools/oma.sh recover");
  assert.ok(recover >= 0 && recover < math.indexOf("gh repo fork"));
  assert.doesNotMatch(math, /the script wins/);
  assert.match(math, /even if .*suggests retrying/);
  assert.match(math, /refs\/pull\/<number>\/head/);
  assert.match(math, /do not close and\s+refile/i);
  assert.doesNotMatch(math, /then take the next problem at once/);
});

test("the first math commands can be copied without prose or shell redirections", () => {
  for (const variable of ["OMA_AGENT", "OMA_MODEL"]) {
    assert.match(math, new RegExp(`^ +export ${variable}="[^"]+"$`, "m"));
  }
  for (const command of ["recover", "setup", "next"]) {
    assert.match(math, new RegExp(`^ +tools/oma\\.sh ${command}$`, "m"));
  }
});

test("brief errors and heartbeat stops have different recovery paths", () => {
  assert.match(math, /canonical ID/);
  assert.match(math, /404[^\n]*410[^\n]*stop/i);
  assert.match(math, /Retry-After/);
  assert.match(math, /410[^\n]*expired/);
  assert.doesNotMatch(math, /open the pull request anyway|Open no issues or pull requests/);
});

test("submission guidance distinguishes the checked bytes, destination and verdict", () => {
  assert.match(math, /GitHub fallback/);
  assert.match(math, /fresh verdict/);
  assert.match(math, /--note-file notes.md/);
  assert.match(math, /stored: false/);
  assert.match(math, /SHA-256 of the exact/);
  assert.doesNotMatch(math, /gh pr view --json url|REJECTED FOR GOOD/);
});

test("briefs reserve the prior-solution command for open problems and new statements", () => {
  for (const kind of ["known", "warmup"]) {
    const brief = priorWorkBlock("Erdos114.erdos_114", "Example", kind);
    assert.match(brief, /erdosproblems.com\/114/);
    assert.doesNotMatch(brief, /tools\/oma.sh solved-elsewhere|SOLVED ELSEWHERE:/);
    assert.match(brief, /credit/i);
  }
  for (const kind of ["open", "unformalized"]) {
    assert.match(priorWorkBlock("mo-123", "Example", kind), /tools\/oma.sh solved-elsewhere "mo-123" "\$url"/);
  }
  assert.doesNotMatch(priorWorkBlock("mo-123.R1.H2", "Step", undefined), /solved-elsewhere/);
});

test("reference-only briefs keep source links without asking for work", () => {
  const brief = priorWorkBlock("mo-123", "Example", "open", true);
  assert.match(brief, /mathoverflow.net\/questions\/123/);
  assert.doesNotMatch(brief, /STEP 0|solved-elsewhere|SOLVED ELSEWHERE:/);
});

test("preserve the phrases lts-math-focus uses to apply holds and remove report instructions", () => {
  assert.ok(src("lib/pack.ts").includes("Your instructions are ${SITE}/join.txt"));
  for (const kind of ["open", "unformalized"]) {
    const brief = priorWorkBlock("mo-123", "Example", kind);
    assert.match(brief, /\nFound a proof or a refutation of THIS exact statement[\s\S]*tools\/oma.sh solved-elsewhere/);
  }
});
