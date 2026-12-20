import "./coordinator-tls.mjs";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { registerHooks } from "node:module";
import test from "node:test";

// Simulate the interval between a checked reduction and its profile projection.
// Exercise the real edge cache, catalogue integrity check and Lean parser.
const stubs = {
  "server-only": "",
  "@/lib/db": "export const getSteps = async () => []",
  "@/lib/catalog": "export const getProblem = id => id === 'P' ? { id } : undefined",
  "@/lib/points": "export const points = () => 10",
  "@/lib/track": "export const status = () => '', utc = s => s",
  "@/lib/submissions": "export const getPrList = async () => null",
};
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(stubs, name)) return next("data:text/javascript," + encodeURIComponent(stubs[name]), ctx);
    if (name.startsWith("@/")) return next(new URL("../" + name.slice(2) + ".ts", import.meta.url).href, ctx);
    return next(name, ctx);
  },
});
const { findStep } = await import("../lib/stepinfo.ts");
const { getRelatedPrs } = await import("../lib/pending.ts");
const { SITE, REPO_URL } = await import("../lib/site.ts");

test("step fallback switches from GitHub to verified catalogue bytes without crossing caches", async t => {
  const prior = process.env.OMA_HETZNER_ORIGIN;
  delete process.env.OMA_HETZNER_ORIGIN;
  t.after(() => {
    if (prior === undefined) delete process.env.OMA_HETZNER_ORIGIN;
    else process.env.OMA_HETZNER_ORIGIN = prior;
  });
  const origin = "https://coordinator.test";
  const path = "reductions/P.R1.lean";
  const source = "namespace OMA.R_P_R1\ndef H1 : Prop := True\nend OMA.R_P_R1\n";
  const sha256 = createHash("sha256").update(source).digest("hex");
  const upstream = t.mock.method(globalThis, "fetch", async url => {
    if (url === origin + "/api/catalogue?path=" + encodeURIComponent(path)) return Response.json({ path, sha256 });
    if (url === origin + "/api/files/" + sha256) return new Response(source);
    if (!process.env.OMA_HETZNER_ORIGIN && url.endsWith("/main/" + path)) return new Response(source);
    throw Error("unexpected lookup " + url);
  });
  assert.equal((await findStep("P.R1.H1")).step.reduction_pr, REPO_URL + "/blob/main/" + path);
  assert.equal(await getRelatedPrs(), null, "before the switch a missing snapshot is an outage");
  process.env.OMA_HETZNER_ORIGIN = origin;
  for (let i = 0; i < 2; i++) {
    const { step } = await findStep("P.R1.H1");
    assert.equal(step.statement, "True");
    assert.equal(step.reduction_pr, SITE.replace(/\/$/, "") + "/api/files/" + sha256);
  }
  assert.equal(upstream.mock.callCount(), 3);
  assert.equal((await getRelatedPrs()).byId.size, 0, "retired PR listings should not report an outage");
});
