// lib/ghoidc.ts verifyWorkflowTokenFor: a token of exactly the named workflow (land-audit.yml for app/api/verdict/hz1's
// audit results), never one of the merging workflows; and verifyWorkflowToken still refuses a land-audit.yml token.
// node --experimental-strip-types --no-warnings --test tests/hz1oidc.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";

const STUBS = { "server-only": "export {};", "@/lib/site": `export const REPO = "o/r";` };
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    if (!s.startsWith("@/")) return next(s, c);
    return next(new URL(`../${s.slice(2)}.ts`, import.meta.url).href, c);
  },
  load(u, c, next) { return u.startsWith("stub:") ? { format: "module", source: STUBS[u.slice(5)], shortCircuit: true } : next(u, c); },
});
const b64u = (b) => Buffer.from(b).toString("base64url");
const pair = await crypto.subtle.generateKey({ name: "RSASSA-PKCS1-v1_5", modulusLength: 2048, publicExponent: new Uint8Array([1, 0, 1]), hash: "SHA-256" }, true, ["sign", "verify"]);
const jwk = { ...(await crypto.subtle.exportKey("jwk", pair.publicKey)), kid: "k1" };
globalThis.fetch = async () => new Response(JSON.stringify({ keys: [jwk] }), { status: 200 });
async function token(workflow, claims = {}) {
  const h = b64u(JSON.stringify({ alg: "RS256", kid: "k1" }));
  const c = b64u(JSON.stringify({ iss: "https://token.actions.githubusercontent.com", aud: "lefttosolve.com", exp: Math.floor(Date.now() / 1000) + 300,
    repository_id: 1471973920, ref: "refs/heads/main", repository: "o/r", workflow_ref: `o/r/.github/workflows/${workflow}@refs/heads/main`, ...claims }));
  return `${h}.${c}.${b64u(new Uint8Array(await crypto.subtle.sign("RSASSA-PKCS1-v1_5", pair.privateKey, new TextEncoder().encode(`${h}.${c}`))))}`;
}
const { verifyWorkflowToken, verifyWorkflowTokenFor } = await import("../lib/ghoidc.ts");

test("a land-audit.yml token: valid for the audit only, never for a merging workflow's call", async () => {
  const audit = await token("land-audit.yml"), batch = await token("batch-pr.yml");
  assert.ok(await verifyWorkflowTokenFor(audit, "land-audit.yml"));
  assert.equal(await verifyWorkflowToken(audit), null, "the merging workflows' list is unchanged");
  assert.equal(await verifyWorkflowTokenFor(batch, "land-audit.yml"), null);
  assert.ok(await verifyWorkflowToken(batch));
  assert.equal(await verifyWorkflowTokenFor(await token("land-audit.yml", { ref: "refs/heads/feature" }), "land-audit.yml"), null, "main only");
  assert.equal(await verifyWorkflowTokenFor(await token("land-audit.yml", { repository_id: 1 }), "land-audit.yml"), null, "this repository only");
  assert.equal(await verifyWorkflowTokenFor(audit, "../x"), null);
});
