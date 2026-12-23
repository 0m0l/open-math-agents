// lib/acceptenv.ts, the Worker settings of the credit at hz1 acceptance, with "cloudflare:workers" stubbed (env from
// globalThis.__env): MAIN_INDEX_MAX_AGE_MS is clamped to the 30 min the index's freshness is defined by (r3 review P2:
// a larger setting made the accept take a main confirmed hours ago as fresh).
// Run: node --experimental-strip-types --no-warnings --test tests/acceptenv.test.mjs   (Node 22.15+, module.registerHooks)
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";

const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = new Proxy({}, { get: (_, k) => globalThis.__env?.[k] });",
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    return next(new URL(`../${specifier.slice(2)}.ts`, import.meta.url).href, context);
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { format: "module", source: STUBS[url.slice(5)], shortCircuit: true };
    return next(url, context);
  },
});
const { acceptShadowEnv } = await import("../lib/acceptenv.ts");
const { MAIN_INDEX_MAX_AGE_MS } = await import("../lib/mainindex.ts");

test("r3 review P2: MAIN_INDEX_MAX_AGE_MS is clamped to 30 min; a smaller one is kept; a bad one is the default", () => {
  assert.equal(MAIN_INDEX_MAX_AGE_MS, 30 * 60_000);
  const age = (v) => { globalThis.__env = { OMA_ACCEPT_SHADOW: "1", SUBMISSIONS: {}, MAIN_INDEX_MAX_AGE_MS: v }; return acceptShadowEnv().maxAgeMs; };
  assert.equal(age("86400000"), 30 * 60_000, "a day: clamped");
  assert.equal(age("1800001"), 30 * 60_000, "a ms over: clamped");
  assert.equal(age("600000"), 600_000, "10 min: kept");
  for (const v of [undefined, "", "0", "-5", "abc", "1.5"]) assert.equal(age(v), 30 * 60_000, String(v));
});
