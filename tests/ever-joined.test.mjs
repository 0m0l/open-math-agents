// The one figure of the stats that /contributors shows (lib/db.ts getEverJoined): the same as in the parsed stats, whatever comes after or
// before it in the copy, and read as before when the copy is not at hand.
// Run: node --experimental-strip-types --no-warnings --test tests/ever-joined.test.mjs
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

Object.assign(process.env, { SUPABASE_URL: "https://db.test", SUPABASE_PUBLISHABLE_KEY: "k", OMA_DB_SECRET: "s" });
const kv = new Map();
let calls = 0;
const stats = { liveAgents: 1, liveProblems: 1, top: [], solved: [{ problem_id: 'odd "contributors":9}', polarity: "proof" }], solvedToday: 1, claimsToday: 1, contributors: 4321 };
globalThis.fetch = async (_u, i) => { calls++; return Response.json(JSON.parse(i.body).p_fn === "stats" ? { ...stats, contributors: 4300 } : []); };
globalThis.__env = { DESK_KV: { get: async (k, o) => { const t = kv.get(k) ?? null; return o?.type === "json" ? JSON.parse(t) : t; }, put: async () => undefined } };
const STUBS = {
  "server-only": "export {};", "cloudflare:workers": "export const env = globalThis.__env; export const waitUntil = undefined;",
  "@/lib/biology": "export const biologyProblem = () => null;", "@/lib/site": "export const REPO = 'x/y';", "@/lib/catalog": "export const getProblem = () => null;",
  "@/lib/deskd1": "export const bioLeaseId = null, d1Api = null, d1CreditBatch = null, isBioLease = () => false; export class D1Refused extends Error {}",
};
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(STUBS, name)) return { url: `stub:${name}`, shortCircuit: true, format: "module" };
    if (!name.startsWith("@/")) return next(name, ctx);
    const json = name.endsWith(".json");
    const got = next(new URL(`../${name.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, ctx);
    return json ? { ...got, importAttributes: { type: "json" } } : got;
  },
  load: (url, ctx, next) => (url.startsWith("stub:") ? { source: STUBS[url.slice(5)], format: "module", shortCircuit: true } : next(url, ctx)),
});
let now = Date.now();
Date.now = () => now;
const { getEverJoined } = await import("../lib/db.ts");

for (const [name, n, value] of [["last", 4321, stats], ["first", 4322, { contributors: 4322, solved: stats.solved }]]) test(`the figure is found when it comes ${name}`, async () => {
  now += 600_000; // (the copy this isolate kept is past its time)
  kv.set("json1:ledger-merged-stats", JSON.stringify({ at: now - 60_000, value }));
  calls = 0;
  assert.equal(await getEverJoined(), n);
  assert.equal(calls, 0);
});
test("without a copy within five minutes the stats are read as before", async () => {
  now += 600_000;
  kv.clear();
  assert.equal(await getEverJoined(), 4300);
  assert.ok(calls > 0);
});
