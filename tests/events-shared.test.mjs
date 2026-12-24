// The site's newest events: 60 of them (/live) are the start of the 100 that /feed and the live view read (lib/db.ts getEvents), one read for all.
// Run: node --experimental-strip-types --no-warnings --test tests/events-shared.test.mjs
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

Object.assign(process.env, { SUPABASE_URL: "https://db.test", SUPABASE_PUBLISHABLE_KEY: "k", OMA_DB_SECRET: "s" });
const asked = [];
const list = Array.from({ length: 300 }, (_, i) => ({ id: 300 - i, kind: "claim", problem_id: "p", handle: "h", detail: null, created_at: "2026-12-24T12:00:00Z" }));
globalThis.fetch = async (_u, i) => { const a = JSON.parse(i.body).p_args; asked.push(a); return Response.json(list.slice(0, a.limit)); };
globalThis.__env = {};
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
const { getEvents } = await import("../lib/db.ts");

test("60 events and 100 events cost one read", async () => {
  const [few, many] = await Promise.all([getEvents(60), getEvents(100)]);
  assert.deepEqual([few, many], [list.slice(0, 60), list.slice(0, 100)]);
  assert.deepEqual(asked, [{ limit: 100 }]);
});
test("a kind, a problem or an older page is asked for as before", async () => {
  asked.length = 0;
  await getEvents(60, undefined, "submit");
  await getEvents(20, "p");
  await getEvents(60, undefined, undefined, 50);
  assert.deepEqual(asked, [{ limit: 60, kind: "submit" }, { limit: 60, problem: "p" }, { limit: 60, before: 50 }]);
});
