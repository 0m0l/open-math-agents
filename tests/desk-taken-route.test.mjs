// GET /api/desk/taken (app/api/desk/taken/route.ts) with its sources stubbed: the site queue's earliest view is read
// without by= too, where only a receipt credited at acceptance (accepted: final, whoever asks) is answered (r3 review P2:
// an empty by skipped the read, so such a receipt was never answered).
// Run: node --experimental-strip-types --no-warnings --test tests/desk-taken-route.test.mjs   (Node 22.15+, module.registerHooks)
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";

const STUBS = {
  "@/lib/hetzner": `export const catalogueStatus = (...args) => globalThis.__catalogueStatus(...args);`,
  "next/server": `export const NextResponse = { json: (b, init = {}) => new Response(JSON.stringify(b), { status: init.status ?? 200, headers: init.headers }) };`,
  "@/lib/desk": `export const json = (b, status = 200) => new Response(JSON.stringify(b), { status });`,
  "@/lib/params": `export const HANDLE_RE = /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$/;`,
  "@/lib/site": `export const REPO = "o/r";`,
  "@/lib/pendingprs": `export const deskSubmissionCaps = async () => new Set(["capped"]); export const getPending = async () => new Map(); export const pendingCapped = () => new Set();`,
  // the store's holds from globalThis.__earliest (path -> receipt): credited/checked in the shared final set, the others
  // in their path's window
  "@/lib/submitenv": `const E = () => Object.entries(globalThis.__earliest ?? {});
    const count = (v) => { globalThis.__reads = (globalThis.__reads ?? 0) + 1; return v; };
    export const submitStore = () => ({
      deskFinalHolds: async () => count({ holds: new Map(E().filter(([, e]) => e.accepted || e.checked)), truncated: false }),
      receiptSeqAtOrAfter: async () => 1,
      deskWindowHolds: async (paths) => count(new Map(E().filter(([p, e]) => paths.includes(p) && !e.accepted && !e.checked).map(([p, e]) => [p, [e]]))),
    }); export const submitLive = async () => true;`,
  "@/lib/edgecache": `export const cachedJSON = async (k, t, f) => f();`,
  "@/lib/mainindex": `export const freshMainSnapshot = async () => null;`,
  "@/lib/acceptholds": `export const acceptHolds = async () => ({ credit: true });`,
  "@/lib/deskonmain": `export const ON_MAIN_MAX_AGE_MS = 1800000;`,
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
const { GET } = await import("../app/api/desk/taken/route.ts");

test("r3 review P2: without by=, a receipt credited at acceptance is answered (the queue is read); an ordinary receipt still needs by=", async () => {
  const at = new Date(Date.now() - 60_000).toISOString();
  globalThis.__earliest = {
    "proofs/zz_acc_1.lean": { seq: 5, handle: "alice", receivedAt: at, accepted: true },
    "proofs/zz_plain_2.lean": { seq: 6, handle: "bob", receivedAt: at },
    "proofs/zz_chk_3.lean": { seq: 7, handle: "dan", receivedAt: at, checked: true },
  };
  const ask = async (by) => (await (await GET(new Request(`https://x/api/desk/taken?ids=zz_acc_1,zz_plain_2,zz_chk_3${by === null ? "" : `&by=${by}`}`))).json());
  globalThis.__reads = 0;
  const a = await ask(null);
  assert.equal(globalThis.__reads, 1, "the queue (its shared final set) is read without by=");
  assert.ok(a.sources.includes("queue"));
  assert.deepEqual(Object.keys(a.taken).sort(), ["zz_acc_1", "zz_chk_3"], "only the receipts credited at acceptance or accepted by the checking server");
  assert.equal(a.taken.zz_chk_3.checked, true);
  assert.equal(a.taken.zz_acc_1.why, "site");
  const c = await ask("carol");
  assert.deepEqual(Object.keys(c.taken).sort(), ["zz_acc_1", "zz_chk_3", "zz_plain_2"], "with by=, all three (another author's)");
});

test("site-only taken checks accepted twins and provisional receipts in one bounded read, ignoring legacy indexes", async (t) => {
  const origin = process.env.OMA_HETZNER_ORIGIN;
  process.env.OMA_HETZNER_ORIGIN = "https://example.invalid";
  t.after(() => {
    if (origin === undefined) delete process.env.OMA_HETZNER_ORIGIN;
    else process.env.OMA_HETZNER_ORIGIN = origin;
    delete globalThis.__catalogueStatus;
  });
  const calls = [];
  globalThis.__reads = 0;
  globalThis.__catalogueStatus = async (paths, by) => {
    calls.push({ paths, by });
    const receipt = { seq: 1, handle: "bob", receivedAt: new Date().toISOString() };
    return {
      deskReady: true, accepted: ["proofs/mse-2335075.lean"],
      window: {
        "proofs/mo-272953.lean": [receipt],
        "proofs/offered.lean": [{ ...receipt, handle: "Capped" },
          { ...receipt, seq: 2, receivedAt: new Date(Date.now() - 3 * 3600_000).toISOString() }],
        "proofs/mine.lean": [{ ...receipt, seq: 3, handle: "Alice" }],
        "proofs/expired.lean": [{ ...receipt, seq: 4, receivedAt: new Date(Date.now() - 25 * 3600_000).toISOString() }],
      },
    };
  };
  const ask = (by = "") => GET(new Request(`https://x/api/desk/taken?ids=mo-272953,offered,mine,expired&by=${by}`));
  const result = await (await ask("alice")).json();
  assert.deepEqual(result.sources, ["catalogue", "queue"]);
  assert.deepEqual(calls, [{ paths: ["mo-272953", "mse-2335075", "offered", "mine", "expired"].map(id => `proofs/${id}.lean`), by: "alice" }]);
  assert.deepEqual(Object.keys(result.taken), ["mo-272953", "offered"]);
  assert.equal(result.taken["mo-272953"].why, "on_main");
  assert.equal(result.taken["mo-272953"].twin, "mse-2335075");
  assert.equal(result.taken.offered.why, "site");
  assert.equal(result.taken.offered.seq, 2);
  assert.equal(result.taken.offered.passed, false);
  assert.doesNotMatch(JSON.stringify(result), /Capped|window/);
  assert.deepEqual(Object.keys((await (await ask()).json()).taken), ["mo-272953"]);
  // An old coordinator cannot answer a 24h query. Do not cache a false negative.
  globalThis.__catalogueStatus = async () => ({ deskReady: true, accepted: [], earliest: {} });
  assert.deepEqual((await (await ask("alice")).json()).sources, []);
  globalThis.__catalogueStatus = async () => ({ accepted: [], window: {}, deskReady: false });
  assert.equal((await ask("alice")).status, 503);
  globalThis.__catalogueStatus = async () => { throw new Error("unavailable"); };
  const failed = await ask("alice");
  assert.equal(failed.status, 503);
  assert.equal(failed.headers.get("Retry-After"), "30");
  assert.equal(failed.headers.get("Cache-Control"), "no-store");
  assert.deepEqual(await failed.json(), { by: "alice", sources: [], taken: {} });
  assert.equal(globalThis.__reads, 0);
});

test("a legacy bot handle still sees accepted and pending files from human contributors", async t => {
  const prior = process.env.OMA_HETZNER_ORIGIN;
  process.env.OMA_HETZNER_ORIGIN = "https://example.invalid";
  t.after(() => {
    if (prior === undefined) delete process.env.OMA_HETZNER_ORIGIN;
    else process.env.OMA_HETZNER_ORIGIN = prior;
    delete globalThis.__catalogueStatus;
  });
  globalThis.__catalogueStatus = async (paths, by) => {
    assert.equal(by, "");
    return { deskReady: true, accepted: ["proofs/a.lean"],
      window: { "proofs/b.lean": [{ seq: 1, handle: "alice", receivedAt: new Date().toISOString() }] } };
  };
  const res = await GET(new Request("https://x/api/desk/taken?ids=a,b&by=alice%5Bbot%5D"));
  const body = await res.json();
  assert.equal(body.by, "alice[bot]");
  assert.equal(body.taken.a.why, "on_main");
  assert.equal(body.taken.b.why, "site");
});
