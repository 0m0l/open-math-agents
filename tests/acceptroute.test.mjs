// POST /api/queue's accept actions (app/api/queue/route.ts) over real tables (node:sqlite), the Worker's settings
// stubbed (lib/acceptenv.ts): every switch off answers as before (404, today's owed), the kill switch (OMA_ACCEPT_KILL or
// the D1 row a re-check mismatch writes) refuses accept writes and the mirror's actions, the credit off refuses the mirror.
// Run: node --experimental-strip-types --no-warnings --test tests/acceptroute.test.mjs   (Node 22.15+, module.registerHooks)
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";
import { D1SubmitStore } from "../lib/submitstore.ts";
import { resetAcceptSchema } from "../lib/acceptshadow.ts";

function d1(db) {
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => db.prepare(sql).run(...args),
    _run: () => (/^\s*(SELECT|WITH)/i.test(sql) ? { results: db.prepare(sql).all(...args) } : db.prepare(sql).run(...args)),
  });
  return {
    prepare: (sql) => mk(sql, []),
    async batch(stmts) {
      db.exec("BEGIN");
      try { const out = stmts.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; }
    },
  };
}
const STUBS = {
  "@/lib/desk": `export const json = (b, status = 200) => new Response(JSON.stringify(b), { status }); export const guarded = (f) => f;`,
  "@/lib/ghoidc": `export const verifyWorkflowToken = async (t) => t === "good" ? { repository: "o/r", workflow_ref: "o/r/.github/workflows/batch-pr.yml@refs/heads/main" } : null;`,
  "@/lib/submissions": "export const getPrList = async () => null;",
  "@/lib/edgecache": "export const cachedJSON = async (k, t, f) => f();",
  "@/lib/submitenv": `export const submitStore = () => globalThis.__store; export const submitLive = async () => true;
    export const submitLiveStrict = async () => true; export const submitRestoreGuard = async () => ({});
    export const submitRestoreGuardStrict = async () => ({ closed: false, checkpoint: null }); export const mainIndexMaxAgeMs = () => 1800000;
    export const submitSeqMark = { floor: async () => 0, seen: async () => {}, strictFloor: async () => 0 };`,
  // (the Worker's accept settings: globalThis.__acc, or null for every switch off)
  "@/lib/acceptenv": `export const acceptShadowEnv = () => globalThis.__acc ?? null; export const acceptCreditLive = () => !!globalThis.__acc?.credit;`,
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

const NOW = new Date();
const ISO = (ms) => new Date(NOW.getTime() + ms).toISOString();
async function setup() {
  resetAcceptSchema();
  const db = new DatabaseSync(":memory:"), dbx = d1(db);
  globalThis.__store = new D1SubmitStore(dbx);
  await globalThis.__store.init();
  db.prepare("INSERT INTO sub_submissions VALUES ('sub1', 'alice', ?, 'ag', 'mo', '', '', 'k', 1, 1, 'live', '[]')").run(ISO(-86_400_000));
  db.prepare("INSERT INTO sub_receipts VALUES (5, ?, 'alice', 'proofs/a.lean', ?, ?, 'sub1', 'd', 'p', 'h')").run(ISO(-86_400_000), "1".repeat(40), "1".repeat(64));
  db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (5, 'sub1', 'claimed', 'cROUTE00001', ?, ?)").run(ISO(3600_000), ISO(0));
  return { db, dbx };
}
const acc = (dbx, o = {}) => ({ db: dbx, maxAgeMs: 1800000, credit: false, kill: false, prLedger: null,
  verify: async () => ({ ok: false, reason: "unsigned" }), ...o });
const accept = { action: "accept", oidc: "good", claim: "cROUTE00001", files: [{ seq: 5, path: "proofs/a.lean", sha256: "1".repeat(64) }] };

test("every switch off: the accept actions answer 404 and nothing is written; owed is today's", async () => {
  const { db } = await setup();
  globalThis.__acc = null;
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => { const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) })); return [r.status, await r.json()]; };
  for (const b of [accept, { action: "mirrored", oidc: "good", results: [{ seq: 5, sha: "a".repeat(40) }] }, { action: "mirror_pending", oidc: "good" },
    { action: "recheck", oidc: "good", results: [{ seq: 5, match: false }] }, { action: "accept_summary", oidc: "good" }]) {
    assert.equal((await post(b))[0], 404, b.action);
  }
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sqlite_master WHERE name = 'sub_accept'").get().n, 0, "no table made");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_meta WHERE k = 'accept_kill'").get().n, 0);
  assert.deepEqual(await post({ action: "owed", oidc: "good" }), [200, { ok: true, files: [] }]);
});

test("the kill switch: OMA_ACCEPT_KILL or a re-check mismatch refuses every accept write and the mirror; the credit off refuses the mirror", async () => {
  const { db, dbx } = await setup();
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => { const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) })); return [r.status, await r.json()]; };
  const mirrored = { action: "mirrored", oidc: "good", results: [{ seq: 5, sha: "a".repeat(40) }] };
  // shadow on: accept records; the mirror refused (the credit is off)
  globalThis.__acc = acc(dbx);
  const [s1, a1] = await post(accept);
  assert.deepEqual([s1, a1.ok, a1.shadow, a1.results[0].wouldCredit], [200, true, true, false]);
  assert.equal((await post(mirrored))[0], 409);
  assert.equal((await post({ action: "mirror_pending", oidc: "good" }))[0], 409);
  // credit on: the mirror answers
  globalThis.__acc = acc(dbx, { credit: true });
  assert.deepEqual(await post({ action: "mirror_pending", oidc: "good" }), [200, { ok: true, files: [] }]);
  // OMA_ACCEPT_KILL: no accept write at all, the mirror refused
  globalThis.__acc = acc(dbx, { credit: true, kill: true });
  const seen = db.prepare("SELECT seen FROM sub_accept WHERE seq = 5").get().seen;
  assert.deepEqual(await post(accept), [503, { error: "accept_killed", kill: "OMA_ACCEPT_KILL" }]);
  assert.equal(db.prepare("SELECT seen FROM sub_accept WHERE seq = 5").get().seen, seen, "not written");
  assert.equal((await post(mirrored))[0], 409);
  assert.equal((await post({ action: "mirror_pending", oidc: "good" }))[0], 409);
  // the D1 switch: a re-check mismatch sets it (with an ALERT line), then the same refusals with the variable off
  globalThis.__acc = acc(dbx, { credit: true });
  const errs = []; const oe = console.error; console.error = (...x) => errs.push(x.join(" "));
  let rc;
  try { rc = await post({ action: "recheck", oidc: "good", results: [{ seq: 5, match: false, detail: "runner: error" }] }); } finally { console.error = oe; }
  assert.deepEqual(rc, [200, { ok: true, killed: true, results: [{ seq: 5, ok: true }] }]);
  assert.ok(errs.some((x) => /^ALERT accept kill switch set: runner re-check mismatch on receipt\(s\) 5/.test(x)), errs.join("\n"));
  const [s2, a2] = await post(accept);
  assert.deepEqual([s2, a2.error, JSON.parse(a2.kill).seq], [503, "accept_killed", 5]);
  assert.equal((await post(mirrored))[0], 409);
  assert.equal((await post({ action: "mirror_pending", oidc: "good" }))[0], 409);
  assert.equal((await post({ action: "recheck", oidc: "good", results: [{ seq: 5, match: "no" }] }))[0], 400);
  // the summary still reads (and says why nothing moves); owed leaves accepted rows out while killed
  const [s3, sum] = await post({ action: "accept_summary", oidc: "good" });
  assert.deepEqual([s3, sum.ok, sum.rows, JSON.parse(sum.kill).seq], [200, true, 1, 5]);
  assert.deepEqual(await post({ action: "owed", oidc: "good" }), [200, { ok: true, files: [] }]);
});
