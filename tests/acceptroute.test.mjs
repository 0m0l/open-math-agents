// POST /api/queue's accept actions (app/api/queue/route.ts) over real tables (node:sqlite), the Worker's settings
// stubbed (lib/acceptenv.ts): every switch off answers as before (404, today's owed), the kill switch (OMA_ACCEPT_KILL or
// the D1 row a re-check mismatch writes) refuses accept writes and the mirror's actions, the credit off refuses the mirror.
// Run: node --experimental-strip-types --no-warnings --test tests/acceptroute.test.mjs   (Node 22.15+, module.registerHooks)
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";
import { readFileSync } from "node:fs";
import { D1SubmitStore } from "../lib/submitstore.ts";
import { ACCEPT_SCHEMA, resetAcceptSchema, resetAcceptUnmirrored, ACCEPT_CREDIT_ARM_MS } from "../lib/acceptshadow.ts";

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
  // (as lib/ghoidc.ts: a token's workflow taken only when the caller's allowed list names it; default the three
  // trusted workflows. "good": the lanes' batch-pr.yml; "ingest": the PR ingester's pr-ingest.yml)
  "@/lib/ghoidc": `export const PR_INGEST_FILE = "pr-ingest.yml";
    export const verifyWorkflowToken = async (t, allowed = ["verdict.yml", "backlog.yml", "batch-pr.yml"]) => {
      globalThis.__allowed = [...(globalThis.__allowed ?? []), allowed];
      const w = { good: "batch-pr.yml", ingest: "pr-ingest.yml", merger: "backlog.yml" }[t];
      return w && allowed.includes(w) ? { repository: "o/r", workflow_ref: "o/r/.github/workflows/" + w + "@refs/heads/main" } : null;
    };`,
  "@/lib/submissions": "export const getPrList = async () => null;",
  "@/lib/edgecache": "export const cachedJSON = async (k, t, f) => f();",
  "@/lib/submitenv": `export const submitStore = () => globalThis.__store; export const submitLive = async () => true;
    export const submitLiveStrict = async () => true; export const submitRestoreGuard = async () => ({});
    export const submitRestoreGuardStrict = async () => ({ closed: false, checkpoint: null }); export const mainIndexMaxAgeMs = () => 1800000;
    export const submitSeqMark = { floor: async () => 0, seen: async () => {}, strictFloor: async () => 0 };`,
  // (the Worker's accept settings: globalThis.__acc, or null for every switch off)
  // (acceptHoldsEnv: the binding and the two switches whatever OMA_ACCEPT_SHADOW says: globalThis.__hold, else from __acc)
  "@/lib/acceptenv": `export const acceptShadowEnv = () => globalThis.__acc ?? null; export const acceptCreditLive = () => !!globalThis.__acc?.credit;
    export const acceptHoldsEnv = () => globalThis.__hold ?? (globalThis.__acc ? { db: globalThis.__acc.db, credit: !!globalThis.__acc.credit, kill: !!globalThis.__acc.kill } : null);`,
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
  resetAcceptSchema(); resetAcceptUnmirrored(); globalThis.__hold = undefined;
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
  for (const b of [accept, { action: "recheck", oidc: "good", results: [{ seq: 5, match: false }] }, { action: "accept_summary", oidc: "good" },
    { action: "pr_ledger_put", oidc: "good", through_at: ISO(0), rows: [] }]) {
    assert.equal((await post(b))[0], 404, b.action);
  }
  // (the mirror's actions: the credit is off, the tool's own refusal)
  for (const b of [{ action: "mirrored", oidc: "good", seqs: [5], mirror_sha: "a".repeat(40) }, { action: "mirror_pending", oidc: "good", limit: 10 }]) {
    assert.deepEqual(await post(b), [409, { error: "accept_credit_off" }], b.action);
  }
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sqlite_master WHERE name = 'sub_accept'").get().n, 0, "no table made");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_meta WHERE k = 'accept_kill'").get().n, 0);
  assert.deepEqual(await post({ action: "owed", oidc: "good" }), [200, { ok: true, files: [] }]);
});

test("the kill switch: OMA_ACCEPT_KILL or a re-check mismatch refuses every accept write and the mirror; the credit off refuses the mirror", async () => {
  const { db, dbx } = await setup();
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => { const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) })); return [r.status, await r.json()]; };
  const mirrored = { action: "mirrored", oidc: "good", seqs: [5], mirror_sha: "a".repeat(40), already: false, lagSeconds: { min: 1, median: 2, max: 3, n: 1 } };
  const pending = { action: "mirror_pending", oidc: "good", limit: 200 };
  // shadow on: accept records; the mirror refused (the credit is off)
  globalThis.__acc = acc(dbx);
  const [s1, a1] = await post(accept);
  assert.deepEqual([s1, a1.ok, a1.shadow, a1.results[0].wouldCredit], [200, true, true, false]);
  assert.deepEqual(await post(mirrored), [409, { error: "accept_credit_off" }]);
  assert.deepEqual(await post(pending), [409, { error: "accept_credit_off" }]);
  // credit on: the mirror answers (nothing pending; a report of a row not pending changes nothing)
  globalThis.__acc = acc(dbx, { credit: true });
  assert.deepEqual(await post(pending), [200, { ok: true, more: false, files: [] }]);
  assert.deepEqual(await post({ ...pending, after: 3 }), [200, { ok: true, more: false, files: [] }]);
  assert.equal((await post({ ...pending, after: -1 }))[0], 400);
  assert.deepEqual(await post(mirrored), [200, { ok: true, updated: 0 }]);
  assert.equal((await post({ ...mirrored, mirror_sha: "x" }))[0], 400);
  assert.equal((await post({ ...mirrored, seqs: [] }))[0], 400);
  // OMA_ACCEPT_KILL: no accept write at all, the mirror refused
  globalThis.__acc = acc(dbx, { credit: true, kill: true });
  const seen = db.prepare("SELECT seen FROM sub_accept WHERE seq = 5").get().seen;
  assert.deepEqual(await post(accept), [503, { error: "accept_killed", kill: "OMA_ACCEPT_KILL" }]);
  assert.equal(db.prepare("SELECT seen FROM sub_accept WHERE seq = 5").get().seen, seen, "not written");
  assert.deepEqual(await post(mirrored), [409, { error: "accept_killed" }]);
  assert.deepEqual(await post(pending), [409, { error: "accept_killed" }]);
  // the D1 switch: a re-check mismatch sets it (with an ALERT line), then the same refusals with the variable off
  globalThis.__acc = acc(dbx, { credit: true });
  const errs = []; const oe = console.error; console.error = (...x) => errs.push(x.join(" "));
  let rc;
  try { rc = await post({ action: "recheck", oidc: "good", results: [{ seq: 5, match: false, detail: "runner: error" }] }); } finally { console.error = oe; }
  assert.deepEqual(rc, [200, { ok: true, killed: true, results: [{ seq: 5, ok: true }] }]);
  assert.ok(errs.some((x) => /^ALERT accept kill switch set: runner re-check mismatch on receipt\(s\) 5/.test(x)), errs.join("\n"));
  const [s2, a2] = await post(accept);
  assert.deepEqual([s2, a2.error, JSON.parse(a2.kill).seq], [503, "accept_killed", 5]);
  assert.deepEqual(await post(mirrored), [409, { error: "accept_killed" }]);
  assert.deepEqual(await post(pending), [409, { error: "accept_killed" }]);
  assert.equal((await post({ action: "recheck", oidc: "good", results: [{ seq: 5, match: "no" }] }))[0], 400);
  // the summary still reads (and says why nothing moves); owed leaves accepted rows out while killed
  const [s3, sum] = await post({ action: "accept_summary", oidc: "good" });
  assert.deepEqual([s3, sum.ok, sum.rows, JSON.parse(sum.kill).seq], [200, true, 1, 5]);
  assert.deepEqual(await post({ action: "owed", oidc: "good" }), [200, { ok: true, files: [] }]);
});

test("the live-reserve review P1 3: accept_kill sets the SHARED hold (the kill switch's D1 row) whatever the accept switches; every accepting lane then holds; an earlier record kept", async () => {
  const { db, dbx } = await setup();
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => { const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) })); return [r.status, await r.json()]; };
  const kill = { action: "accept_kill", oidc: "good", why: "recheck outbox lost: mismatches the site has not taken (seqs: 71 72)", run: "500-2-3", seqs: [71, 72] };
  // (no token, or not the lanes' workflow: 401, nothing written)
  assert.equal((await post({ ...kill, oidc: "merger" }))[0], 401);
  assert.equal((await post({ ...kill, oidc: undefined }))[0], 401);
  // (bad shapes: 400, nothing written)
  globalThis.__acc = null; globalThis.__hold = { db: dbx, credit: false, kill: false };
  for (const b of [{ ...kill, why: "" }, { ...kill, why: 3 }, { ...kill, seqs: [0] }, { ...kill, seqs: "71" }, { ...kill, seqs: Array.from({ length: 201 }, (_, i) => i + 1) }]) {
    assert.equal((await post(b))[0], 400, JSON.stringify(b).slice(0, 80));
  }
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_meta WHERE k = 'accept_kill'").get().n, 0);
  // every accept switch off, the binding there: set (the ALERT logged)
  const errs = []; const oe = console.error; console.error = (...x) => errs.push(x.join(" "));
  let rc; try { rc = await post(kill); } finally { console.error = oe; }
  assert.equal(rc[0], 200); assert.equal(rc[1].killed, true);
  assert.deepEqual(JSON.parse(rc[1].kill), { at: JSON.parse(rc[1].kill).at, why: kill.why, run: "500-2-3", seqs: [71, 72] });
  assert.ok(errs.some((x) => /^ALERT accept kill switch set: recheck outbox lost/.test(x)), errs.join("\n"));
  // then every accepting lane holds: the accept (shadow or credit), the mirror, owed's accepted rows
  globalThis.__hold = undefined; globalThis.__acc = acc(dbx, { credit: true });
  const [s1, a1] = await post(accept);
  assert.deepEqual([s1, a1.error, JSON.parse(a1.kill).why], [503, "accept_killed", kill.why]);
  assert.deepEqual(await post({ action: "mirror_pending", oidc: "good", limit: 10 }), [409, { error: "accept_killed" }]);
  assert.deepEqual(await post({ action: "owed", oidc: "good" }), [200, { ok: true, files: [] }]);
  // a second call keeps the first record (never overwritten)
  const [s2, a2] = await post({ ...kill, why: "another", seqs: [] });
  assert.deepEqual([s2, a2.killed, JSON.parse(a2.kill).why], [200, true, kill.why]);
  // without the binding: 404, so the runner knows the hold is NOT set
  globalThis.__acc = null; globalThis.__hold = null;
  const { db: db2 } = await setup(); globalThis.__acc = null; globalThis.__hold = null;
  assert.deepEqual(await post(kill), [404, { error: "accept_shadow_disabled" }]);
  assert.equal(db2.prepare("SELECT COUNT(*) AS n FROM sub_meta WHERE k = 'accept_kill'").get().n, 0);
});

test("pr_ledger_put (Julian's contract 9, pr-ingest r9; contract 11's shape, r12; answered as contract 12, r14): OIDC only; the probe; invalidate; 409 seed_required, gen_in_flight, stale_gen, out_of_order, base_gen; 400 shapes and unknown fields; a seed in chunks, then a delta; doneGen, mainSha", async () => {
  const { db, dbx } = await setup();
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => { const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) })); return [r.status, await r.json()]; };
  globalThis.__acc = acc(dbx);
  const rows = [{ path: "proofs/a.lean", filing_at: ISO(-7200_000), pr: 12, merged: false, blob: null }];
  // (r5: every chunk carries the invalidation epoch its sender read; EP, the site's, 1 after the invalidate below)
  let EP = 0;
  // (contract 11: a seed's base_gen is the doneGen it replaces, SB, the site's when the test sends it; a seed's final
  // chunk carries from_at, every other chunk from_at null)
  let SB = 0;
  const ch = (gen, part, parts, seed, base_gen = null, through_at = ISO(-60_000)) => ({ action: "pr_ledger_put", oidc: "good", gen, part, parts, seed,
    base_gen: seed && base_gen === null ? SB : base_gen, final: part === parts - 1, through_at: part === parts - 1 ? through_at : null,
    from_at: seed && part === parts - 1 ? ISO(-3 * 3600_000) : null, rows, epoch: EP, contract: 12 });
  for (const oidc of [undefined, "bad"]) assert.deepEqual(await post({ ...ch(1, 0, 1, true), oidc }), [401, { error: "unauthorized" }]);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sqlite_master WHERE name LIKE 'pr_ledger_%'").get().n, 0, "nothing written");
  const probe = { action: "pr_ledger_put", oidc: "good", probe: true };
  // (a29ee11 answered Julian's first probe 400: the probe as the r9 sender sends it, envelope and all)
  assert.deepEqual(await post(probe), [200, { ok: true, contract: 12, applied: 0, throughAt: null, seeded: false, gen: 0, doneGen: 0, mainSha: null, epoch: 0 }]);
  assert.equal((await post({ action: "pr_ledger_put", oidc: "good", invalidate: true, reason: "catch-up-unproven" }))[0], 400, "an invalidate without contract (r12/r13's)");
  assert.deepEqual(await post({ action: "pr_ledger_put", oidc: "good", invalidate: true, reason: "catch-up-unproven", contract: 12 }),
    [200, { ok: true, contract: 12, applied: 0, throughAt: null, seeded: false, gen: 0, doneGen: 0, mainSha: null, epoch: 1 }]);
  assert.deepEqual(await post(ch(5, 0, 1, true)), [409, { error: "stale_epoch" }], "a seed prepared before the invalidate");
  EP = 1;
  assert.equal((await post((({ epoch, ...x }) => x)(ch(5, 0, 1, true))))[0], 400, "a chunk without epoch");
  assert.equal((await post({ action: "pr_ledger_put", oidc: "good", invalidate: true }))[0], 400, "invalidate without its reason");
  assert.equal((await post({ ...probe, rows: [] }))[0], 400, "the probe alone");
  assert.equal((await post({ action: "pr_ledger_put", oidc: "good", through_at: "2000-01-01T00:00:00.000Z", final: false, rows: [] }))[0], 400, "r7's probe");
  assert.deepEqual(await post(ch(5, 0, 1, false, 0)), [409, { error: "seed_required" }]);
  assert.equal((await post({ ...ch(5, 0, 2, true), final: true }))[0], 400, "final on a part that is not the last");
  assert.equal((await post({ ...ch(5, 1, 2, true), final: false }))[0], 400, "the last part not final");
  assert.equal((await post({ ...ch(5, 0, 2, true), through_at: ISO(-60_000) }))[0], 400, "through_at on a non-final chunk");
  assert.equal((await post({ ...ch(5, 0, 1, true), extra: 1 }))[0], 400, "an unknown field");
  assert.equal((await post({ ...ch(5, 0, 1, true), base_gen: null }))[0], 400, "base_gen null on a seed (contract 10's)");
  assert.equal((await post((({ from_at, ...x }) => x)(ch(5, 0, 1, true))))[0], 400, "a chunk without from_at (contract 10's)");
  assert.equal((await post((({ contract, ...x }) => x)(ch(5, 0, 1, true))))[0], 400, "a chunk without contract (contract 11's)");
  assert.equal((await post({ ...ch(5, 0, 1, true), contract: 11 }))[0], 400, "a chunk with contract 11");
  assert.deepEqual(await post(ch(5, 0, 1, true, 4)), [409, { error: "base_gen" }], "a seed on another base than doneGen (contract 11)");
  assert.deepEqual(await post(ch(5, 0, 2, true)), [200, { ok: true, contract: 12, applied: 1, throughAt: null, seeded: false, gen: 5, doneGen: 0, mainSha: null, epoch: 1 }]);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_rows").get().n, 0, "staged until the final chunk");
  assert.deepEqual(await post(ch(5, 0, 2, true)), [409, { error: "stale_gen" }]);
  assert.deepEqual(await post(ch(4, 0, 1, true)), [409, { error: "stale_gen" }]);
  assert.deepEqual(await post(ch(5, 1, 2, false, 0)), [409, { error: "out_of_order" }]);
  assert.deepEqual(await post(ch(6, 0, 1, false, 0)), [409, { error: "seed_required" }], "a delta before any complete seed");
  assert.deepEqual(await post(ch(5, 1, 2, true)), [200, { ok: true, contract: 12, applied: 1, throughAt: ISO(-60_000), seeded: true, gen: 5, doneGen: 5, mainSha: null, epoch: 1 }]);
  assert.deepEqual(await post(ch(5, 1, 2, true)), [409, { error: "out_of_order" }], "a replayed chunk");
  assert.deepEqual(await post(ch(6, 0, 1, false, 4)), [409, { error: "base_gen" }]);
  assert.deepEqual(await post(ch(6, 0, 1, false, 5, ISO(-30_000))), [200, { ok: true, contract: 12, applied: 1, throughAt: ISO(-30_000), seeded: true, gen: 6, doneGen: 6, mainSha: null, epoch: 1 }]);
  SB = 6;
  assert.deepEqual({ ...db.prepare("SELECT path, filing_at, pr, merged, blob, gen FROM pr_ledger_c9_rows").get() }, { path: "proofs/a.lean", filing_at: ISO(-7200_000), pr: 12, merged: 0, blob: null, gen: 6 });
  assert.equal((await post({ ...ch(7, 0, 1, false, 6), rows: [{ path: "proofs/a.lean", filing_at: "soon", pr: 1, merged: false, blob: null }] }))[0], 400);
  assert.equal((await post({ ...ch(7, 0, 1, false, 6), rows: [{ path: "proofs/a.lean", filing_at: ISO(-7200_000), pr: 12 }] }))[0], 400, "a row without merged and blob (r8's)");
  // a delta while a seed is in flight: gen_in_flight (contract 9)
  assert.equal((await post(ch(7, 0, 2, true)))[0], 200);
  assert.deepEqual(await post(ch(8, 0, 1, false, 6)), [409, { error: "gen_in_flight" }]);
  // a merged row with its blob
  assert.equal((await post({ ...ch(8, 0, 1, true), rows: [{ ...rows[0], merged: true, blob: "b".repeat(40) }] }))[0], 200);
  assert.deepEqual({ ...db.prepare("SELECT merged, blob, gen FROM pr_ledger_c9_rows").get() }, { merged: 1, blob: "b".repeat(40), gen: 8 });
  // mainSha: the commit of main the site's index describes (no sync pending, observed within the index's max age)
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, obs_commit, gen, load_gen) VALUES (1, ?, ?, ?, ?, 1, 1)").run("a".repeat(40), ISO(0), ISO(0), "a".repeat(40));
  assert.equal((await post(probe))[1].mainSha, "a".repeat(40));
  db.prepare("UPDATE main_sync SET observed_at = ?").run(ISO(-1800_000 - 1000));
  assert.equal((await post(probe))[1].mainSha, null, "observed past the index's max age: null");
  // (contract 9: usable within 30 min, whatever the door's own window)
  globalThis.__acc = acc(dbx, { maxAgeMs: 3 * 3600_000 });
  assert.equal((await post(probe))[1].mainSha, null, "30 min, not the Worker's 3 h");
  db.prepare("UPDATE main_sync SET observed_at = ?").run(ISO(-1800_000 + 5000));
  assert.equal((await post(probe))[1].mainSha, "a".repeat(40));
});

test("C3: the PR ingester's pr-ingest.yml@main token is taken for pr_ledger_put ONLY; every other action keeps batch-pr.yml alone", async () => {
  const { db, dbx } = await setup();
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => { const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) })); return [r.status, await r.json()]; };
  globalThis.__acc = acc(dbx);
  const put = { action: "pr_ledger_put", through_at: ISO(-60_000), rows: [{ path: "proofs/a.lean", filing_at: ISO(-7200_000), pr: 12, merged: false, blob: null }], gen: 1, part: 0, parts: 1, seed: true, base_gen: 0, final: true, from_at: ISO(-3 * 3600_000), epoch: 0, contract: 12 };
  globalThis.__allowed = [];
  assert.deepEqual(await post({ ...put, oidc: "ingest" }), [200, { ok: true, contract: 12, applied: 1, throughAt: ISO(-60_000), seeded: true, gen: 1, doneGen: 1, mainSha: null, epoch: 0 }]);
  assert.deepEqual(globalThis.__allowed, [["batch-pr.yml", "pr-ingest.yml"]], "pr_ledger_put names both");
  // every other action: the ingester's token refused (401) before anything is read or written; the lanes' still taken
  const before = db.prepare("SELECT (SELECT COUNT(*) FROM sub_queue WHERE state = 'claimed') AS q, (SELECT COUNT(*) FROM sqlite_master) AS t").get();
  const others = [accept, { action: "recheck", results: [{ seq: 5, match: false }] }, { action: "accept_summary" }, { action: "owed" },
    { action: "claim", claim: "cINGEST0001" }, { action: "renew", claim: "cROUTE00001" }, { action: "report", claim: "cROUTE00001", results: [] },
    { action: "mirror_pending", limit: 10 }, { action: "mirrored", seqs: [5], mirror_sha: "a".repeat(40) }, { action: "main_state" }];
  for (const b of others) {
    globalThis.__allowed = [];
    assert.deepEqual(await post({ ...b, oidc: "ingest" }), [401, { error: "unauthorized" }], `${b.action}: the ingester's token refused`);
    assert.deepEqual(globalThis.__allowed, [["batch-pr.yml"]], `${b.action}: batch-pr.yml alone`);
  }
  assert.deepEqual({ ...db.prepare("SELECT (SELECT COUNT(*) FROM sub_queue WHERE state = 'claimed') AS q, (SELECT COUNT(*) FROM sqlite_master) AS t").get() }, { ...before }, "nothing written");
  assert.deepEqual(await post({ action: "owed", oidc: "good" }), [200, { ok: true, files: [] }], "the lanes' token still taken");
});

test("P1-3 (reproduced first): the documented rollback (CREDIT 0, KILL 1, SHADOW 0) keeps every accepted, unmirrored path held; so do rows still pending with every switch off", async () => {
  const { db, dbx } = await setup();
  const { GET } = await import("../app/api/queue/route.ts");
  // receipt 5 credited at acceptance (state accepted, mirror pending): it holds proofs/a.lean
  for (const q of ACCEPT_SCHEMA) db.exec(q);
  db.prepare("UPDATE sub_queue SET state = 'accepted', claim = NULL, claim_until = NULL, landed_at = ? WHERE seq = 5").run(ISO(0));
  db.prepare("INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger, mirror_state) VALUES (5, 'proofs/a.lean', ?, ?, ?, 1, 1, 'pending')").run("1".repeat(64), ISO(0), ISO(0));
  const view = async () => (await (await GET(new Request("https://x.y/api/queue?view=earliest&paths=proofs/a.lean"))).json()).earliest["proofs/a.lean"];
  // (08045ec: the holds went through acceptShadowEnv, null here: no hold)
  globalThis.__acc = undefined;
  globalThis.__hold = { db: dbx, credit: false, kill: true };
  assert.equal((await view())?.accepted, true, "KILL 1, SHADOW 0: held");
  resetAcceptUnmirrored();
  globalThis.__hold = { db: dbx, credit: false, kill: false };
  assert.equal((await view())?.accepted, true, "every switch off, a row still pending: held");
  // mirrored: no hold left; a 'none' is then kept a minute
  db.prepare("UPDATE sub_accept SET mirror_state = 'done', mirror_sha = ? WHERE seq = 5").run("a".repeat(40));
  resetAcceptUnmirrored();
  assert.equal((await view())?.accepted, undefined, "mirrored: no hold");
});

test("r2 review P2: OMA_ACCEPT_CREDIT turned on is a shadow until its D1 arm row is older than the holds' cache of 'none'; accept_summary reads a window of days", async () => {
  const { db, dbx } = await setup();
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => { const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) })); return [r.status, await r.json()]; };
  globalThis.__acc = acc(dbx, { credit: true });
  const [s1, a1] = await post(accept);
  assert.deepEqual([s1, a1.shadow], [200, true], "the first call with the credit on: a shadow (arm row written)");
  const at = db.prepare("SELECT v FROM sub_meta WHERE k = 'accept_credit_on'").get().v;
  assert.ok(Math.abs(Date.parse(at) - Date.now()) < 60_000);
  assert.equal((await post(accept))[1].shadow, true, "the arm time stays the first");
  assert.equal(db.prepare("SELECT v FROM sub_meta WHERE k = 'accept_credit_on'").get().v, at);
  db.prepare("UPDATE sub_meta SET v = ? WHERE k = 'accept_credit_on'").run(new Date(Date.now() - ACCEPT_CREDIT_ARM_MS - 1000).toISOString());
  assert.equal((await post(accept))[1].shadow, false, "armed: live");
  // the credit off: a shadow whatever the arm row says
  globalThis.__acc = acc(dbx);
  assert.equal((await post(accept))[1].shadow, true);
  // accept_summary: days 1-90 (default 7)
  for (const days of [0, 91, 1.5, "x"]) assert.equal((await post({ action: "accept_summary", oidc: "good", days }))[0], 400, String(days));
  const [s2, sum] = await post({ action: "accept_summary", oidc: "good", days: 30 });
  assert.deepEqual([s2, sum.rows, Math.round((Date.now() - Date.parse(sum.since)) / 86_400_000)], [200, 1, 30]);
});

test("RED ALERT drill (Julian, 08:29Z): accept_red_alert_drill {seq} forces one alert for a shadow row, crediting nothing; 404 while off; 400 a bad seq; the summary counts it apart", async () => {
  const { db, dbx } = await setup();
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (b) => { const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify(b) })); return [r.status, await r.json()]; };
  globalThis.__acc = null;
  assert.equal((await post({ action: "accept_red_alert_drill", oidc: "good", seq: 5 }))[0], 404, "off");
  assert.deepEqual((await post({ action: "accept_red_alert_drill", seq: 5 }))[0], 401, "no token");
  globalThis.__acc = acc(dbx);
  assert.equal((await post(accept))[0], 200);   // (the shadow row of receipt 5)
  for (const seq of [undefined, 0, "5", 1.5]) assert.equal((await post({ action: "accept_red_alert_drill", oidc: "good", seq }))[0], 400, String(seq));
  const q0 = { ...db.prepare("SELECT * FROM sub_queue WHERE seq = 5").get() };
  const errs = []; const oe = console.error; console.error = (...x) => errs.push(x.join(" "));
  let r;
  try { r = await post({ action: "accept_red_alert_drill", oidc: "good", seq: 5 }); } finally { console.error = oe; }
  assert.deepEqual(r, [200, { ok: true, alerted: true }]);
  assert.ok(errs.some((x) => /^ACCEPT_RED_ALERT \{"seq":5,"kind":"drill",.*"forced":true/.test(x)), errs.join("\n"));
  assert.deepEqual({ ...db.prepare("SELECT * FROM sub_queue WHERE seq = 5").get() }, q0, "nothing credited or moved");
  const [, sum] = await post({ action: "accept_summary", oidc: "good" });
  assert.deepEqual([sum.redAlerts, sum.redAlertDrills, sum.redAlertRows.map((x) => [x.seq, x.kind, x.forced])], [0, 1, [[5, "drill", true]]]);
});

test("path_reserve (the final reservation, Julian's P1 19 Dec): every switch off answers all ok and writes nothing; the merger's backlog.yml token for this action only; a receipt credited at acceptance holds its path", async () => {
  const { db, dbx } = await setup();
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (body) => { const r = await POST(new Request("http://x/api/queue", { method: "POST", body: JSON.stringify(body) })); return [r.status, await r.json()]; };
  const ask = (oidc, paths) => post({ action: "path_reserve", oidc, holder: "merger:7", paths });
  globalThis.__acc = null; globalThis.__hold = undefined;
  // every switch off (no binding for the holds): all ok, nothing written, as today
  assert.deepEqual(await ask("good", ["proofs/a.lean"]), [200, { ok: true, required: false, reserved: false, results: { "proofs/a.lean": { ok: true } } }]);
  assert.equal(db.prepare("SELECT count(*) AS n FROM sqlite_master WHERE name = 'sub_path_reserve'").get().n, 0);
  // the merger's token: path_reserve only
  assert.equal((await ask("merger", ["proofs/a.lean"]))[0], 200);
  assert.equal((await post({ ...accept, oidc: "merger" }))[0], 401, "the merger's token takes no other action");
  assert.equal((await ask("nobody", ["proofs/a.lean"]))[0], 401);
  assert.equal((await post({ action: "path_reserve", oidc: "good", holder: "x", paths: ["../a.lean"] }))[0], 400);
  // the binding present, credit off, nothing unmirrored, shadow off: all ok, nothing written
  globalThis.__hold = { db: dbx, credit: false, kill: false };
  assert.deepEqual((await ask("good", ["proofs/a.lean"]))[1].reserved, false);
  // live: receipt 5 credited at acceptance (mirror pending): its path is held; another path is reserved
  for (const q of ACCEPT_SCHEMA) db.exec(q);
  db.prepare("UPDATE sub_queue SET state = 'accepted' WHERE seq = 5").run();
  db.prepare("INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger, mirror_state) VALUES (5, 'proofs/a.lean', ?, ?, ?, 1, 1, 'pending')").run("1".repeat(64), ISO(0), ISO(0));
  globalThis.__hold = { db: dbx, credit: true, kill: false };
  const [st, a] = await ask("merger", ["proofs/a.lean", "proofs/b.lean"]);
  assert.equal(st, 200);
  assert.deepEqual([a.required, a.reserved, a.results], [true, true, { "proofs/a.lean": { ok: false, by: "receipt 5" }, "proofs/b.lean": { ok: true } }]);
  assert.deepEqual(db.prepare("SELECT path, kind, holder FROM sub_path_reserve ORDER BY path").all().map((x) => ({ ...x })), [{ path: "proofs/b.lean", kind: "publish", holder: "merger:7" }]);
  globalThis.__hold = undefined;
});

test("path_reserve, the shared hold (the live-reserve review of 0f1a254, Codex P1, finding C): with the kill row set the merger's backlog.yml gets no reservation (503 accept_killed, retryable: the backlog pass holds the pull request and asks again), nothing written; the lanes' reservations unchanged; cleared: reserved as before", async () => {
  const { db, dbx } = await setup();
  const { POST } = await import("../app/api/queue/route.ts");
  const post = async (body) => { const r = await POST(new Request("http://x/api/queue", { method: "POST", body: JSON.stringify(body) })); return [r.status, await r.json()]; };
  const ask = (oidc, paths) => post({ action: "path_reserve", oidc, holder: "backlog:7", paths });
  globalThis.__acc = null;
  for (const q of ACCEPT_SCHEMA) db.exec(q);
  // the kill row set (a re-check mismatch, or --recheck-lost's accept_kill), the accept switches off or on
  db.prepare("INSERT INTO sub_meta (k, v) VALUES ('accept_kill', ?)").run(JSON.stringify({ at: ISO(0), why: "recheck outbox lost", run: "1-1-0", seqs: [71] }));
  for (const credit of [false, true]) {
    globalThis.__hold = { db: dbx, credit, kill: false };
    const [st, a] = await ask("merger", ["proofs/b.lean"]);
    assert.deepEqual([st, a.error, JSON.parse(a.kill).why], [503, "accept_killed", "recheck outbox lost"], `credit ${credit}`);
  }
  assert.equal(db.prepare("SELECT count(*) AS n FROM sub_path_reserve").get().n, 0, "no lease written while held");
  // (the Worker's OMA_ACCEPT_KILL alone holds it too)
  db.prepare("DELETE FROM sub_meta WHERE k = 'accept_kill'").run();
  globalThis.__hold = { db: dbx, credit: false, kill: true };
  assert.deepEqual(await ask("merger", ["proofs/b.lean"]), [503, { error: "accept_killed", kill: "OMA_ACCEPT_KILL" }]);
  // (the lanes' batch-pr.yml: unchanged by the row; their credits are held by /api/verdict)
  db.prepare("INSERT INTO sub_meta (k, v) VALUES ('accept_kill', '{}')").run();
  globalThis.__hold = { db: dbx, credit: true, kill: false };
  const [ls, la] = await ask("good", ["proofs/c.lean"]);
  assert.deepEqual([ls, la.ok, la.results], [200, true, { "proofs/c.lean": { ok: true } }]);
  // cleared by an operator: the backlog's reservation is taken as before
  db.prepare("DELETE FROM sub_meta WHERE k = 'accept_kill'").run();
  const [s2, a2] = await ask("merger", ["proofs/b.lean"]);
  assert.deepEqual([s2, a2.reserved, a2.results], [200, true, { "proofs/b.lean": { ok: true } }]);
  // tools/path_reserve.sh reads any answer but HTTP 200 as "no usable answer" (2): the backlog pass holds, left open
  const sh = readFileSync(new URL("../tools/path_reserve.sh", import.meta.url), "utf8");
  assert.match(sh, /2 no usable answer \(no token, no HTTP 200/);
  globalThis.__hold = undefined;
});
