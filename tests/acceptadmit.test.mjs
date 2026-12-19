// The accept lane's admission (lib/acceptadmit.ts, Julian's decision of 19 Dec 2026): for a lane-key accept the site
// decides admit and envOnMain itself, from data it trusts (the hz1-signed receipt, main_sync and its history
// main_sync_hist, main_files); whatever admit or envOnMain the lane sends is ignored. Over real tables (node:sqlite),
// POST /api/queue (app/api/queue/route.ts), the Worker's settings stubbed (lib/acceptenv.ts).
// Run: node --experimental-strip-types --no-warnings --test tests/acceptadmit.test.mjs   (Node 22.15+, module.registerHooks)
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { createHash } from "node:crypto";
import { DatabaseSync } from "node:sqlite";
import { D1SubmitStore } from "../lib/submitstore.ts";
import { PR_LEDGER_SCHEMA, resetAcceptSchema, resetAcceptUnmirrored } from "../lib/acceptshadow.ts";
import { lanePolicy, parseLaneKeys } from "../lib/acceptlane.ts";
import { canonicalJson, parseReceiptKeys, verifyReceipt } from "../lib/hzreceipt.ts";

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
  "@/lib/ghoidc": `export const PR_INGEST_FILE = "pr-ingest.yml";
    export const verifyWorkflowToken = async (t, allowed = ["verdict.yml", "backlog.yml", "batch-pr.yml"]) => {
      const w = { good: "batch-pr.yml", ingest: "pr-ingest.yml" }[t];
      return w && allowed.includes(w) ? { repository: "o/r", workflow_ref: "o/r/.github/workflows/" + w + "@refs/heads/main" } : null;
    };`,
  "@/lib/submissions": "export const getPrList = async () => null;",
  "@/lib/edgecache": "export const cachedJSON = async (k, t, f) => f();",
  "@/lib/submitenv": `export const submitStore = () => globalThis.__store; export const submitLive = async () => true;
    export const submitLiveStrict = async () => true; export const submitRestoreGuard = async () => ({});
    export const submitRestoreGuardStrict = async () => ({ closed: false, checkpoint: null }); export const mainIndexMaxAgeMs = () => 1800000;
    export const submitSeqMark = { floor: async () => 0, seen: async () => {}, strictFloor: async () => 0 };`,
  "@/lib/acceptenv": `export const acceptShadowEnv = () => globalThis.__acc ?? null; export const acceptCreditLive = () => !!globalThis.__acc?.credit;
    export const acceptHoldsEnv = () => globalThis.__acc ? { db: globalThis.__acc.db, credit: !!globalThis.__acc.credit, kill: !!globalThis.__acc.kill } : null;
    export const acceptLaneEnv = () => globalThis.__lane ?? null;`,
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
const TOKEN = "lane-token-0123456789abcdefghijklmnopqrstuvwxyzABCDEF";
const H = (t) => createHash("sha256").update(t).digest("hex");
const CLAIM = "c20261219120000hzl0a1b2c3d";
const MAIN = "a".repeat(40), STMT = "statements/s1.lean", STMT_BLOB = "5".repeat(40);
const sha = (n) => String(n % 10).repeat(64), blob = (n) => String(n % 10).repeat(40);

async function setup(rows = [[70, "proofs/a.lean"], [71, "proofs/b.lean"], [72, "proofs/c.lean"], [73, "proofs/d.lean"]]) {
  resetAcceptSchema(); resetAcceptUnmirrored();
  const db = new DatabaseSync(":memory:"), dbx = d1(db);
  globalThis.__store = new D1SubmitStore(dbx);
  await globalThis.__store.init();
  db.prepare("INSERT INTO sub_submissions VALUES ('sub1', 'alice', ?, 'ag', 'mo', '', '', 'k', 1, 1, 'live', '[]')").run(ISO(-86_400_000));
  // the site's index of main: MAIN, published a minute ago (main_sync), its statement on main (main_files)
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, obs_commit, gen, load_gen) VALUES (1, ?, ?, ?, ?, 3, 2)")
    .run(MAIN, ISO(-60_000), ISO(-60_000), MAIN);
  db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(STMT, STMT_BLOB);
  for (const [seq, path] of rows) {
    db.prepare("INSERT INTO sub_receipts VALUES (?, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(seq, ISO(-86_400_000), path, blob(seq), sha(seq));
    db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (?, 'sub1', 'claimed', ?, ?, ?)").run(seq, CLAIM, ISO(3600_000), ISO(-60_000));
  }
  for (const q of PR_LEDGER_SCHEMA) db.exec(q);
  db.prepare("INSERT INTO pr_ledger_state (k, gen, next_part, parts, seed, seeded, through_at, updated_at) VALUES (1, 1, 1, 1, 1, 1, ?, ?)").run(ISO(0), ISO(0));
  return { db, dbx };
}
async function makeKey() {
  const kp = await crypto.subtle.generateKey({ name: "Ed25519" }, true, ["sign", "verify"]);
  const raw = new Uint8Array(await crypto.subtle.exportKey("raw", kp.publicKey));
  const id = createHash("sha256").update(raw).digest("hex").slice(0, 16);
  const sign = async (rec) => {
    const record = canonicalJson({ ...rec, key_id: id });
    return { record, sig: Buffer.from(await crypto.subtle.sign({ name: "Ed25519" }, kp.privateKey, new TextEncoder().encode(record))).toString("base64"), key_id: id };
  };
  return { id, pub: Buffer.from(raw).toString("base64"), sign };
}
const record = (seq, path, o = {}) => ({
  alg: "ed25519", attempt: 1, bytes: 12, checker_sha256: "c".repeat(64), checks: ["compile", "guard", "axioms"], env_commit: MAIN,
  expires: Math.floor(NOW.getTime() / 1000) + 3600, failed_check: null, git_blob: blob(seq), issued: Math.floor(NOW.getTime() / 1000) - 60,
  job_id: `j_${seq}`, lts_check_commit: "1".repeat(40), path, prereqs: [{ path: STMT, blob: STMT_BLOB, module: "M" }], seq, sha256: sha(seq),
  toolchain: "lean-4.33.1", v: 1, verdict: "accepted", ...o,
});
// (the lane's file as tools/accept_lane.py sends it: no admit, no envOnMain)
const laneFile = (seq, path, receipt, o = {}) => ({ seq, path, sha256: sha(seq), gitBlob: blob(seq), envCommit: MAIN, verdict: "accepted",
  prereqs: [{ path: STMT, blob: STMT_BLOB }], receipt, ...o });
async function poster() {
  const { POST } = await import("../app/api/queue/route.ts");
  return async (b, token = TOKEN) => {
    const r = await POST(new Request("https://x.y/api/queue", { method: "POST", headers: { authorization: `Bearer ${token}` }, body: JSON.stringify(b) }));
    return [r.status, await r.json()];
  };
}
async function laneSite(dbx, o = {}) {
  const k = await makeKey();
  const keys = await parseReceiptKeys({ [k.id]: k.pub });
  globalThis.__acc = { db: dbx, maxAgeMs: 1800000, credit: o.credit ?? true, kill: false, verify: (rc, e, now) => verifyReceipt(rc, keys, e, now) };
  globalThis.__lane = { keys: parseLaneKeys({ "hz1-lane-1": H(TOKEN) }), policy: lanePolicy(undefined, undefined, "600"), db: null };
  return { k, post: await poster() };
}

test("r6 (e9c582d): a lane accept with a valid production receipt is refused not_admitted, never credited", async () => {
  const { db, dbx } = await setup();
  const { k, post } = await laneSite(dbx);
  const [st, body] = await post({ action: "accept", claim: CLAIM, files: [laneFile(70, "proofs/a.lean", await k.sign(record(70, "proofs/a.lean")))] });
  assert.equal(st, 200);
  assert.deepEqual(body.results.map((r) => [r.seq, r.credited, r.sigOk, r.refuse]), [[70, false, true, ["not_admitted"]]]);
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = 70").get().state, "claimed");
});

test("r6 (e9c582d): a lane that asserts admit 'ok' and envOnMain is credited on its own word", async () => {
  const { db, dbx } = await setup();
  const { k, post } = await laneSite(dbx);
  const OLD = "0".repeat(40);   // (a commit the site never recorded)
  db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES ('proofs/b.lean', ?, 2)").run("9".repeat(40));   // (b: a replacement)
  const [, body] = await post({ action: "accept", claim: CLAIM, files: [
    laneFile(71, "proofs/b.lean", await k.sign(record(71, "proofs/b.lean")), { admit: "ok" }),
    laneFile(72, "proofs/c.lean", await k.sign(record(72, "proofs/c.lean", { env_commit: OLD })), { envCommit: OLD, admit: "ok", envOnMain: { env: OLD, main: MAIN } }),
  ] });
  assert.deepEqual(body.results.map((r) => [r.seq, r.credited, r.refuse]), [[71, true, []], [72, true, []]]);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_queue WHERE state = 'accepted'").get().n, 2);
});
