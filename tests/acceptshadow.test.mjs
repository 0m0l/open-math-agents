// The shadow of "credit at hz1 acceptance" (lib/acceptshadow.ts, the queue's 'accept' action) against the D1 store's
// real tables on SQLite (node:sqlite): each refuse reason, would_credit, a repeated call, hz1's TEST receipt end to end,
// and that NOTHING but sub_accept is written (sub_queue, sub_receipts, main_*, every other table unchanged).
// Run: node --experimental-strip-types --no-warnings --test tests/acceptshadow.test.mjs   (Node 22.13+, node:sqlite)
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { DatabaseSync } from "node:sqlite";
import { D1SubmitStore } from "../lib/submitstore.ts";
import { ACCEPT_SCHEMA, acceptShadow, acceptShadowOn, parseAcceptFiles, resetAcceptSchema } from "../lib/acceptshadow.ts";
import { canonicalJson, parseReceiptKeys, verifyReceipt } from "../lib/hzreceipt.ts";

const NOW = new Date("2026-12-19T00:00:00Z");
const ISO = (ms) => new Date(NOW.getTime() + ms).toISOString();
const S = JSON.parse(readFileSync(new URL("./hz1_test_receipts.json", import.meta.url), "utf8"));
const MIG = readFileSync(new URL("../migrations/submissions/0002_sub_accept.sql", import.meta.url), "utf8");

function d1(db) {   // (as tests/submit.test.mjs: D1's API over node:sqlite, a batch one transaction)
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => db.prepare(sql).run(...args),
    _run: () => (/^\s*SELECT/i.test(sql) ? { results: db.prepare(sql).all(...args) } : db.prepare(sql).run(...args)),
  });
  return {
    prepare: (sql) => mk(sql, []),
    async batch(stmts) {
      db.exec("BEGIN");
      try { const out = stmts.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; }
    },
  };
}
async function makeKey() {
  const kp = await crypto.subtle.generateKey({ name: "Ed25519" }, true, ["sign", "verify"]);
  const raw = new Uint8Array(await crypto.subtle.exportKey("raw", kp.publicKey));
  const id = createHash("sha256").update(raw).digest("hex").slice(0, 16);
  const sign = async (rec) => {
    const record = canonicalJson(rec);
    return { record, sig: Buffer.from(await crypto.subtle.sign({ name: "Ed25519" }, kp.privateKey, new TextEncoder().encode(record))).toString("base64"), key_id: id };
  };
  return { id, pub: Buffer.from(raw).toString("base64"), sign };
}

const CLAIM = "c20261219000000abcd", ENV = "e".repeat(40), STMT = "statements/s1.lean", STMT_BLOB = "5".repeat(40);
const sha = (n) => String(n % 10).repeat(64), blob = (n) => String(n % 10).repeat(40);
/** A store with its tables, an index of main (fresh unless `stale`) and receipts: [seq, path, state, claim?]. */
async function setup(rows, { stale = false } = {}) {
  resetAcceptSchema();
  const db = new DatabaseSync(":memory:");
  const store = new D1SubmitStore(d1(db));
  await store.init();
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, obs_commit, gen, load_gen) VALUES (1, ?, ?, ?, ?, 3, 2)")
    .run(ENV, ISO(-60_000), stale ? ISO(-3 * 3600_000) : ISO(-60_000), ENV);
  db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(STMT, STMT_BLOB);
  db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run("statements/TestOnly/Sample.lean", "0".repeat(40));
  for (const [seq, path, state, claim, s = sha(seq), g = blob(seq)] of rows) {
    db.prepare("INSERT INTO sub_receipts VALUES (?, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(seq, ISO(-86_400_000), path, g, s);
    db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, landed_sha, updated_at) VALUES (?, 'sub1', ?, ?, ?, ?, ?)")
      .run(seq, state, claim ?? null, claim ? ISO(3600_000) : null, state === "landed" ? "f".repeat(40) : null, ISO(-60_000));
  }
  return { db, dbx: d1(db) };
}
const dump = (db) => Object.fromEntries(db.prepare("SELECT name FROM sqlite_master WHERE type = 'table' AND name != 'sub_accept' ORDER BY name").all()
  .map(({ name }) => [name, db.prepare(`SELECT * FROM ${name}`).all()]));
const file = (seq, path, o = {}) => ({ seq, path, sha256: sha(seq), gitBlob: blob(seq), envCommit: ENV, verdict: "accepted", prereqs: [{ path: STMT, blob: STMT_BLOB }], ...o });
async function deps(o = {}) {
  const k = await makeKey();
  const keys = await parseReceiptKeys({ [k.id]: k.pub, ...(o.test ? { [S.key_id]: S.pub_b64 } : {}) }, { allowTest: o.test === true });
  return { k, deps: { maxAgeMs: 30 * 60_000, verify: (rc, e, now) => verifyReceipt(rc, keys, e, now) } };
}
const receiptFor = (k, f, o = {}) => k.sign({
  alg: "ed25519", attempt: 1, bytes: 12, checks: ["compile", "guard", "axioms"], env_commit: f.envCommit, expires: Math.floor(NOW.getTime() / 1000) + 3600,
  failed_check: null, git_blob: f.gitBlob, issued: Math.floor(NOW.getTime() / 1000) - 60, job_id: `j_${f.seq}`, key_id: k.id, lts_check_commit: "1".repeat(40),
  path: f.path, prereqs: f.prereqs.map((p) => ({ ...p, module: "M" })), seq: f.seq, sha256: f.sha256, toolchain: "lean-4.33.1", v: 1, verdict: "accepted", ...o,
});
const run = async (t, files) => (await acceptShadow(t.dbx, CLAIM, (parseAcceptFiles(files) ?? assert.fail("files refused")), NOW, t.deps));

test("the flag, the files' shapes and the table's two statements (migration and code) agree", () => {
  assert.equal(acceptShadowOn("1"), true);
  for (const v of [undefined, null, "", "0", "true", "on"]) assert.equal(acceptShadowOn(v), false);
  assert.equal(parseAcceptFiles([]), null);
  assert.equal(parseAcceptFiles([{ seq: 1, path: "../x.lean", sha256: sha(1) }]), null);
  assert.equal(parseAcceptFiles([{ seq: 1, path: "proofs/x.lean", sha256: "x" }]), null);
  assert.equal(parseAcceptFiles([file(1, "proofs/a.lean"), file(1, "proofs/b.lean")]), null, "a seq twice");
  assert.equal(parseAcceptFiles(Array.from({ length: 201 }, (_, i) => file(i + 1, "proofs/a.lean"))), null);
  const cols = (sqls) => { const db = new DatabaseSync(":memory:"); for (const s of sqls) db.exec(s); return db.prepare("PRAGMA table_info(sub_accept)").all(); };
  assert.deepEqual(cols([MIG]), cols(ACCEPT_SCHEMA));
});

test("would credit: held, its own bytes, a fresh index of env_commit, prerequisites as on main, first of its path", async () => {
  const t = { ...(await setup([[10, "proofs/a.lean", "claimed", CLAIM]])) };
  const { k, deps: dp } = await deps(); t.deps = dp;
  const before = dump(t.db);
  const f = file(10, "proofs/a.lean");
  const [r] = await run(t, [{ ...f, receipt: await receiptFor(k, f) }]);
  assert.deepEqual(r, { seq: 10, wouldCredit: true, refuse: [], sigOk: true });
  const row = t.db.prepare("SELECT * FROM sub_accept WHERE seq = 10").get();
  assert.equal(row.would_credit, 1); assert.equal(row.refuse_reason, null); assert.equal(row.sig_ok, 1); assert.equal(row.job_id, "j_10");
  assert.equal(row.attempt, 1); assert.equal(row.bytes, 12); assert.equal(row.key_id, k.id); assert.equal(row.mirror_sha, null);
  assert.deepEqual(JSON.parse(row.prereqs), [{ path: STMT, blob: STMT_BLOB }]);
  assert.deepEqual(dump(t.db), before, "nothing but sub_accept was written");
  // sent again (a later wave, a retry): the same row, seen twice, its first time kept
  const later = new Date(NOW.getTime() + 60_000);
  await acceptShadow(t.dbx, CLAIM, parseAcceptFiles([{ ...f, receipt: await receiptFor(k, f) }]), later, t.deps);
  const again = t.db.prepare("SELECT seen, accepted_at, updated_at FROM sub_accept WHERE seq = 10").get();
  assert.deepEqual([again.seen, again.accepted_at, again.updated_at], [2, NOW.toISOString(), later.toISOString()]);
  assert.deepEqual(dump(t.db), before);
});

test("each refuse reason, recorded (never acted on)", async () => {
  const t = await setup([
    [20, "proofs/held.lean", "claimed", CLAIM], [21, "proofs/other.lean", "claimed", "cOTHERCLAIM00000"], [22, "proofs/sha.lean", "claimed", CLAIM],
    [23, "proofs/env.lean", "claimed", CLAIM], [24, "proofs/pre.lean", "claimed", CLAIM],
    [5, "proofs/landed.lean", "landed"], [25, "proofs/landed.lean", "claimed", CLAIM],
    [6, "proofs/early.lean", "queued"], [26, "proofs/early.lean", "claimed", CLAIM],
    [27, "proofs/unsigned.lean", "claimed", CLAIM], [28, "proofs/rejected.lean", "claimed", CLAIM], [29, "proofs/test.lean", "claimed", CLAIM],
    [30, "proofs/badpre.lean", "claimed", CLAIM],
  ]);
  const { k, deps: dp } = await deps(); t.deps = dp;
  const before = dump(t.db);
  const signed = async (f, o) => ({ ...f, receipt: await receiptFor(k, f, o) });
  const T = S.receipts[0];
  const files = [
    await signed(file(21, "proofs/other.lean")),
    file(22, "proofs/sha.lean", { sha256: "9".repeat(64) }),
    await signed(file(23, "proofs/env.lean", { envCommit: "7".repeat(40) })),
    await signed(file(24, "proofs/pre.lean", { prereqs: [{ path: STMT, blob: "6".repeat(40) }] })),
    await signed(file(25, "proofs/landed.lean")),
    await signed(file(26, "proofs/early.lean")),
    file(27, "proofs/unsigned.lean"),
    await signed(file(28, "proofs/rejected.lean"), { verdict: "rejected", failed_check: "compile" }),
    { ...file(29, "proofs/test.lean"), receipt: { record: T.record, sig: T.sig, key_id: S.key_id } },
    file(30, "proofs/badpre.lean", { prereqs: { "not a path": "x" } }),
    file(31, "proofs/nothere.lean"),
  ];
  const got = Object.fromEntries((await run(t, files)).map((r) => [r.seq, r]));
  const want = {
    21: ["not_held"], 22: ["unsigned", "sha_mismatch"], 23: ["env_commit_unknown"], 24: ["prereq_changed"], 25: ["path_landed"],
    26: ["earlier_outstanding"], 27: ["unsigned"], 28: ["not_accepted"], 29: ["test_key"], 30: ["unsigned", "prereq_unreadable"],
    31: ["unsigned", "not_held", "path_mismatch", "sha_mismatch", "blob_mismatch"],
  };
  for (const [seq, reasons] of Object.entries(want)) {
    assert.deepEqual(got[seq]?.refuse, reasons, `receipt ${seq}: ${JSON.stringify(got[seq])}`);
    assert.equal(got[seq].wouldCredit, false);
  }
  assert.equal(t.db.prepare("SELECT failed_check FROM sub_accept WHERE seq = 28").get().failed_check, "compile");
  assert.equal(t.db.prepare("SELECT COUNT(*) AS n FROM sub_accept WHERE would_credit = 1").get().n, 0);
  assert.deepEqual(dump(t.db), before, "nothing but sub_accept was written");
  // a stale index of main: index_stale (and its commit is still known)
  const s = await setup([[40, "proofs/a.lean", "claimed", CLAIM]], { stale: true });
  s.deps = dp;
  const f = file(40, "proofs/a.lean");
  assert.deepEqual((await run(s, [{ ...f, receipt: await receiptFor(k, f) }]))[0].refuse, ["index_stale"]);
  // a lease that ran out: not held
  const l = await setup([[41, "proofs/a.lean", "claimed", CLAIM]]);
  l.deps = dp;
  l.db.prepare("UPDATE sub_queue SET claim_until = ? WHERE seq = 41").run(ISO(-1000));
  const f2 = file(41, "proofs/a.lean");
  assert.deepEqual((await run(l, [{ ...f2, receipt: await receiptFor(k, f2) }]))[0].refuse, ["not_held"]);
});

test("hz1's TEST receipt end to end: would credit only while test keys are allowed", async () => {
  const T = JSON.parse(S.receipts[0].record);
  const rows = [[1, T.path, "claimed", CLAIM, T.sha256, T.git_blob]];
  const f = { seq: 1, path: T.path, sha256: T.sha256, receipt: { record: S.receipts[0].record, sig: S.receipts[0].sig, key_id: S.key_id } };
  const on = await setup(rows); on.db.prepare("UPDATE main_sync SET commit_sha = ?, obs_commit = ?").run(T.env_commit, T.env_commit);
  on.deps = (await deps({ test: true })).deps;
  assert.deepEqual(await run(on, [f]), [{ seq: 1, wouldCredit: true, refuse: [], sigOk: true }]);
  const row = on.db.prepare("SELECT * FROM sub_accept").get();
  assert.equal(row.record, S.receipts[0].record, "the exact bytes kept");
  assert.equal(row.job_id, T.job_id); assert.equal(row.toolchain, T.toolchain); assert.equal(row.env_commit, T.env_commit);
  const off = await setup(rows); off.db.prepare("UPDATE main_sync SET commit_sha = ?, obs_commit = ?").run(T.env_commit, T.env_commit);
  off.deps = (await deps()).deps;
  // (refused: the lane sent no fields of its own, so the env and verdict are unknown too)
  assert.deepEqual((await run(off, [f]))[0].refuse, ["test_key", "not_accepted", "env_commit_unknown"]);
  // the rejected sample: never credited, even with the test key allowed
  const R = JSON.parse(S.receipts[1].record);
  const rj = await setup([[2, R.path, "claimed", CLAIM, R.sha256, R.git_blob]]); rj.db.prepare("UPDATE main_sync SET commit_sha = ?, obs_commit = ?").run(R.env_commit, R.env_commit);
  rj.deps = (await deps({ test: true })).deps;
  assert.deepEqual((await run(rj, [{ seq: 2, path: R.path, sha256: R.sha256, receipt: { record: S.receipts[1].record, sig: S.receipts[1].sig, key_id: S.key_id } }]))[0].refuse, ["not_accepted"]);
});
