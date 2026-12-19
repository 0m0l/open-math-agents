// Julian's contract 9 test vectors (pr-ingest r9, 76441df, docs/pr-ledger-put.md section 11), ported to the site's
// receiver (lib/acceptshadow.ts parsePrLedgerPut + prLedgerPut) and its accept-time reader (the queue's 'accept':
// acceptShadow's earlier_pr / pr_ledger_unknown), on the D1 store's real tables (node:sqlite).
// The vectors are a sequence from an empty state: each test replays the earlier requests (unchecked) and then checks its
// own. "read(a)" is a real accept of a signed receipt of proofs/a.lean received at 10:30, classified by the ledger's
// reasons only: UNKNOWN (pr_ledger_unknown), a filing (earlier_pr) or free (neither).
// Run: node --experimental-strip-types --no-warnings --test tests/acceptledger9.test.mjs   (Node 22.13+, node:sqlite)
import test from "node:test";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { DatabaseSync } from "node:sqlite";
import { D1SubmitStore } from "../lib/submitstore.ts";
import * as AS from "../lib/acceptshadow.ts";
import { canonicalJson, parseReceiptKeys, verifyReceipt } from "../lib/hzreceipt.ts";

const T = (hm) => `2026-12-18T${hm}:00.000Z`;
const NOW = new Date(T("11:45"));
const RECV = T("10:30");
const ENV = "e".repeat(40), STMT = "statements/s1.lean", STMT_BLOB = "5".repeat(40), A = "proofs/a.lean", B = "b".repeat(40);
const CLAIM = "c20261218114500abcd";

function d1(db) {   // (as tests/acceptshadow.test.mjs: D1's API over node:sqlite, a batch one transaction)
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

/** Empty ledger state; the site's main usable (confirmed a minute ago) and without proofs/a.lean. */
async function site() {
  AS.resetAcceptSchema(); AS.resetPrLedgerSchema();
  const db = new DatabaseSync(":memory:");
  await new D1SubmitStore(d1(db)).init();
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, obs_commit, gen, load_gen) VALUES (1, ?, ?, ?, ?, 3, 2)")
    .run(ENV, T("11:44"), T("11:44"), ENV);
  db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(STMT, STMT_BLOB);
  const k = await makeKey();
  const keys = await parseReceiptKeys({ [k.id]: k.pub }, { allowTest: false });
  return { db, dbx: d1(db), k, seq: 100, deps: { maxAgeMs: 30 * 60_000, verify: (rc, e, now) => verifyReceipt(rc, keys, e, now) } };
}
/** One request: {status, answer | error}. */
async function post(t, body, now = NOW) {
  const p = AS.parsePrLedgerPut(body, now);
  if (!p) return { status: 400 };
  const r = await AS.prLedgerPut(t.dbx, p, now);
  return r.error ? { status: 409, error: r.error } : { status: 200, answer: r };
}
/** read(a): an accept of a fresh receipt of proofs/a.lean received at RECV; the ledger's verdict only. */
async function read(t, now = NOW) {
  const seq = ++t.seq;
  const sha = String(seq % 10).repeat(64), blob = String((seq + 1) % 10).repeat(40);
  t.db.prepare("INSERT INTO sub_receipts VALUES (?, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(seq, RECV, A, blob, sha);
  t.db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, landed_sha, updated_at) VALUES (?, 'sub1', 'claimed', ?, ?, NULL, ?)")
    .run(seq, CLAIM, new Date(now.getTime() + 3600_000).toISOString(), now.toISOString());
  const f = { seq, path: A, sha256: sha, gitBlob: blob, envCommit: ENV, verdict: "accepted", prereqs: [{ path: STMT, blob: STMT_BLOB }], admit: "ok", admitAt: ENV, replacesBlob: null };
  const receipt = await t.k.sign({ alg: "ed25519", attempt: 1, bytes: 12, checker_sha256: "c".repeat(64), checks: ["compile", "guard", "axioms"], env_commit: ENV,
    expires: Math.floor(now.getTime() / 1000) + 3600, failed_check: null, git_blob: blob, issued: Math.floor(now.getTime() / 1000) - 60, job_id: `j_${seq}`,
    key_id: t.k.id, lts_check_commit: "1".repeat(40), path: A, prereqs: [{ path: STMT, blob: STMT_BLOB, module: "M" }], seq, sha256: sha, toolchain: "lean-4.33.1", v: 1, verdict: "accepted" });
  const [r] = await AS.acceptShadow(t.dbx, CLAIM, AS.parseAcceptFiles([{ ...f, receipt }]), now, t.deps);
  // (this receipt is done: no later read sees it as an earlier outstanding one)
  t.db.prepare("UPDATE sub_queue SET state = 'rejected' WHERE seq = ?").run(seq);
  return r.refuse.includes("pr_ledger_unknown") ? "UNKNOWN" : r.refuse.includes("earlier_pr") ? "filing" : "free";
}

const R = { path: A, filing_at: T("10:00"), pr: 5, merged: false, blob: null };
const chunk = (gen, part, parts, seed, through_at, rows = [], base = null, o = {}) =>
  ({ gen, part, parts, seed, base_gen: seed ? null : base, final: part === parts - 1, through_at, rows, ...o });

// section 11, in order: [the request (and what it changes), the check of its expected answer]
const V = [
  /* 1 */ [(t) => post(t, { probe: true }), async (t, r) => {
    assert.equal(r.status, 200);
    assert.deepEqual(r.answer, { contract: 9, applied: 0, throughAt: null, seeded: false, gen: 0, doneGen: 0, mainSha: ENV });
  }],
  /* 2 */ [(t) => post(t, { probe: true, x: 1 }), async (t, r) => {
    assert.equal(r.status, 400);
    assert.equal((await post(t, { probe: true })).status, 200, "the probe alone is answered");
  }],
  /* 3 */ [(t) => post(t, chunk(1, 0, 1, false, T("11:40"), [], 0)), async (t, r) => assert.deepEqual(r, { status: 409, error: "seed_required" })],
  /* 4 */ [(t) => post(t, chunk(1, 0, 1, true, T("11:40"), [R])), async (t, r) => {
    assert.equal(r.status, 200); assert.equal(r.answer.doneGen, 1); assert.equal(r.answer.applied, 1);
    assert.equal(await read(t), "filing");
  }],
  /* 5 */ [(t) => post(t, chunk(10, 0, 2, true, null, [{ ...R, filing_at: null, pr: null }])), async (t, r) => {
    assert.equal(r.status, 200); assert.equal(r.answer.gen, 10); assert.equal(r.answer.doneGen, 1);
    assert.equal(await read(t), "UNKNOWN");
  }],
  /* 6 */ [(t) => post(t, chunk(11, 0, 1, false, T("11:41"), [], 1)), async (t, r) => {
    assert.deepEqual(r, { status: 409, error: "gen_in_flight" });
    assert.equal(await read(t), "UNKNOWN");
  }],
  // (#7 "seed gen 10 part 1/2 with through_at set": part 1 of 2 is the final part, where through_at is required; the 400
  // is the chunk sent as non-final (final: false) with through_at set. The well-formed final part 1/2 is a 200.)
  /* 7 */ [(t) => post(t, chunk(10, 1, 2, true, T("11:41"), [], null, { final: false })), async (t, r) => {
    assert.equal(r.status, 400);
    const st = await post(t, { probe: true });
    assert.deepEqual([st.answer.gen, st.answer.doneGen], [10, 1], "nothing written");
  }],
  /* 8 */ [(t) => post(t, chunk(12, 0, 1, true, T("11:42"), [R])), async (t, r) => {
    assert.equal(r.status, 200); assert.equal(r.answer.doneGen, 12); assert.equal(r.answer.seeded, true);
    assert.equal(await read(t), "filing");
  }],
  /* 9 */ [(t) => post(t, { invalidate: true, reason: "hidden" }), async (t, r) => {
    assert.equal(r.status, 200); assert.equal(r.answer.seeded, false); assert.equal(r.answer.contract, 9);
    assert.deepEqual([r.answer.gen, r.answer.doneGen, r.answer.throughAt], [12, 12, T("11:42")], "gen, done_gen and through kept");
    assert.equal(await read(t), "UNKNOWN");
  }],
  /* 10 */ [(t) => post(t, chunk(13, 0, 1, false, T("11:43"), [], 12)), async (t, r) => {
    assert.deepEqual(r, { status: 409, error: "seed_required" });
    // (the 409 is the invalidate's: gen 12 complete, base_gen 12 right; nothing written)
    const st = (await post(t, { probe: true })).answer;
    assert.deepEqual([st.gen, st.doneGen, st.seeded], [12, 12, false]);
  }],
  /* 11 */ [(t) => post(t, chunk(13, 0, 1, true, T("11:43"), [{ ...R, merged: true, blob: B }])), async (t, r) => {
    assert.equal(r.status, 200); assert.equal(r.answer.seeded, true);
    assert.equal(await read(t), "filing", "main lacks a");
    t.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(A, "7".repeat(40));
    assert.equal(await read(t), "filing", "main has a, not at B");
    t.db.prepare("UPDATE main_files SET blob = ? WHERE path = ?").run(B, A);
    assert.equal(await read(t), "free", "main has a at B");
  }],
  /* 12 */ [async (t) => { t.db.prepare("UPDATE main_sync SET observed_at = ?").run(new Date(NOW.getTime() - 31 * 60_000).toISOString()); return null; }, async (t) => {
    assert.equal(await read(t), "UNKNOWN");
    const p = await post(t, { probe: true });
    assert.equal(p.status, 200); assert.equal(p.answer.mainSha, null);
    assert.ok(Object.prototype.hasOwnProperty.call(p.answer, "mainSha"), "explicit null");
    // (the UNKNOWN is the main's: confirmed again, the same ledger reads a's filing: vector 11's merged row, main lacks a)
    t.db.prepare("UPDATE main_sync SET observed_at = ?").run(T("11:44"));
    assert.equal(await read(t), "filing");
  }],
  /* 13 */ [(t) => post(t, chunk(14, 0, 1, true, T("11:44"), [{ ...R, blob: B }])), async (t, r) => {
    assert.equal(r.status, 400, "blob without merged");
    assert.equal((await post(t, chunk(14, 0, 1, true, T("11:44"), [{ ...R, x: 1 }]))).status, 400, "an extra key");
    assert.equal((await post(t, chunk(14, 0, 1, true, T("11:44"), [{ ...R, merged: true, blob: B }]))).status, 200, "the same row, merged: taken");
  }],
];

for (let n = 1; n <= V.length; n++) {
  test(`contract 9 vector ${n} (docs/pr-ledger-put.md section 11)`, async () => {
    const t = await site();
    for (let i = 0; i < n - 1; i++) { try { await V[i][0](t); } catch { /* (an earlier request: replayed, not checked) */ } }
    await V[n - 1][1](t, await V[n - 1][0](t));
  });
}
