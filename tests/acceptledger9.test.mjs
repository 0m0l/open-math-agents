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
// (r5, r3 review 08:09Z: every chunk carries the invalidation epoch, and the answer the site's; a chunk without one is
// sent as the sender does, with the epoch a probe answers just before. HAS_EPOCH: the older vectors run unchanged on a
// site without it, to show which new tests fail there)
const HAS_EPOCH = AS.PR_LEDGER_SCHEMA[0].includes("epoch");
const E = (n) => HAS_EPOCH ? { epoch: n } : {};
// (r16 item 25; Codex + Neon review of c12 9c9cae7, P1: an invalidate sets epoch = max(epoch + 1, now in ms), never one
// issued before, even after a backup restore. These tests number epochs as contract 9 did, 0 then each invalidate + 1;
// at the one clock they use (NOW) the k-th epoch is NOW + k - 1, k >= 1: EPN)
const EPN = (k) => (k === 0 ? 0 : NOW.getTime() + k - 1);
/** One request: {status, answer | error}. */
// (contract 11, r12: a chunk without from_at is sent as an r12 sender would send it: from_at on a seed's final chunk
// (C11_FROM, before every receipt read here), null on every other; a seed's base_gen (null under contract 9) the
// site's doneGen. tests/acceptledger12.test.mjs runs contract 11's own vectors, as contract 12.)
const C11_FROM = "2000-01-01T00:00:00.000Z";
// (contract 12, r14: and with "contract": 12 on every chunk and invalidate, as an r14 sender sends it)
async function post(t, body, now = NOW) {
  if (("gen" in body || "invalidate" in body) && !("contract" in body)) body = { ...body, contract: AS.PR_LEDGER_CONTRACT };
  if ("gen" in body && !("from_at" in body)) body = { ...body, from_at: body.seed && body.final ? C11_FROM : null };
  if ("gen" in body && body.seed && body.base_gen === null) {
    const a = await AS.prLedgerPut(t.dbx, AS.parsePrLedgerPut({ probe: true }, now), now);
    body = { ...body, base_gen: a.doneGen };
  }
  if ("gen" in body && !("epoch" in body)) {
    const a = await AS.prLedgerPut(t.dbx, AS.parsePrLedgerPut({ probe: true }, now), now);
    if ("epoch" in a) body = { ...body, epoch: a.epoch };
  }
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
    assert.deepEqual(r.answer, { contract: AS.PR_LEDGER_CONTRACT, applied: 0, throughAt: null, seeded: false, gen: 0, doneGen: 0, mainSha: ENV, ...E(0) });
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
  // (#7, Julian 08:09Z/08:29Z: a NON-final part, 1 of 3, with through_at set: 400, nothing written. r4's port sent part
  // 1 of 2, the final part, as final: false, which is a different refusal. And a final part 1/2 must carry through_at.)
  /* 7 */ [(t) => post(t, chunk(10, 1, 3, true, T("11:41"), [], null, { through_at: T("11:41") })), async (t, r) => {
    assert.equal(r.status, 400);
    assert.equal((await post(t, chunk(10, 1, 2, true, null))).status, 400, "the final part 1/2 without through_at");
    const st = await post(t, { probe: true });
    assert.deepEqual([st.answer.gen, st.answer.doneGen, st.answer.seeded], [10, 1, true], "nothing written");
  }],
  /* 8 */ [(t) => post(t, chunk(12, 0, 1, true, T("11:42"), [R])), async (t, r) => {
    assert.equal(r.status, 200); assert.equal(r.answer.doneGen, 12); assert.equal(r.answer.seeded, true);
    assert.equal(await read(t), "filing");
  }],
  /* 9 */ [(t) => post(t, { invalidate: true, reason: "hidden" }), async (t, r) => {
    assert.equal(r.status, 200); assert.equal(r.answer.seeded, false); assert.equal(r.answer.contract, AS.PR_LEDGER_CONTRACT);
    if (HAS_EPOCH) assert.equal(r.answer.epoch, EPN(1), "the invalidate's epoch");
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

// --- r3 review (Julian, 08:09Z): the receiver's own additions to contract 9 ------------------------------------------
test("r3 review 08:09Z: a missing or future main_observed_at is never a usable main (UNKNOWN, mainSha null); no tolerance ahead of now", async () => {
  const t = await site();
  assert.equal((await post(t, chunk(1, 0, 1, true, T("11:40"), [R]))).status, 200);
  assert.equal(await read(t), "filing", "usable: confirmed a minute ago");
  for (const [at, why] of [[new Date(NOW.getTime() + 30_000).toISOString(), "30 s ahead of now (59a65d2 allowed 60 s)"],
    [new Date(NOW.getTime() + 3600_000).toISOString(), "an hour ahead"], [null, "missing"]]) {
    t.db.prepare("UPDATE main_sync SET observed_at = ?").run(at);
    assert.equal(await read(t), "UNKNOWN", why);
    assert.equal((await post(t, { probe: true })).answer.mainSha, null, why);
  }
  t.db.prepare("UPDATE main_sync SET observed_at = ?").run(NOW.toISOString());
  assert.equal(await read(t), "filing", "exactly now: usable");
  assert.equal((await post(t, { probe: true })).answer.mainSha, ENV);
});

test("r3 review 08:09Z: the invalidation epoch: a seed prepared before an invalidate is refused (409 stale_epoch) and never makes the ledger readable again", async () => {
  const t = await site();
  // (a chunk must carry epoch: an integer >= 0, present)
  const c0 = chunk(1, 0, 1, true, T("11:40"), [R]);
  assert.equal(AS.parsePrLedgerPut(c0, NOW), null, "no epoch: 400");
  for (const e of [-1, 1.5, "0", null]) assert.equal(AS.parsePrLedgerPut({ ...c0, epoch: e }, NOW), null, `epoch ${e}: 400`);
  assert.equal((await post(t, { ...c0, epoch: 0 })).status, 200);
  assert.equal(await read(t), "filing");
  // the sender reads epoch 0 and prepares a seed (gen 2, two parts); part 0 goes in; then an invalidate
  const e0 = (await post(t, { probe: true })).answer.epoch;
  assert.equal(e0, 0);
  const free = [{ ...R, filing_at: null, pr: null }];
  assert.equal((await post(t, { ...chunk(2, 0, 2, true, null, free), epoch: e0 })).status, 200);
  const inv = await post(t, { invalidate: true, reason: "hidden" });
  assert.deepEqual([inv.answer.epoch, inv.answer.seeded], [EPN(1), false]);
  // the late parts of that seed, and a whole new seed prepared under epoch 0: refused, nothing written
  assert.deepEqual(await post(t, { ...chunk(2, 1, 2, true, T("11:44"), []), epoch: e0 }), { status: 409, error: "stale_epoch" });
  assert.deepEqual(await post(t, { ...chunk(3, 0, 1, true, T("11:44"), free), epoch: e0 }), { status: 409, error: "stale_epoch" });
  const st = (await post(t, { probe: true })).answer;
  assert.deepEqual([st.gen, st.doneGen, st.seeded, st.epoch], [2, 1, false, EPN(1)], "nothing written");
  assert.equal(await read(t), "UNKNOWN", "still unknown: the invalidate holds");
  // (an epoch from the future is no better)
  assert.deepEqual(await post(t, { ...chunk(3, 0, 1, true, T("11:44"), free), epoch: EPN(2) }), { status: 409, error: "stale_epoch" });
  // a seed prepared after it (epoch 1): readable again, its rows
  assert.equal((await post(t, { ...chunk(3, 0, 1, true, T("11:44"), free), epoch: EPN(1) })).status, 200);
  assert.equal(await read(t), "free");
  // the race: an invalidate between the sender's read and the write is caught by the write's own guard
  // (the first two batches are the schema's, for this new db object (contract 11: the tables, then the rollout's
  // check); the third is the put's)
  let n = 0;
  const raw = t.dbx, racy = { prepare: raw.prepare.bind(raw), batch: async (s) => { if (++n === 3) t.db.exec("UPDATE pr_ledger_c9_head SET epoch = epoch + 1, seeded = 0"); return raw.batch(s); } };
  assert.deepEqual(await AS.prLedgerPut(racy, AS.parsePrLedgerPut({ ...chunk(4, 0, 1, true, T("11:44"), [R]), base_gen: 3, from_at: C11_FROM, epoch: EPN(1), contract: 12 }, NOW), NOW), { error: "stale_epoch" });
  assert.equal(n, 3, "refused by the write, not the read before it");
  assert.equal(t.db.prepare("SELECT gen FROM pr_ledger_c9_head").get().gen, 3, "nothing written");
});

test("r3 review 08:09Z: an invalidate on an empty site opens epoch 1: a seed prepared before it (epoch 0) is refused", async () => {
  const t = await site();
  assert.equal((await post(t, { invalidate: true, reason: "hidden" })).answer.epoch, EPN(1));
  assert.deepEqual(await post(t, { ...chunk(1, 0, 1, true, T("11:40"), [R]), epoch: 0 }), { status: 409, error: "stale_epoch" });
  assert.equal(await read(t), "UNKNOWN");
  assert.equal((await post(t, { ...chunk(1, 0, 1, true, T("11:40"), [R]), epoch: EPN(1) })).status, 200);
  assert.equal(await read(t), "filing");
});

test("r3 review 08:09Z: a head created by 0011 alone (no epoch column) gets it on first use, as migration 0012 adds it", async () => {
  const { readFileSync } = await import("node:fs");
  const t = await site();
  t.db.exec(readFileSync(new URL("../migrations/submissions/0011_pr_ledger_c9.sql", import.meta.url), "utf8"));
  AS.resetPrLedgerSchema();
  assert.equal(t.db.prepare("PRAGMA table_info(pr_ledger_c9_head)").all().some((c) => c.name === "epoch"), false);
  assert.equal((await post(t, { probe: true })).answer.epoch, 0);
  assert.equal(t.db.prepare("PRAGMA table_info(pr_ledger_c9_head)").all().some((c) => c.name === "epoch"), true);
  assert.equal((await post(t, { invalidate: true, reason: "hidden" })).answer.epoch, EPN(1));
  // (a second isolate's first use: the column is there, nothing to add)
  AS.resetPrLedgerSchema();
  assert.equal((await post(t, { probe: true })).answer.epoch, EPN(1));
});

// --- c11: the receiver's fixes for the Codex + Neon review of the ledger pair (Julian, 19 Dec 2026, 20:12Z) -------------
const OLD = "0".repeat(39) + "1";   // (an ancestor of ENV: main rolled back to it)
const mainLoad = (commit, syncId, observedAt, added) => ({ commit, base: null, expect: "", expectSync: null, syncId, seq: 1, reset: true,
  more: false, observedAt, added, removed: [], facts: null });
const headOf = (t) => ({ ...t.db.prepare("SELECT seeded, epoch, next_part, invalid_reason FROM pr_ledger_c9_head WHERE k = 1").get() });

test("c11 P1-7 (Neon): a MERGED row not yet on the usable main holds its path whatever its filing time; an open one filed after the receipt does not", async () => {
  const t = await site();
  // (a's PR filed at 11:00, after the receipt (10:30), and merged: the merge will land a, so the receipt must not credit)
  const late = { ...R, filing_at: T("11:00") };
  assert.equal((await post(t, chunk(1, 0, 1, true, T("11:40"), [{ ...late, merged: true, blob: B }]))).status, 200);
  assert.equal(await read(t), "filing", "merged, main lacks a: held (it read free before c11)");
  t.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(A, "7".repeat(40));
  assert.equal(await read(t), "filing", "merged, main has a at another blob: held");
  t.db.prepare("UPDATE main_files SET blob = ? WHERE path = ?").run(B, A);
  assert.equal(await read(t), "free", "merged and on the usable main at its blob: released (path_on_main refuses it then)");
  t.db.prepare("DELETE FROM main_files WHERE path = ?").run(A);
  // (a merge that deleted a: none once the usable main lacks a)
  assert.equal((await post(t, chunk(2, 0, 1, true, T("11:41"), [{ ...late, merged: true, blob: null }]))).status, 200);
  assert.equal(await read(t), "free", "merged with blob null, main lacks a: released");
  // (an open PR filed after the receipt: not a filing for it, as before)
  assert.equal((await post(t, chunk(3, 0, 1, true, T("11:42"), [late]))).status, 200);
  assert.equal(await read(t), "free", "open, filed after the receipt");
  assert.equal((await post(t, chunk(4, 0, 1, true, T("11:43"), [R]))).status, 200);
  assert.equal(await read(t), "filing", "open, filed before the receipt");
});

test("c11 P1-2: main rewound (main_invalidate, then the full load of the older tip): the PR ledger is UNKNOWN in the same batch, until a seed of the new epoch", async () => {
  const t = await site();
  const store = new D1SubmitStore(t.dbx);
  // the PR's merge of a (blob B) is on main; the sender retired the row (no PR may still land a: filing null)
  t.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(A, B);
  assert.equal((await post(t, chunk(1, 0, 1, true, T("11:40"), [{ ...R, filing_at: null, pr: null }]))).status, 200);
  assert.equal(await read(t), "free");
  // main rolled back to OLD, observed after the record: the index invalidated, and the ledger with it
  const at = T("11:45");
  assert.equal(await store.mainInvalidate({ commit: ENV, gen: 3, main: OLD, observedAt: at }, NOW), "ok");
  assert.deepEqual(headOf(t), { seeded: 0, epoch: EPN(1), next_part: null, invalid_reason: "main-rewind" });
  // (a retry of the same invalidate: "ok", the ledger not reset again; a refused one, an older observation: nothing)
  assert.equal(await store.mainInvalidate({ commit: ENV, gen: 3, main: OLD, observedAt: at }, NOW), "ok");
  assert.equal(await store.mainInvalidate({ commit: ENV, gen: 3, main: OLD, observedAt: T("11:43") }, NOW), "base_mismatch");
  assert.equal(headOf(t).epoch, EPN(1), "one reset per invalidation");
  // the older tip loaded in full (a lacks: the merge is gone with the rewind)
  assert.equal(await store.mainSync(mainLoad(OLD, "sync-rewind-1", at, [{ path: STMT, blob: STMT_BLOB, normLen: null, addedAt: null }]), NOW), "ok");
  assert.deepEqual(headOf(t), { seeded: 0, epoch: EPN(2), next_part: null, invalid_reason: "main-reload" });
  assert.equal(await read(t), "UNKNOWN", "main usable again, a free on main: the retired row must not read free (it did before c11)");
  // (the full load retried: "ok", nothing reset again)
  assert.equal(await store.mainSync(mainLoad(OLD, "sync-rewind-1", at, [{ path: STMT, blob: STMT_BLOB, normLen: null, addedAt: null }]), NOW), "ok");
  assert.equal(headOf(t).epoch, EPN(2));
  // the sender: anything prepared before is stale (a delta of epoch 0, a seed of epoch 1); a seed of the new epoch, read
  // against this main (the PR's merged row, its merge not on it), makes the ledger readable again
  assert.deepEqual(await post(t, { ...chunk(2, 0, 1, false, T("11:44"), [], 1), epoch: 0 }), { status: 409, error: "stale_epoch" });
  assert.deepEqual(await post(t, { ...chunk(3, 0, 1, true, T("11:44"), []), epoch: EPN(1) }), { status: 409, error: "stale_epoch" });
  const p = (await post(t, { probe: true })).answer;
  assert.deepEqual([p.seeded, p.epoch, p.mainSha], [false, EPN(2), OLD]);
  assert.equal((await post(t, { ...chunk(3, 0, 1, true, T("11:44"), [{ ...R, merged: true, blob: B }]), epoch: EPN(2) })).status, 200);
  assert.equal(await read(t), "filing");
});

test("c11 P1-2: every full load resets the ledger in its own transaction; a refused chunk resets nothing; a site with no ledger yet gets an unseeded head (epoch 1)", async () => {
  const t = await site();
  const store = new D1SubmitStore(t.dbx);
  // (no ledger table yet: the full load creates the head, unseeded, epoch 1: a first seed read before it is refused)
  assert.equal(t.db.prepare("SELECT COUNT(*) AS n FROM sqlite_master WHERE name = 'pr_ledger_c9_head'").get().n, 0);
  assert.equal(await store.mainSync({ ...mainLoad(OLD, "sync-full-01", T("11:45"), []), expect: ENV }, NOW), "ok");
  assert.deepEqual(headOf(t), { seeded: 0, epoch: EPN(1), next_part: null, invalid_reason: "main-reload" });
  assert.deepEqual(await post(t, { ...chunk(1, 0, 1, true, T("11:44"), [R]), epoch: 0 }), { status: 409, error: "stale_epoch" });
  assert.equal((await post(t, { ...chunk(1, 0, 1, true, T("11:44"), [R]), epoch: EPN(1) })).status, 200);
  assert.equal(await read(t), "filing");
  // a full load that does not apply (an older observation than the record's): base_mismatch, the ledger untouched
  assert.equal(await store.mainSync({ ...mainLoad(ENV, "sync-full-02", T("11:30"), []), expect: OLD }, NOW), "base_mismatch");
  assert.deepEqual(headOf(t), { seeded: 1, epoch: EPN(1), next_part: null, invalid_reason: "main-reload" });
  assert.equal(await read(t), "filing");
  // a delta (not a full load; here one that keeps OLD and adds a file): the ledger untouched
  assert.equal(await store.mainSync({ ...mainLoad(OLD, "sync-delta-1", T("11:45"), [{ path: "statements/s2.lean", blob: B, normLen: null, addedAt: null }]),
    reset: false, base: OLD, expect: null }, NOW), "ok");
  assert.equal(headOf(t).seeded, 1);
  // a full load while a seed is in flight (part 0 of 2 staged): that seed is dead (staged rows dropped, its last part
  // stale_epoch), the ledger unknown
  assert.equal((await post(t, { ...chunk(2, 0, 2, true, null, [{ ...R, path: "proofs/z.lean" }]), epoch: EPN(1) })).status, 200);
  assert.equal(t.db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_stage").get().n, 1);
  assert.equal(await store.mainSync({ ...mainLoad(OLD, "sync-full-03", T("11:45"), []), expect: OLD }, NOW), "ok");
  assert.deepEqual(headOf(t), { seeded: 0, epoch: EPN(2), next_part: null, invalid_reason: "main-reload" });
  assert.equal(t.db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_stage").get().n, 0, "the seed in flight: its staged rows dropped");
  assert.deepEqual(await post(t, { ...chunk(2, 1, 2, true, T("11:44"), []), epoch: EPN(1) }), { status: 409, error: "stale_epoch" });
  assert.equal(await read(t), "UNKNOWN");
});

test("c11 P2: isoOk is strict: only ISO 8601 UTC with milliseconds that round-trips (a rolled-over date or time is refused)", () => {
  const ok = (filing_at, through_at = T("11:40")) => AS.parsePrLedgerPut({ ...chunk(1, 0, 1, true, through_at, [{ ...R, filing_at }]), base_gen: 0, from_at: C11_FROM, epoch: 0, contract: 12 }, NOW);
  assert.ok(ok(T("10:00")), "canonical");
  assert.ok(ok("2024-02-29T10:00:00.000Z"), "a real leap day");
  for (const bad of ["2026-02-30T10:00:00.000Z", "2026-02-29T10:00:00.000Z", "2026-11-31T10:00:00.000Z", "2026-12-18T24:00:00.000Z",
    "2026-12-18T10:60:00.000Z", "2026-12-18T10:00:00Z", "2026-12-18T10:00:00.000+00:00", "2026-12-18T10:00Z", "2026-12-18T10:00:00.0000Z",
    "2026-12-18t10:00:00.000z", " 2026-12-18T10:00:00.000Z"]) {
    assert.equal(ok(bad), null, `filing_at ${bad}`);
  }
  for (const bad of ["2026-11-31T10:00:00.000Z", "2026-12-17T24:00:00.000Z", "2026-12-18T11:40:00Z"]) assert.equal(ok(T("10:00"), bad), null, `through_at ${bad}`);
});

test("c11 P2: a seed's replace deletes the other generations' rows PR_LEDGER_MAX_ROWS a batch, by the gen index; completes only when none is left; a cut resumes", async () => {
  const t = await site();
  const N = 4500, M = AS.PR_LEDGER_MAX_ROWS;
  const rows = Array.from({ length: N }, (_, i) => ({ ...R, path: `proofs/p${String(i).padStart(5, "0")}.lean` }));
  for (let p = 0; p < 3; p++) {
    assert.equal((await post(t, { ...chunk(1, p, 3, true, p === 2 ? T("11:40") : null, rows.slice(p * 2000, (p + 1) * 2000)), epoch: 0 })).status, 200);
  }
  assert.equal(t.db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_rows").get().n, N);
  // the index, and the delete's plan through it
  assert.equal(t.db.prepare("SELECT COUNT(*) AS n FROM sqlite_master WHERE type = 'index' AND name = 'pr_ledger_c9_rows_gen'").get().n, 1);
  const plan = t.db.prepare(`EXPLAIN QUERY PLAN SELECT path FROM pr_ledger_c9_rows WHERE (gen < ?1 OR gen > ?1) LIMIT ${M}`).all(2).map((x) => x.detail).join(" | ");
  assert.match(plan, /USING INDEX pr_ledger_c9_rows_gen/, plan);
  // a new seed (gen 2: a only, in two parts): each batch deletes at most M old rows; the request is cut after its 2nd
  const old = () => t.db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_rows WHERE gen != 2").get().n;
  const drops = [];
  let cut = false, n = 0;
  const raw = t.dbx;
  const dbx = { prepare: raw.prepare.bind(raw), batch: async (s) => {
    const before = old(), r = await raw.batch(s); drops.push(before - old());
    if (cut && ++n === 2) throw new Error("request cut short");
    return r;
  } };
  const put = async (body) => { const p = AS.parsePrLedgerPut({ ...body, contract: 12 }, NOW); return AS.prLedgerPut(dbx, p, NOW); };
  // (contract 11: a seed on doneGen 1, from_at on its final chunk)
  assert.equal((await put({ ...chunk(2, 0, 2, true, null, []), base_gen: 1, from_at: null, epoch: 0 })).applied, 0);
  cut = true; n = 0; drops.length = 0;
  await assert.rejects(put({ ...chunk(2, 1, 2, true, T("11:44"), [R]), base_gen: 1, from_at: C11_FROM, epoch: 0 }), /cut short/);
  assert.ok(drops.every((d) => d <= M), `each batch deletes at most ${M}: ${drops}`);
  assert.equal(old(), N - 2 * M, "two pieces deleted, the rest left");
  const mid = (await post(t, { probe: true })).answer;
  assert.deepEqual([mid.gen, mid.doneGen, mid.seeded], [2, 1, true], "publishing: not complete");
  assert.equal(await read(t), "UNKNOWN", "nothing read while the seed is publishing");
  // the same final chunk again: resumes, deletes the rest, completes
  cut = false; drops.length = 0;
  const done = await put({ ...chunk(2, 1, 2, true, T("11:44"), [R]), base_gen: 1, from_at: C11_FROM, epoch: 0 });
  assert.deepEqual([done.gen, done.doneGen, done.seeded], [2, 2, true]);
  assert.ok(drops.every((d) => d <= M), `each batch deletes at most ${M}: ${drops}`);
  assert.equal(old(), 0, "every row of gen 1 gone");
  assert.deepEqual(t.db.prepare("SELECT path, gen FROM pr_ledger_c9_rows").all().map((x) => ({ ...x })), [{ path: A, gen: 2 }]);
  assert.equal(await read(t), "filing");
});

test("c11: the PR ledger's DDL in lib/submitstore.ts (main reset) and lib/acceptshadow.ts agree; migration 0016 and the code agree on the gen index", async () => {
  const { readFileSync } = await import("node:fs");
  const SS = await import("../lib/submitstore.ts");
  const norm = (s) => s.replace(/\s+/g, " ").trim();
  assert.equal(norm(SS.PR_LEDGER_HEAD_DDL), norm(AS.PR_LEDGER_SCHEMA.find((s) => s.includes("pr_ledger_c9_head"))));
  assert.equal(norm(SS.PR_LEDGER_STAGE_DDL), norm(AS.PR_LEDGER_SCHEMA.find((s) => s.includes("TABLE IF NOT EXISTS pr_ledger_c9_stage"))));
  const mig = (n) => readFileSync(new URL(`../migrations/submissions/${n}`, import.meta.url), "utf8");
  const idx = (sqls) => { const db = new DatabaseSync(":memory:"); for (const q of sqls) db.exec(q); return db.prepare("SELECT type, name, tbl_name, sql FROM sqlite_master WHERE tbl_name LIKE 'pr_ledger_c9%' ORDER BY name").all().map((x) => ({ ...x })); };
  assert.deepEqual(idx([mig("0011_pr_ledger_c9.sql"), mig("0012_pr_ledger_epoch.sql"), mig("0016_pr_ledger_rows_gen.sql")]).filter((x) => x.type === "index"),
    idx(AS.PR_LEDGER_SCHEMA).filter((x) => x.type === "index"));
  assert.ok(idx(AS.PR_LEDGER_SCHEMA).some((x) => x.name === "pr_ledger_c9_rows_gen"));
});
