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
/** One request: {status, answer | error}. */
async function post(t, body, now = NOW) {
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
    if (HAS_EPOCH) assert.equal(r.answer.epoch, 1, "the invalidate's epoch");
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
  assert.deepEqual([inv.answer.epoch, inv.answer.seeded], [1, false]);
  // the late parts of that seed, and a whole new seed prepared under epoch 0: refused, nothing written
  assert.deepEqual(await post(t, { ...chunk(2, 1, 2, true, T("11:44"), []), epoch: e0 }), { status: 409, error: "stale_epoch" });
  assert.deepEqual(await post(t, { ...chunk(3, 0, 1, true, T("11:44"), free), epoch: e0 }), { status: 409, error: "stale_epoch" });
  const st = (await post(t, { probe: true })).answer;
  assert.deepEqual([st.gen, st.doneGen, st.seeded, st.epoch], [2, 1, false, 1], "nothing written");
  assert.equal(await read(t), "UNKNOWN", "still unknown: the invalidate holds");
  // (an epoch from the future is no better)
  assert.deepEqual(await post(t, { ...chunk(3, 0, 1, true, T("11:44"), free), epoch: 2 }), { status: 409, error: "stale_epoch" });
  // a seed prepared after it (epoch 1): readable again, its rows
  assert.equal((await post(t, { ...chunk(3, 0, 1, true, T("11:44"), free), epoch: 1 })).status, 200);
  assert.equal(await read(t), "free");
  // the race: an invalidate between the sender's read and the write is caught by the write's own guard
  // (the first batch is the schema's, for this new db object; the second is the put's)
  let n = 0;
  const raw = t.dbx, racy = { prepare: raw.prepare.bind(raw), batch: async (s) => { if (++n === 2) t.db.exec("UPDATE pr_ledger_c9_head SET epoch = epoch + 1, seeded = 0"); return raw.batch(s); } };
  assert.deepEqual(await AS.prLedgerPut(racy, AS.parsePrLedgerPut({ ...chunk(4, 0, 1, true, T("11:44"), [R]), epoch: 1 }, NOW), NOW), { error: "stale_epoch" });
  assert.equal(n, 2, "refused by the write, not the read before it");
  assert.equal(t.db.prepare("SELECT gen FROM pr_ledger_c9_head").get().gen, 3, "nothing written");
});

test("r3 review 08:09Z: an invalidate on an empty site opens epoch 1: a seed prepared before it (epoch 0) is refused", async () => {
  const t = await site();
  assert.equal((await post(t, { invalidate: true, reason: "hidden" })).answer.epoch, 1);
  assert.deepEqual(await post(t, { ...chunk(1, 0, 1, true, T("11:40"), [R]), epoch: 0 }), { status: 409, error: "stale_epoch" });
  assert.equal(await read(t), "UNKNOWN");
  assert.equal((await post(t, { ...chunk(1, 0, 1, true, T("11:40"), [R]), epoch: 1 })).status, 200);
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
  assert.equal((await post(t, { invalidate: true, reason: "hidden" })).answer.epoch, 1);
  // (a second isolate's first use: the column is there, nothing to add)
  AS.resetPrLedgerSchema();
  assert.equal((await post(t, { probe: true })).answer.epoch, 1);
});
