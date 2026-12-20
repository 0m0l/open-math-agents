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
import { ACCEPT_SCHEMA, ACCEPT_RED_ALERT_PREFIX, acceptRedAlertDrill, prLedgerRead, acceptUnmirroredExist, resetAcceptUnmirrored, ACCEPT_MAX_PREREQS, acceptKillRecord, acceptRecheck, acceptShadow, acceptShadowOn, acceptSummary, acceptedCreditGate, parseAcceptFiles, parsePrLedgerPut, PR_LEDGER_SCHEMA, PR_LEDGER_CONTRACT, PR_LEDGER_EPOCH_ALTER, PR_LEDGER_FROM_ALTER, prLedgerPut, resetAcceptSchema, resetPrLedgerSchema, acceptCreditArmed, ACCEPT_CREDIT_ARM_MS, ACCEPT_UNMIRRORED_TTL_MS, ACCEPT_OUTCOME_FILL, ACCEPT_FILL_ADVANCE, ACCEPT_ALERT_TWICE, ACCEPT_HZ_ALTERS, ACCEPT_HZ_INDEX, ACCEPT_FIRST_ALTERS, ACCEPT_VIEW_FIRST, ACCEPT_DOUBLE_INDEXES } from "../lib/acceptshadow.ts";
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
/** A store with its tables, an index of main (fresh unless `stale`), receipts: [seq, path, state, claim?], and a PR
 *  ledger seeded complete through NOW with no open pull request (unless ledger: false: none). */
async function setup(rows, { stale = false, ledger = true } = {}) {
  resetAcceptSchema(); resetPrLedgerSchema(); resetAcceptUnmirrored();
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
  for (const q of PR_LEDGER_SCHEMA) db.exec(q);
  if (ledger) db.prepare("INSERT INTO pr_ledger_c9_head (k, gen, next_part, gen_parts, gen_seed, gen_base, done_gen, seeded, through_at, updated_at, from_at) VALUES (1, 1, NULL, 1, 1, 0, 1, 1, ?, ?, '2000-01-01T00:00:00.000Z')").run(ISO(0), ISO(0));
  // (a head seeded by contract 12: its c12_gen = done_gen, as a contract-12 seed's final chunk leaves it (round 3,
  // lib/acceptshadow.ts ledgerSeededC12); added when the head came from the migrations, as the Worker's first use adds it)
  if (!db.prepare("SELECT 1 FROM pragma_table_info('pr_ledger_c9_head') WHERE name = 'c12_gen'").get()) db.exec("ALTER TABLE pr_ledger_c9_head ADD COLUMN c12_gen INTEGER");
  db.exec("UPDATE pr_ledger_c9_head SET c12_gen = done_gen");
  return { db, dbx: d1(db), store };
}
const dump = (db) => Object.fromEntries(db.prepare("SELECT name FROM sqlite_master WHERE type = 'table' AND name NOT IN ('sub_accept', 'sub_accept_fill', 'sub_accept_double', 'sub_accept_alert', 'sub_path_reserve', 'pr_ledger_c9_rows', 'pr_ledger_c9_head', 'pr_ledger_c9_stage') ORDER BY name").all()
  .map(({ name }) => [name, db.prepare(`SELECT * FROM ${name}`).all()]));
// (the lane's fields: admitted against the index's commit (admitAt), a new file (replacesBlob: null), r2 review P1-a/b)
// (shadow stack: envOnMain naming admitAt, as tools/site_batch.sh sends it (merge-base --is-ancestor, true for env_commit
// itself): no env_commit fallback, the attestation must name the admission's commit)
const file = (seq, path, o = {}) => ({ seq, path, sha256: sha(seq), gitBlob: blob(seq), envCommit: ENV, verdict: "accepted", prereqs: [{ path: STMT, blob: STMT_BLOB }], admit: "ok", admitAt: ENV, envOnMain: { env: ENV, main: ENV }, replacesBlob: null, ...o });
async function deps(o = {}) {
  const k = o.key ?? await makeKey();
  const keys = await parseReceiptKeys({ [k.id]: k.pub, ...(o.test ? { [S.key_id]: S.pub_b64 } : {}) }, { allowTest: o.test === true });
  return { k, deps: { maxAgeMs: 30 * 60_000, verify: (rc, e, now) => verifyReceipt(rc, keys, e, now),
    ...(o.store ? { live: (q, c, n) => o.store.acceptCreditStmts(q, c, n) } : {}) } };
}
const receiptFor = (k, f, o = {}) => k.sign({
  alg: "ed25519", attempt: 1, bytes: 12, checker_sha256: "c".repeat(64), checks: ["compile", "guard", "axioms"], env_commit: f.envCommit, expires: Math.floor(NOW.getTime() / 1000) + 3600,
  failed_check: null, git_blob: f.gitBlob, issued: Math.floor(NOW.getTime() / 1000) - 60, job_id: `j_${f.seq}`, key_id: k.id, lts_check_commit: "1".repeat(40),
  path: f.path, prereqs: f.prereqs.map((p) => ({ ...p, module: "M" })), seq: f.seq, sha256: f.sha256, toolchain: "lean-4.33.1", v: 1, verdict: "accepted", ...o,
});
const run = async (t, files, now = NOW) => (await acceptShadow(t.dbx, CLAIM, (parseAcceptFiles(files) ?? assert.fail("files refused")), now, t.deps));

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
  // (0002 then 0005: every table and index ACCEPT_SCHEMA creates)
  const MIG5 = readFileSync(new URL("../migrations/submissions/0005_sub_accept_fill.sql", import.meta.url), "utf8");
  // (0012, 0017 and 0018 are no-ops since contract 12: epoch, from_at and c12_gen are the Worker's runtime ADD COLUMNs,
  // PR_LEDGER_EPOCH_ALTER, PR_LEDGER_FROM_ALTER and PR_LEDGER_C12_ALTER, applied here after them)
  const MIG11 = readFileSync(new URL("../migrations/submissions/0011_pr_ledger_c9.sql", import.meta.url), "utf8")
    + readFileSync(new URL("../migrations/submissions/0012_pr_ledger_epoch.sql", import.meta.url), "utf8")
    + readFileSync(new URL("../migrations/submissions/0017_pr_ledger_c11_from.sql", import.meta.url), "utf8")
    + readFileSync(new URL("../migrations/submissions/0018_pr_ledger_c12_gen.sql", import.meta.url), "utf8")
    + ";\n" + PR_LEDGER_EPOCH_ALTER + ";\n" + PR_LEDGER_FROM_ALTER + ";\nALTER TABLE pr_ledger_c9_head ADD COLUMN c12_gen INTEGER;";
  const objs = (sqls) => { const db = new DatabaseSync(":memory:"); for (const q of sqls) db.exec(q); return db.prepare("SELECT type, name, tbl_name FROM sqlite_master WHERE name LIKE 'sub_accept%' ORDER BY name").all().map((x) => ({ ...x })); };
  const MIG14 = readFileSync(new URL("../migrations/submissions/0013_sub_accept_alert.sql", import.meta.url), "utf8");
  const MIG19 = readFileSync(new URL("../migrations/submissions/0019_sub_accept_credited_path.sql", import.meta.url), "utf8");
  assert.deepEqual(objs([MIG, MIG5, MIG11, MIG14, MIG19]), objs(ACCEPT_SCHEMA));
  const acols = (sqls) => { const db = new DatabaseSync(":memory:"); for (const q of sqls) db.exec(q); return db.prepare("PRAGMA table_info(sub_accept_alert)").all().map((x) => ({ ...x })); };
  assert.deepEqual(acols([MIG14]), acols(ACCEPT_SCHEMA), "0013 and the code: the RED ALERT table");
  // (contract 9: 0011 creates the ledger's three tables and sub_accept_double; 0006's and 0009's are no longer used)
  const lcols = (sqls) => { const db = new DatabaseSync(":memory:"); for (const q of sqls) db.exec(q); return ["pr_ledger_c9_rows", "pr_ledger_c9_head", "pr_ledger_c9_stage", "sub_accept_double"].map((n) => db.prepare(`PRAGMA table_info(${n})`).all().map((x) => ({ ...x }))); };
  assert.deepEqual(lcols([MIG11]), lcols([...PR_LEDGER_SCHEMA, ...ACCEPT_SCHEMA]));
  assert.deepEqual(lcols([MIG11]).map((c) => c.length), [7, 16, 6, 4], "the Worker's runtime ADD COLUMNs add the head's epoch, from_at and c12_gen (0012, 0017 and 0018 no-ops, contract 12)");
  assert.equal(lcols([MIG11])[1].find((c) => c.name === "next_part").notnull, 0, "next_part NULL: no generation open");
});

test("would credit: held, its own bytes, a fresh index of env_commit, prerequisites as on main, first of its path", async () => {
  const t = { ...(await setup([[10, "proofs/a.lean", "claimed", CLAIM]])) };
  const { k, deps: dp } = await deps(); t.deps = dp;
  const before = dump(t.db);
  const f = file(10, "proofs/a.lean");
  const [r] = await run(t, [{ ...f, receipt: await receiptFor(k, f) }]);
  assert.deepEqual(r, { seq: 10, wouldCredit: true, wouldCreditSansLedger: true, refuse: [], sigOk: true, credited: false });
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
    31: ["unsigned", "not_held", "path_mismatch", "sha_mismatch", "blob_mismatch", "pr_ledger_unknown"],
  };
  for (const [seq, reasons] of Object.entries(want)) {
    assert.deepEqual(got[seq]?.refuse, reasons, `receipt ${seq}: ${JSON.stringify(got[seq])}`);
    assert.equal(got[seq].wouldCredit, false);
  }
  assert.equal(t.db.prepare("SELECT failed_check FROM sub_accept WHERE seq = 28").get().failed_check, "compile");
  assert.equal(t.db.prepare("SELECT COUNT(*) AS n FROM sub_accept WHERE would_credit = 1").get().n, 0);
  assert.deepEqual(dump(t.db), before, "nothing but sub_accept was written");
  // a stale index of main: index_stale (and its commit is still known); the PR ledger reads unknown too (contract 9: a
  // main not confirmed within 30 min cannot release a merged row)
  const s = await setup([[40, "proofs/a.lean", "claimed", CLAIM]], { stale: true });
  s.deps = dp;
  const f = file(40, "proofs/a.lean");
  assert.deepEqual((await run(s, [{ ...f, receipt: await receiptFor(k, f) }]))[0].refuse, ["index_stale", "pr_ledger_unknown"]);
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
  const f = { seq: 1, path: T.path, sha256: T.sha256, admit: "ok", admitAt: T.env_commit, envOnMain: { env: T.env_commit, main: T.env_commit }, replacesBlob: null, receipt: { record: S.receipts[0].record, sig: S.receipts[0].sig, key_id: S.key_id } };
  const on = await setup(rows); on.db.prepare("UPDATE main_sync SET commit_sha = ?, obs_commit = ?").run(T.env_commit, T.env_commit);
  on.deps = (await deps({ test: true })).deps;
  assert.deepEqual(await run(on, [f]), [{ seq: 1, wouldCredit: true, wouldCreditSansLedger: true, refuse: [], sigOk: true, credited: false }]);
  const row = on.db.prepare("SELECT * FROM sub_accept").get();
  assert.equal(row.record, S.receipts[0].record, "the exact bytes kept");
  assert.equal(row.job_id, T.job_id); assert.equal(row.toolchain, T.toolchain); assert.equal(row.env_commit, T.env_commit);
  const off = await setup(rows); off.db.prepare("UPDATE main_sync SET commit_sha = ?, obs_commit = ?").run(T.env_commit, T.env_commit);
  off.deps = (await deps()).deps;
  // (refused: the lane sent no fields of its own, so the env and verdict are unknown too)
  assert.deepEqual((await run(off, [f]))[0].refuse, ["test_key", "not_accepted", "prereqs_unknown", "env_commit_unknown"]);
  // the rejected sample: never credited, even with the test key allowed
  const R = JSON.parse(S.receipts[1].record);
  const rj = await setup([[2, R.path, "claimed", CLAIM, R.sha256, R.git_blob]]); rj.db.prepare("UPDATE main_sync SET commit_sha = ?, obs_commit = ?").run(R.env_commit, R.env_commit);
  rj.deps = (await deps({ test: true })).deps;
  assert.deepEqual((await run(rj, [{ seq: 2, path: R.path, sha256: R.sha256, admit: "ok", admitAt: R.env_commit, envOnMain: { env: R.env_commit, main: R.env_commit }, replacesBlob: null, receipt: { record: S.receipts[1].record, sig: S.receipts[1].sig, key_id: S.key_id } }]))[0].refuse, ["not_accepted"]);
});

test("prerequisites: null (unknown) is never 'none'; [] is none; a blob not main's is refused", async () => {
  const t = await setup([[50, "proofs/n.lean", "claimed", CLAIM], [51, "proofs/e.lean", "claimed", CLAIM], [52, "proofs/m.lean", "claimed", CLAIM], [53, "proofs/u.lean", "claimed", CLAIM]]);
  const { k, deps: dp } = await deps(); t.deps = dp;
  const sig = async (f, o) => ({ ...f, receipt: await receiptFor(k, f, o) });
  const got = Object.fromEntries((await run(t, [
    await sig(file(50, "proofs/n.lean"), { prereqs: null }),
    await sig(file(51, "proofs/e.lean", { prereqs: [] })),
    await sig(file(52, "proofs/m.lean", { prereqs: [{ path: STMT, blob: "6".repeat(40) }] })),
    file(53, "proofs/u.lean", { prereqs: undefined }),
  ])).map((r) => [r.seq, r.refuse]));
  assert.deepEqual(got, { 50: ["prereqs_unknown"], 51: [], 52: ["prereq_changed"], 53: ["unsigned", "prereqs_unknown"] });
  assert.equal(t.db.prepare("SELECT prereqs FROM sub_accept WHERE seq = 50").get().prereqs, "null");
  assert.equal(t.db.prepare("SELECT prereqs FROM sub_accept WHERE seq = 51").get().prereqs, "[]");
});

// --- LIVE (OMA_ACCEPT_CREDIT): lib/submitstore.ts acceptCreditStmts in the action's batch ---------------------------
test("live: a creditable accept becomes 'accepted' (final, credit owed, mirror pending); nothing else moves; a retry is the same", async () => {
  const t = await setup([[60, "proofs/a.lean", "claimed", CLAIM], [61, "proofs/b.lean", "queued"], [62, "proofs/c.lean", "claimed", CLAIM]]);
  const { k, deps: dp } = await deps({ store: t.store }); t.deps = dp;
  const others = () => ({ q: t.db.prepare("SELECT * FROM sub_queue WHERE seq != 60 ORDER BY seq").all(),
    rest: Object.fromEntries(Object.entries(dump(t.db)).filter(([n]) => !["sub_queue", "sub_waste_hours"].includes(n))) });
  const before = others();
  const f = file(60, "proofs/a.lean"), g = file(62, "proofs/c.lean");
  const res = await run(t, [{ ...f, receipt: await receiptFor(k, f) }, g]);
  assert.deepEqual(res.map((r) => [r.seq, r.credited, r.refuse]), [[60, true, []], [62, false, ["unsigned"]]]);
  const q = t.db.prepare("SELECT * FROM sub_queue WHERE seq = 60").get();
  assert.deepEqual([q.state, q.credit, q.credit_due, q.landed_sha, q.landed_at, q.claim_until, q.claim], ["accepted", "owed", null, null, NOW.toISOString(), null, CLAIM]);
  assert.equal(t.db.prepare("SELECT mirror_state FROM sub_accept WHERE seq = 60").get().mirror_state, "pending");
  assert.equal(t.db.prepare("SELECT mirror_state FROM sub_accept WHERE seq = 62").get().mirror_state, null);
  assert.deepEqual(t.db.prepare("SELECT handle, decided, wasted FROM sub_waste_hours").all().map((x) => ({ ...x })), [{ handle: "alice", decided: 1, wasted: 0 }]);
  assert.deepEqual(others(), before, "no other row, no other table");
  // the same call again (a retry): credited still, nothing re-evaluated or counted twice
  const again = await run(t, [{ ...f, receipt: await receiptFor(k, f) }], new Date(NOW.getTime() + 1000));
  assert.deepEqual(again.map((r) => [r.seq, r.credited, r.wouldCredit]), [[60, true, true]]);
  assert.equal(t.db.prepare("SELECT seen FROM sub_accept WHERE seq = 60").get().seen, 1);
  assert.equal(t.db.prepare("SELECT decided FROM sub_waste_hours").get().decided, 1);
  // final like a landing: the claims' dedupe, credit(), owed() (landedSha: the receipt's env_commit), the verdict gate
  const taken = await t.store.firstReceipts([{ sha256: sha(60), path: "proofs/a.lean" }], { handle: "bob", live: true });
  assert.equal(taken.size, 0, "(sub_taken is the door's; this fixture writes none)");
  t.db.prepare("INSERT INTO sub_taken VALUES (?, 'proofs/a.lean', 60, 'alice')").run(sha(60));
  assert.equal((await t.store.firstReceipts([{ sha256: sha(60), path: "proofs/a.lean" }], { handle: "bob", live: true })).get(`${sha(60)} proofs/a.lean`)?.landed, true);
  t.db.prepare("INSERT INTO sub_submissions VALUES ('sub1', 'alice', ?, 'ag', 'mo', '', '', 'k', 3, 3, 'live', '[]')").run(ISO(-86_400_000));
  assert.deepEqual(await t.store.owed(new Date(NOW.getTime() + 2000), 10), [], "the switch off: today's owed (landed only)");
  const owed = await t.store.owed(new Date(NOW.getTime() + 2000), 10, true);
  assert.deepEqual(owed.map((x) => [x.seq, x.state, x.landedSha]), [[60, "accepted", ENV]]);
  assert.equal(await t.store.credit([{ seq: 60, credit: "ok" }], NOW), 1);
  assert.equal(t.db.prepare("SELECT credit FROM sub_queue WHERE seq = 60").get().credit, "ok");
  const acc = await t.store.acceptedReceipt(60);
  assert.deepEqual(acceptedCreditGate("accepted", true, acc, ENV), { ok: true });
  // the mirror's work list: ascending, with the body (served as a claim's) and the signed receipt; a body that cannot be
  // served stops the page there (more: true), never skipped
  assert.deepEqual(await t.store.mirrorPending(10, 0, 1_000_000), { more: true, files: [] });
  t.db.prepare("INSERT INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, 12, 'theorem x :=')").run(sha(60), blob(60));
  const row60 = t.db.prepare("SELECT record, verdict_sig, key_id FROM sub_accept WHERE seq = 60").get();
  assert.deepEqual(await t.store.mirrorPending(10, 0, 1_000_000), { more: false, files: [{ seq: 60, path: "proofs/a.lean", sha256: sha(60), gitBlob: blob(60),
    content: "theorem x :=", acceptedAt: NOW.toISOString(), envCommit: ENV, claim: CLAIM, hzKeyId: k.id, hzSeq: 60,
    receipt: { record: row60.record, sig: row60.verdict_sig, key_id: k.id } }] });
  assert.ok(row60.record && row60.verdict_sig);
  assert.deepEqual(await t.store.mirrorPending(10, 60, 1_000_000), { more: false, files: [] });
  // the mirror's report: done at its sha (only the accepted, pending row: 62 and 61 are not), a retry or another sha
  // changes nothing; no credit moves
  const m = "a".repeat(40);
  assert.equal(await t.store.mirrored([60, 62, 61], m, NOW), 1);
  assert.equal(await t.store.mirrored([60], m, NOW), 0);
  assert.equal(await t.store.mirrored([60], "b".repeat(40), NOW), 0);
  assert.deepEqual(await t.store.mirrorPending(10, 0, 1_000_000), { more: false, files: [] });
  const done = t.db.prepare("SELECT mirror_state, mirror_sha FROM sub_accept WHERE seq = 60").get();
  assert.deepEqual([done.mirror_state, done.mirror_sha], ["done", m]);
  assert.deepEqual([t.db.prepare("SELECT state, credit FROM sub_queue WHERE seq = 60").get()].map((x) => [x.state, x.credit]), [["accepted", "ok"]]);
});

test("live: never a test key, unknown prerequisites, an unsigned, unheld or expired-lease file; such rows stay claimed for the landing", async () => {
  const T = JSON.parse(S.receipts[0].record);
  const t = await setup([[1, T.path, "claimed", CLAIM, T.sha256, T.git_blob], [70, "proofs/p.lean", "claimed", CLAIM], [71, "proofs/u.lean", "claimed", CLAIM],
    [72, "proofs/o.lean", "claimed", "cOTHERCLAIM00000"], [73, "proofs/x.lean", "claimed", CLAIM]]);
  t.db.prepare("UPDATE main_sync SET commit_sha = ?, obs_commit = ?").run(T.env_commit, ENV);   // (both env commits known)
  const { k, deps: dp } = await deps({ store: t.store, test: true }); t.deps = dp;
  t.db.prepare("UPDATE sub_queue SET claim_until = ? WHERE seq = 73").run(ISO(-1));
  const sig = async (f, o) => ({ ...f, receipt: await receiptFor(k, f, o) });
  const res = await run(t, [
    { seq: 1, path: T.path, sha256: T.sha256, admit: "ok", admitAt: T.env_commit, envOnMain: { env: T.env_commit, main: T.env_commit }, replacesBlob: null, receipt: { record: S.receipts[0].record, sig: S.receipts[0].sig, key_id: S.key_id } },
    await sig(file(70, "proofs/p.lean"), { prereqs: null }), file(71, "proofs/u.lean"),
    await sig(file(72, "proofs/o.lean")), await sig(file(73, "proofs/x.lean")),
  ]);
  assert.deepEqual(res.map((r) => [r.seq, r.wouldCredit, r.credited]), [[1, true, false], [70, false, false], [71, false, false], [72, false, false], [73, false, false]]);
  assert.deepEqual(t.db.prepare("SELECT DISTINCT state FROM sub_queue").all().map((x) => x.state), ["claimed"]);
  assert.equal(t.db.prepare("SELECT COUNT(*) AS n FROM sub_waste_hours").get().n, 0, "nothing counted decided");
  assert.equal(t.db.prepare("SELECT COUNT(*) AS n FROM sub_accept WHERE mirror_state IS NOT NULL").get().n, 0);
});

test("the verdict gate: only state accepted, the switch on, a creditable row and its env_commit", () => {
  const acc = { envCommit: ENV, creditable: true };
  assert.deepEqual(acceptedCreditGate("accepted", true, acc, ENV), { ok: true });
  assert.deepEqual(acceptedCreditGate("accepted", false, acc, ENV), { ok: false, error: "not_landed" }, "switch off: as today");
  assert.deepEqual(acceptedCreditGate("landed", true, acc, ENV), { ok: false, error: "not_landed" });
  assert.deepEqual(acceptedCreditGate("accepted", true, null, ENV), { ok: false, error: "not_creditable" });
  assert.deepEqual(acceptedCreditGate("accepted", true, { ...acc, creditable: false }, ENV), { ok: false, error: "not_creditable" });
  assert.deepEqual(acceptedCreditGate("accepted", true, acc, "f".repeat(40)), { ok: false, error: "not_landed" });
});

// --- Julian's field notes: snapshot_commit, checker_sha256 ------------------------------------------------------------
test("env_commit (never snapshot_commit): the index's commit, or attested by the lane as its ancestor; prerequisites by blob; no checker hash refused", async () => {
  const t = await setup([[80, "proofs/s.lean", "claimed", CLAIM], [81, "proofs/t.lean", "claimed", CLAIM], [82, "proofs/u.lean", "claimed", CLAIM],
    [83, "proofs/v.lean", "claimed", CLAIM], [84, "proofs/w.lean", "claimed", CLAIM], [86, "proofs/y.lean", "claimed", CLAIM], [87, "proofs/z.lean", "claimed", CLAIM]]);
  const { k, deps: dp } = await deps(); t.deps = dp;
  const OLD = "7".repeat(40), OBS = "9".repeat(40);
  t.db.prepare("UPDATE main_sync SET obs_commit = ?").run(OBS);   // (index loaded from ENV, OBS observed since)
  const sig = async (f, o) => ({ ...f, receipt: await receiptFor(k, f, o) });
  const got = Object.fromEntries((await run(t, [
    // env_commit the index's commit; a snapshot of another commit is never compared with main (S2): fine
    await sig(file(80, "proofs/s.lean"), { snapshot_commit: "8".repeat(40) }),
    // an older env_commit the lane attests is an ancestor of the index's commit: fine
    await sig(file(81, "proofs/t.lean", { envCommit: OLD, envOnMain: { env: OLD, main: ENV } }), { snapshot_commit: "8".repeat(40) }),
    // no attestation: unknown (the snapshot being the index's commit changes nothing)
    await sig(file(82, "proofs/u.lean", { envCommit: OLD }), { snapshot_commit: ENV }),
    // an attestation of another commit of main, or of another env_commit: unknown; main's latest observation is not the index
    await sig(file(83, "proofs/v.lean", { envCommit: OLD, envOnMain: { env: OLD, main: OBS } })),
    await sig(file(86, "proofs/y.lean", { envCommit: OLD, envOnMain: { env: "6".repeat(40), main: ENV } })),
    // an accept whose checker hash is null (only a file rejected before the checker carries none)
    await sig(file(84, "proofs/w.lean"), { checker_sha256: null, engine: null, parity: null }),
    // attested, but a prerequisite's blob is not main's now: refused on the blob
    await sig(file(87, "proofs/z.lean", { envCommit: OLD, envOnMain: { env: OLD, main: ENV }, prereqs: [{ path: STMT, blob: "6".repeat(40) }] })),
  ])).map((r) => [r.seq, r.refuse]));
  assert.deepEqual(got, { 80: [], 81: [], 82: ["env_commit_unknown"], 83: ["env_commit_unknown"], 84: ["checker_unknown"], 86: ["env_commit_unknown"], 87: ["prereq_changed"] });
  assert.equal(t.db.prepare("SELECT snapshot_commit FROM sub_accept WHERE seq = 80").get().snapshot_commit, "8".repeat(40), "stored as given");
  assert.equal(t.db.prepare("SELECT checker_sha256 FROM sub_accept WHERE seq = 81").get().checker_sha256, "c".repeat(64));
  assert.equal(t.db.prepare("SELECT lts_check_commit FROM sub_accept WHERE seq = 81").get().lts_check_commit, "1".repeat(40), "stored as given");
  // the index with no commit loaded: prerequisites cannot be read (and env_commit is unknown)
  const e = await setup([[88, "proofs/a.lean", "claimed", CLAIM]]); e.deps = dp;
  e.db.prepare("UPDATE main_sync SET commit_sha = ''").run();
  assert.deepEqual((await run(e, [await sig(file(88, "proofs/a.lean"))]))[0].refuse, ["index_stale", "env_commit_unknown", "prereq_unverifiable", "admit_stale", "pr_ledger_unknown"]);
  // a rejected receipt with null engine, parity and checker hash verifies (refused as not accepted only)
  const t2 = await setup([[85, "proofs/x.lean", "claimed", CLAIM]]); t2.deps = dp;
  const f = file(85, "proofs/x.lean");
  const [r] = await run(t2, [{ ...f, receipt: await receiptFor(k, f, { verdict: "rejected", failed_check: "shortest", checker_sha256: null, engine: null, parity: null }) }]);
  assert.deepEqual([r.sigOk, r.refuse], [true, ["not_accepted"]]);
});

test("hz1's PRODUCTION receipt (snapshot dc69c68, env 6a3b428): would credit with its env_commit attested on the index's main and its prerequisite's blob main's", async () => {
  const P = JSON.parse(readFileSync(new URL("./hz1_prod_receipt.json", import.meta.url), "utf8"));
  const rec = JSON.parse(P.record);
  assert.notEqual(rec.snapshot_commit, rec.env_commit, "the fixture: a reused snapshot");
  const MAIN = "a1".repeat(20);   // (the index's commit: a later commit of main than env_commit)
  const keys = await parseReceiptKeys({ [P.key_id]: P.pub_b64 });
  const dp = { maxAgeMs: 30 * 60_000, verify: (rc, e, now) => verifyReceipt(rc, keys, e, now) };
  const mk = async () => {
    const t = await setup([[rec.seq, rec.path, "claimed", CLAIM, rec.sha256, rec.git_blob]]); t.deps = dp;
    t.db.prepare("UPDATE main_sync SET commit_sha = ?, obs_commit = ?").run(MAIN, MAIN);
    t.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(rec.prereqs[0].path, rec.prereqs[0].blob);
    return t;
  };
  // (the lane's fields: what its result says; the receipt's own fields win)
  const lane = { seq: rec.seq, path: rec.path, sha256: rec.sha256, gitBlob: rec.git_blob, envCommit: rec.env_commit, snapshotCommit: rec.snapshot_commit,
    verdict: "accepted", prereqs: null, admit: "ok", admitAt: MAIN, replacesBlob: null, receipt: { record: P.record, sig: P.sig, key_id: P.key_id } };
  const t = await mk();
  const [r] = await run(t, [{ ...lane, envOnMain: { env: rec.env_commit, main: MAIN } }]);
  assert.deepEqual(r, { seq: rec.seq, wouldCredit: true, wouldCreditSansLedger: true, refuse: [], sigOk: true, credited: false });
  // before (COALESCE(snapshot_commit, env_commit) against the index): env_commit_unknown and prereq_unverifiable; now,
  // with no attestation, env_commit_unknown only (the prerequisite's blob is still judged against main_files)
  const t2 = await mk();
  assert.deepEqual((await run(t2, [lane]))[0].refuse, ["env_commit_unknown"]);
  // the prerequisite's blob changed on main since: refused
  const t3 = await mk();
  t3.db.prepare("UPDATE main_files SET blob = ? WHERE path = ?").run("0".repeat(40), rec.prereqs[0].path);
  assert.deepEqual((await run(t3, [{ ...lane, envOnMain: { env: rec.env_commit, main: MAIN } }]))[0].refuse, ["prereq_changed"]);
});

// --- filing order across lanes: the PR intake ledger ------------------------------------------------------------------
test("an open pull request filed at or before the receipt refuses it (earlier_pr); a ledger not seeded or stale refuses every file (pr_ledger_unknown)", async () => {
  const rows = [[90, "proofs/a.lean", "claimed", CLAIM], [91, "proofs/b.lean", "claimed", CLAIM], [92, "proofs/c.lean", "claimed", CLAIM]];
  const { k, deps: dp } = await deps();
  const files = async () => Promise.all([90, 91, 92].map(async (n, i) => { const f = file(n, rows[i][1]); return { ...f, receipt: await receiptFor(k, f) }; }));
  // (received a day before NOW: a. a pull request filed two days before; b. one filed after the receipt; c. none open)
  const t = await setup(rows); t.deps = dp;
  const row = t.db.prepare("INSERT INTO pr_ledger_c9_rows (path, filing_at, pr, merged, blob, gen, updated_at) VALUES (?, ?, ?, 0, NULL, 1, ?)");
  row.run("proofs/a.lean", ISO(-2 * 86_400_000), 7, ISO(0)); row.run("proofs/b.lean", ISO(-3600_000), 8, ISO(0)); row.run("proofs/c.lean", null, null, ISO(0));
  assert.deepEqual((await run(t, await files())).map((r) => [r.refuse, r.wouldCredit, r.wouldCreditSansLedger]), [[["earlier_pr"], false, true], [[], true, true], [[], true, true]]);
  // not seeded, no through_at, or through_at more than 60 min old: unknown for every file
  const u = await setup(rows, { ledger: false }); u.deps = dp;
  assert.deepEqual((await run(u, await files())).map((r) => [r.wouldCredit, r.refuse]), [[false, ["pr_ledger_unknown"]], [false, ["pr_ledger_unknown"]], [false, ["pr_ledger_unknown"]]]);
  // (r8: a generation in flight, gen != done_gen, reads unknown too)
  for (const sql of ["UPDATE pr_ledger_c9_head SET seeded = 0", "UPDATE pr_ledger_c9_head SET through_at = NULL", `UPDATE pr_ledger_c9_head SET through_at = '${ISO(-61 * 60_000)}'`,
    "UPDATE pr_ledger_c9_head SET gen = 2, next_part = 1, gen_parts = 2"]) {
    const st = await setup(rows); st.deps = dp; st.db.exec(sql);
    assert.deepEqual((await run(st, await files())).map((r) => r.refuse), [["pr_ledger_unknown"], ["pr_ledger_unknown"], ["pr_ledger_unknown"]], sql);
  }
  const ok = await setup(rows); ok.deps = dp; ok.db.exec(`UPDATE pr_ledger_c9_head SET through_at = '${ISO(-59 * 60_000)}'`);
  assert.deepEqual((await run(ok, await files())).map((r) => r.refuse), [[], [], []], "59 min old: read");
});

test("P1-a (r2 review, reproduced first): the lane's expected pre-state, checked against main_files in the accept's own statement", async () => {
  // proofs/m0..m3.lean are on main (merged by earlier PRs, blob 7...), proofs/n0..n2.lean are not
  const P = { 170: "proofs/m0.lean", 171: "proofs/m1.lean", 172: "proofs/n0.lean", 173: "proofs/n1.lean", 174: "proofs/m2.lean", 175: "proofs/n2.lean", 176: "proofs/m3.lean" };
  const t = await setup(Object.entries(P).map(([s, p]) => [Number(s), p, "claimed", CLAIM])); const { k, deps: dp } = await deps(); t.deps = dp;
  const OLD = "7".repeat(40);
  for (const p of ["proofs/m0.lean", "proofs/m1.lean", "proofs/m2.lean", "proofs/m3.lean"]) t.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(p, OLD);
  const go = async (f) => (await run(t, [{ ...f, receipt: await receiptFor(k, f) }]))[0].refuse;
  // a29ee11: a file the lane called new (its env commit's tree had no such path) over a path main has now: credited
  // (a path on main with other bytes is also path_on_main: no replacement is credited at acceptance, below)
  assert.deepEqual(await go(file(170, P[170], { replacesBlob: null })), ["path_on_main", "pre_state_changed"]);
  assert.deepEqual(await go(file(171, P[171], { replacesBlob: OLD })), ["path_on_main"], "the exact predecessor: the pre-state holds");
  assert.deepEqual(await go(file(172, P[172], { replacesBlob: OLD })), ["pre_state_changed"], "a replacement of a file main does not have");
  assert.deepEqual(await go(file(173, P[173], { replacesBlob: null })), []);
  assert.deepEqual(await go(file(174, P[174], { replacesBlob: "8".repeat(40) })), ["path_on_main", "pre_state_changed"], "another predecessor");
  // not declared (an older lane, or a value of the wrong shape): pre_state_unknown, never credited
  for (const f of [(({ replacesBlob, ...x }) => x)(file(175, P[175])), file(175, P[175], { replacesBlob: "x" })])
    assert.deepEqual(await go(f), ["pre_state_unknown"]);
  // the index of main moves between the lane's read and the accept (a merge lands m3's new blob): refused at once
  assert.deepEqual(await go(file(176, P[176], { replacesBlob: OLD })), ["path_on_main"]);
  t.db.exec("UPDATE main_files SET load_gen = 3"); t.db.prepare("UPDATE main_files SET blob = ? WHERE path = ?").run("9".repeat(40), P[176]);
  t.db.exec("UPDATE main_sync SET load_gen = 3");
  assert.deepEqual(await go(file(176, P[176], { replacesBlob: OLD })), ["path_on_main", "pre_state_changed"]);
  assert.equal(t.db.prepare("SELECT refuse_reason FROM sub_accept WHERE seq = 176").get().refuse_reason, "path_on_main,pre_state_changed");
});

test("path_on_main (accept-mirror-r3 finding): main has the path with other bytes: refused at acceptance; the same blob too (r3 review P1-b); a null git_blob too", async () => {
  const P = { 190: "proofs/q0.lean", 191: "proofs/q1.lean", 192: "proofs/q2.lean", 193: "proofs/q3.lean" };
  const t = await setup(Object.entries(P).map(([s, p]) => [Number(s), p, "claimed", CLAIM])); const { k, deps: dp } = await deps(); t.deps = dp;
  // q0: a PR merged other bytes there (a29ee11: credited, mirror pending, a conflict for the mirror forever)
  t.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(P[190], "7".repeat(40));
  // q1: main has exactly these bytes
  t.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(P[191], blob(191));
  // q3: on main, but in an older generation of the index (not the loaded one)
  t.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 1)").run(P[193], "7".repeat(40));
  const go = async (f) => { const [r] = await run(t, [{ ...f, receipt: await receiptFor(k, f) }]); return [r.refuse, r.wouldCredit, r.wouldCreditSansLedger]; };
  assert.deepEqual(await go(file(190, P[190], { replacesBlob: "7".repeat(40) })), [["path_on_main"], false, false]);
  assert.deepEqual(await go(file(191, P[191], { replacesBlob: blob(191) })), [["path_on_main"], false, false], "the same blob: refused too (r3 review P1-b)");
  assert.deepEqual(await go(file(193, P[193])), [[], true, true], "only the loaded generation counts");
  // a null git_blob over a path on main: refused (nothing to compare with)
  t.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(P[192], blob(192));
  const f = file(192, P[192], { gitBlob: null, replacesBlob: blob(192) });
  const [r] = await run(t, [{ ...f, receipt: await receiptFor(k, f) }]);   // (no git_blob in the receipt either)
  assert.ok(r.refuse.includes("path_on_main") && !r.wouldCredit, JSON.stringify(r));
  assert.equal(t.db.prepare("SELECT git_blob FROM sub_accept WHERE seq = 192").get().git_blob, null);
  // not a ledger reason: would_credit_sans_ledger counts it as any other
  assert.equal(t.db.prepare("SELECT would_credit_sans_ledger FROM sub_accept WHERE seq = 190").get().would_credit_sans_ledger, 0);
});

test("P1-b (r2 review, reproduced first): admission evaluated against the index's commit, bound in the accept call", async () => {
  const rows = [[180, "proofs/a.lean", "claimed", CLAIM]];
  const t = await setup(rows); const { k, deps: dp } = await deps(); t.deps = dp;
  const f0 = file(180, "proofs/a.lean");
  const go = async (o) => { const f = { ...f0, ...o }; return (await run(t, [{ ...f, receipt: await receiptFor(k, f) }]))[0].refuse; };
  assert.deepEqual(await go({}), [], "admitted against the index's commit");
  // a29ee11: admitted against the job's env commit (main a day ago): a headers rule or a flag added since never seen
  // (shadow stack: env_commit_unknown too, the attestation must name the admission's commit: no env_commit fallback)
  assert.deepEqual(await go({ admitAt: "d".repeat(40) }), ["env_commit_unknown", "admit_stale"]);
  assert.deepEqual(await go({ admitAt: null }), ["env_commit_unknown", "admit_stale"]);
  assert.deepEqual(await go({ admitAt: undefined }), ["env_commit_unknown", "admit_stale"]);
  // main moved after the lane read it: the same admitAt is stale now
  t.db.prepare("UPDATE main_sync SET commit_sha = ?").run("a".repeat(40));
  assert.deepEqual((await go({})).includes("admit_stale"), true);
  t.db.prepare("UPDATE main_sync SET commit_sha = ''").run();
  assert.deepEqual((await go({ admitAt: "" })).includes("admit_stale"), true, "no commit known: never admitted");
});

test("P2 (r2 review): the 60 s 'none' kept by acceptUnmirroredExist never covers a credit turned on: armed after ACCEPT_CREDIT_ARM_MS, no 'none' kept once armed", async () => {
  const t = await setup([]);
  for (const q of ACCEPT_SCHEMA) t.db.exec(q);
  const T0 = NOW.getTime();
  // CREDIT 0: an isolate keeps "none" for 60 s
  assert.equal(await acceptUnmirroredExist(t.dbx, T0), false);
  // CREDIT 1 at T0 + 1 s: the first call writes the arm row and is a shadow; so is every call until the row is ARM_MS old
  assert.ok(ACCEPT_CREDIT_ARM_MS > ACCEPT_UNMIRRORED_TTL_MS);
  assert.equal(await acceptCreditArmed(t.dbx, new Date(T0 + 1000)), false);
  assert.equal(await acceptCreditArmed(t.dbx, new Date(T0 + 1000 + ACCEPT_CREDIT_ARM_MS - 1)), false);
  assert.equal(await acceptCreditArmed(t.dbx, new Date(T0 + 1000 + ACCEPT_CREDIT_ARM_MS)), true, "the first time stays (INSERT OR IGNORE)");
  // by then the "none" kept at T0 has expired: the first live credit (a pending row) is read
  t.db.prepare("INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger, mirror_state) VALUES (1, 'proofs/a.lean', ?, ?, ?, 1, 1, 'pending')").run(sha(1), ISO(0), ISO(0));
  assert.equal(await acceptUnmirroredExist(t.dbx, T0 + 1000 + ACCEPT_CREDIT_ARM_MS), true);
  // once the arm row exists, "none" is never kept: a pending row written a second later is seen at once
  t.db.exec("UPDATE sub_accept SET mirror_state = 'done'");
  assert.equal(await acceptUnmirroredExist(t.dbx, T0 + 200_000), false);
  t.db.exec("UPDATE sub_accept SET mirror_state = 'pending'");
  assert.equal(await acceptUnmirroredExist(t.dbx, T0 + 201_000), true, "(a29ee11: false for 60 s)");
  // the arm row unreadable: nothing kept either
  resetAcceptUnmirrored();
  const u = await setup([]); for (const q of ACCEPT_SCHEMA) u.db.exec(q);
  const flaky = { prepare: (sql) => (/sub_meta/.test(sql) ? { bind: () => ({ first: async () => { throw new Error("D1_ERROR"); } }) } : u.dbx.prepare(sql)) };
  assert.equal(await acceptUnmirroredExist(flaky, 0), false);
  u.db.prepare("INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger, mirror_state) VALUES (1, 'proofs/a.lean', ?, ?, ?, 1, 1, 'pending')").run(sha(1), ISO(0), ISO(0));
  assert.equal(await acceptUnmirroredExist(flaky, 1000), true);
});

test("P2 (r2 review): acceptSummary reads a window (7 days by default), never all history: the plans use sub_accept_at and sub_accept_mirror_pending", async () => {
  const t = await setup([]);
  for (const q of ACCEPT_SCHEMA) t.db.exec(q);
  const ins = t.db.prepare(`INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger, mirror_state, mirror_at) VALUES (?, 'proofs/m.lean', ?, ?, ?, 1, 1, ?, ?)`);
  ins.run(1, sha(1), ISO(-30 * 86_400_000), ISO(0), "done", ISO(-30 * 86_400_000 + 10_000));   // a month ago
  ins.run(2, sha(2), ISO(-3600_000), ISO(0), "done", ISO(-3600_000 + 20_000));
  ins.run(3, sha(3), ISO(-60 * 86_400_000), ISO(0), "pending", null);                          // pending: counted whatever its age
  const s7 = await acceptSummary(t.dbx, NOW);
  assert.deepEqual([s7.since, s7.rows, s7.mirror.done, s7.mirror.medianLagS, s7.mirror.pending, s7.mirror.oldestPendingS], [ISO(-7 * 86_400_000), 1, 1, 20, 1, 60 * 86_400]);
  const s90 = await acceptSummary(t.dbx, NOW, 90 * 86_400_000);
  assert.deepEqual([s90.rows, s90.mirror.done], [3, 2]);
  assert.equal((await acceptSummary(t.dbx, NOW, 10 ** 12)).since, ISO(-90 * 86_400_000), "at most 90 days");
  const plan = (sql) => t.db.prepare(`EXPLAIN QUERY PLAN ${sql}`).all().map((x) => x.detail).join(" | ");
  assert.match(plan("SELECT mirror_at FROM sub_accept INDEXED BY sub_accept_at WHERE accepted_at >= '2026-01-01' AND mirror_state = 'done' ORDER BY accepted_at DESC LIMIT 5000"), /USING INDEX sub_accept_at/);
  assert.match(plan("SELECT COUNT(*) FROM sub_accept INDEXED BY sub_accept_mirror_pending WHERE mirror_state = 'pending'"), /sub_accept_mirror_pending/);
  assert.match(plan("SELECT would_credit, outcome, COUNT(*) FROM sub_accept_vs_outcome WHERE accepted_at >= '2026-01-01' GROUP BY would_credit, outcome"), /SEARCH a USING INDEX sub_accept_at|SEARCH sub_accept USING INDEX sub_accept_at/);
  // the outcome fill's two statements: through sub_accept_open only
  for (const q of [ACCEPT_FILL_ADVANCE, ACCEPT_OUTCOME_FILL]) assert.doesNotMatch(plan(q), /SCAN sub_accept(?! USING)/, q);
});

// --- the PR ledger bridge (pr_ledger_c9_rows, _head, _stage; the queue's 'pr_ledger_put': Julian's contract 9) ------------
// (a chunk without epoch is sent as the sender does: with the epoch a probe answers just before, where answers carry one)
// (contract 11: a chunk without from_at is sent as an r12 sender does: from_at null, but the coverage start C11_FROM on a
// seed's final chunk; and a seed's base_gen null (contract 10's) as the doneGen a probe answers just before)
const C11_FROM = "2000-01-01T00:00:00.000Z";
// (contract 12: a chunk or an invalidate without "contract" is sent as the r14 sender does, with contract 12)
const withEpoch = async (t, p, now) => {
  if ("invalidate" in p && !("contract" in p)) return { ...p, contract: PR_LEDGER_CONTRACT };
  if (!("gen" in p)) return p;
  if (!("contract" in p)) p = { ...p, contract: PR_LEDGER_CONTRACT };
  if (!("from_at" in p)) p = { ...p, from_at: p.seed && p.final ? C11_FROM : null };
  if ("epoch" in p && !(p.seed && p.base_gen === null)) return p;
  const a = await prLedgerPut(t.dbx, parsePrLedgerPut({ probe: true }, now), now);
  if (p.seed && p.base_gen === null) p = { ...p, base_gen: a.doneGen };
  return "epoch" in p ? p : { ...p, epoch: a.epoch };
};
const put = async (t, p, now = NOW) => { p = await withEpoch(t, p, now); const x = parsePrLedgerPut(p, now); assert.ok(x, JSON.stringify(p)); return prLedgerPut(t.dbx, x, now); };
// (a chunk: through_at on the final chunk only, null on the others; base_gen null on a seed, the site's doneGen on a delta;
// contract 9 rows: merged false and blob null unless given)
const ch = (gen, part, parts, seed, through, rows = [], base = null) => ({ gen, part, parts, seed, base_gen: seed ? null : base, final: part === parts - 1,
  through_at: part === parts - 1 ? through : null, rows: rows.map((r) => ({ merged: false, blob: null, ...r })) });
// (r5: the answer carries the head's invalidation epoch and every chunk sends one; HAS_EPOCH lets the older tests run
// unchanged on a site without it, to show which new tests fail there)
const HAS_EPOCH = PR_LEDGER_SCHEMA[0].includes("epoch");
// (che: the full contract 11 chunk, for parse and raw puts: epoch 0, a seed's base_gen 0 (an empty site's doneGen) and its
// final chunk's from_at C11_FROM)
const che = (...a) => { const c = ch(...a); return { ...c, ...(c.seed ? { base_gen: 0 } : {}), from_at: c.seed && c.final ? C11_FROM : null, ...(HAS_EPOCH ? { epoch: 0 } : {}), contract: PR_LEDGER_CONTRACT }; };
const C9 = HAS_EPOCH ? { contract: PR_LEDGER_CONTRACT, epoch: 0 } : { contract: PR_LEDGER_CONTRACT };   // (12: r14)
const E = (n) => HAS_EPOCH ? { epoch: n } : {};
const st = (t) => ({ ...t.db.prepare("SELECT gen, next_part, gen_parts, gen_seed, gen_base, done_gen, seeded, through_at FROM pr_ledger_c9_head").get() });
const PROBE = { probe: true };
const paths = (t) => t.db.prepare("SELECT path, filing_at, pr, gen FROM pr_ledger_c9_rows ORDER BY path").all().map((x) => ({ ...x }));
const staged = (t) => t.db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_stage").get().n;
test("contract 9 put: the probe changes nothing and answers the state (doneGen, mainSha); a seed in chunks, then deltas on doneGen; a seed's through_at is its own", async () => {
  const t = await setup([], { ledger: false });
  assert.deepEqual(await put(t, PROBE), { ...C9, applied: 0, throughAt: null, seeded: false, gen: 0, doneGen: 0, mainSha: ENV });
  assert.equal(t.db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_head").get().n, 0, "the probe wrote nothing");
  const a = { path: "proofs/a.lean", filing_at: ISO(-7200_000), pr: 3 }, b = { path: "proofs/b.lean", filing_at: null, pr: null };
  // part 0 of 2 (a seed): staged, not in the ledger, not seeded, a generation in flight (gen 1000, doneGen 0)
  assert.deepEqual(await put(t, ch(1000, 0, 2, true, null, [a])), { ...C9, applied: 1, throughAt: null, seeded: false, gen: 1000, doneGen: 0, mainSha: ENV });
  assert.deepEqual([paths(t), staged(t)], [[], 1]);
  // part 1 (final): the generation's rows reach the ledger, seeded, through_at set, doneGen = gen, nothing left staged
  assert.deepEqual(await put(t, ch(1000, 1, 2, true, ISO(-60_000), [b])), { ...C9, applied: 1, throughAt: ISO(-60_000), seeded: true, gen: 1000, doneGen: 1000, mainSha: ENV });
  assert.deepEqual(st(t), { gen: 1000, next_part: null, gen_parts: 2, gen_seed: 1, gen_base: 0, done_gen: 1000, seeded: 1, through_at: ISO(-60_000) });
  assert.deepEqual([paths(t).map((x) => [x.path, x.pr, x.gen]), staged(t)], [[["proofs/a.lean", 3, 1000], ["proofs/b.lean", null, 1000]], 0]);
  // a delta on doneGen, one chunk: every row upserted as sent, through_at = max(old, new)
  assert.equal((await put(t, ch(1001, 0, 1, false, ISO(-90_000), [{ ...a, filing_at: null, pr: null }], 1000))).applied, 1);
  assert.equal(st(t).through_at, ISO(-60_000), "an older final through_at never moves it back");
  assert.deepEqual(paths(t)[0], { path: "proofs/a.lean", filing_at: null, pr: null, gen: 1001 });
  assert.equal((await put(t, ch(1002, 0, 1, false, ISO(-30_000), [a], 1001))).throughAt, ISO(-30_000));
  // (contract 9, 3.5) a seed's final chunk sets through_at to ITS claim, even an older one (a store reset, published as it is)
  assert.equal((await put(t, ch(1003, 0, 1, true, ISO(-5 * 60_000), [a]))).throughAt, ISO(-5 * 60_000));
  assert.equal(st(t).through_at, ISO(-5 * 60_000));
  // mainSha only while the index can be used (r2 review P2): a sync pending, never observed, stale, or ahead: null
  for (const sql of ["UPDATE main_sync SET pending = 'x'", "UPDATE main_sync SET observed_at = NULL", `UPDATE main_sync SET observed_at = '${ISO(-31 * 60_000)}'`,
    `UPDATE main_sync SET observed_at = '${ISO(5 * 60_000)}'`, "UPDATE main_sync SET commit_sha = ''"]) {
    const u = await setup([], { ledger: false }); u.db.exec(sql);
    assert.equal((await put(u, PROBE)).mainSha, null, sql);
  }
  const w = await setup([], { ledger: false });
  assert.equal((await prLedgerPut(w.dbx, parsePrLedgerPut(PROBE, NOW), NOW, 30_000)).mainSha, null, "the Worker's own window (observed 60 s ago)");
});

test("contract 9 put: 409 stale_gen, out_of_order (part, gen, seed, parts, base_gen, none open), seed_required, gen_in_flight, base_gen; nothing written; the write's own guard", async () => {
  const t = await setup([], { ledger: false });
  const a = (n) => ({ path: `proofs/a${n}.lean`, filing_at: null, pr: null });
  const before = () => ({ s: t.db.prepare("SELECT * FROM pr_ledger_c9_head").all().map((x) => ({ ...x })), p: paths(t).length, g: staged(t) });
  // a delta before any seed, and a later chunk before any gen
  for (const b of [ch(5, 0, 1, false, ISO(-60_000), [a(1)], 0), ch(5, 0, 3, false, null, [a(1)], 0)]) assert.deepEqual(await put(t, b), { error: "seed_required" });
  assert.deepEqual(await put(t, ch(5, 1, 2, true, ISO(-60_000), [a(1)])), { error: "out_of_order" });
  assert.deepEqual(before(), { s: [], p: 0, g: 0 });
  assert.equal((await put(t, ch(10, 0, 3, true, null, [a(1)]))).applied, 1);
  const mid = before();
  for (const [b, e] of [
    [ch(10, 0, 3, true, null, [a(2)]), "stale_gen"],              // part 0 again (a replay): gen not above
    [ch(9, 0, 1, true, ISO(-60_000), [a(2)]), "stale_gen"],       // an older gen
    [ch(10, 2, 3, true, ISO(-60_000), [a(2)]), "out_of_order"],   // a part skipped
    [ch(11, 1, 3, true, null, [a(2)]), "out_of_order"],           // another gen's later chunk
    [ch(10, 1, 3, false, null, [a(2)], 0), "out_of_order"],       // the same gen, another seed
    [ch(10, 1, 2, true, ISO(-60_000), [a(2)]), "out_of_order"],   // the same gen, other parts (a final cut short)
  ]) assert.deepEqual(await put(t, b), { error: e }, JSON.stringify(b));
  assert.deepEqual(before(), mid, "nothing written by a refused chunk");
  assert.equal((await put(t, ch(10, 1, 3, true, null, [a(2)]))).seeded, false);
  assert.deepEqual(await put(t, ch(10, 1, 3, true, null, [a(2)])), { error: "out_of_order" }, "a replayed chunk");
  assert.deepEqual(await put(t, ch(10, 2, 3, true, ISO(-60_000), [a(3)])), { ...C9, applied: 1, throughAt: ISO(-60_000), seeded: true, gen: 10, doneGen: 10, mainSha: ENV });
  // a delta on another base than doneGen: base_gen; on doneGen: taken; a delta's later part on another base: out_of_order
  assert.deepEqual(await put(t, ch(11, 0, 1, false, ISO(-50_000), [a(4)], 9)), { error: "base_gen" });
  assert.equal((await put(t, ch(11, 0, 2, false, null, [a(4)], 10))).doneGen, 10);
  assert.deepEqual(await put(t, ch(11, 1, 2, false, ISO(-50_000), [a(5)], 9)), { error: "out_of_order" });
  assert.equal((await put(t, ch(11, 1, 2, false, ISO(-50_000), [a(5)], 10))).doneGen, 11);
  // a completed generation has no part open: its later part (a replay of the final) is out_of_order
  assert.deepEqual(await put(t, ch(11, 1, 2, false, ISO(-50_000), [a(5)], 10)), { error: "out_of_order" });
  // a delta while a generation is in flight: gen_in_flight (contract 9; r3 answered seed_required), a seed takes over
  assert.equal((await put(t, ch(12, 0, 2, true, null, [a(6)]))).gen, 12);
  assert.deepEqual(await put(t, ch(13, 0, 1, false, ISO(-40_000), [], 11)), { error: "gen_in_flight" });
  assert.equal((await put(t, ch(13, 0, 1, true, ISO(-40_000), []))).doneGen, 13);
  // the batch's own guard: the state moved between the read and the write (a race): refused, answered from the state it
  // lost to (here another sender's gen 99 completed, by contract 12: c12_gen too: stale_gen), no row staged
  const { prLedgerPut: raw, ensurePrLedgerSchema } = await import("../lib/acceptshadow.ts");
  let calls = -100;   // (the schema's batches, once per db object, run first here and not counted: the put's is the first)
  const racy = { ...t.dbx, prepare: t.dbx.prepare.bind(t.dbx), batch: async (s) => { if (++calls === 1) t.db.exec("UPDATE pr_ledger_c9_head SET gen = 99, done_gen = 99, c12_gen = 99"); return t.dbx.batch(s); } };
  await ensurePrLedgerSchema(racy); calls = 0;
  const n0 = paths(t).length;
  assert.deepEqual(await raw(racy, parsePrLedgerPut(che(14, 0, 1, false, ISO(-30_000), [a(7)], 13), NOW), NOW), { error: "stale_gen" });
  assert.deepEqual([paths(t).length, staged(t)], [n0, 0]);
  // (P1-1 of the r8 review, in the write: a delta's part 0 checked against the head the write sees, gen == done_gen; a
  // seed's part 0 opened another generation between the read and the write: gen_in_flight, nothing written)
  calls = -100;
  const racy2 = { ...t.dbx, prepare: t.dbx.prepare.bind(t.dbx), batch: async (s) => { if (++calls === 1) t.db.exec("UPDATE pr_ledger_c9_head SET gen = 150, next_part = 1, gen_parts = 2, gen_seed = 1"); return t.dbx.batch(s); } };
  await ensurePrLedgerSchema(racy2); calls = 0;
  const s0 = { ...t.db.prepare("SELECT * FROM pr_ledger_c9_head").get(), gen: 150, next_part: 1, gen_parts: 2, gen_seed: 1 };
  assert.deepEqual(await raw(racy2, parsePrLedgerPut(che(160, 0, 1, false, ISO(-30_000), [a(8)], 99), NOW), NOW), { error: "gen_in_flight" });
  assert.deepEqual({ ...t.db.prepare("SELECT * FROM pr_ledger_c9_head").get() }, s0);
});

test("contract 9 put: 400 shapes: unknown or missing fields, the probe or invalidate with anything else, through_at on a non-final chunk, base_gen, final != (part == parts - 1), bad rows (merged, blob)", () => {
  const ok = che(1, 0, 1, true, ISO(0));
  for (const bad of [
    { ...che(1, 0, 2, true, null), final: true }, { ...che(1, 1, 2, true, ISO(0)), final: false }, che(1, 2, 2, true, ISO(0)), che(1, -1, 2, true, ISO(0)),
    che(0, 0, 1, true, ISO(0)), che(1.5, 0, 1, true, ISO(0)), { ...ok, seed: "yes" }, { ...ok, parts: undefined }, { ...ok, final: undefined },
    { ...ok, gen: 2 ** 53 }, { through_at: ISO(0), final: true, rows: [] },
    // r8 section 7: the probe is {probe: true} alone (r7's empty chunk without gen is a 400 now)
    { through_at: "2000-01-01T00:00:00.000Z", final: false, rows: [] }, { probe: true, rows: [] }, { probe: false }, { probe: 1 },
    // through_at: null on a non-final chunk (r7 echoed the site's), required on the final one, at most 5 min ahead
    { ...che(1, 0, 2, true, null), through_at: ISO(0) }, che(1, 0, 1, true, null), che(1, 0, 1, true, ISO(3600_000)), che(1, 0, 1, true, "yesterday"),
    // base_gen: an integer >= 0 on every chunk, a seed's too (contract 11: contract 10's null on a seed is a 400), present on every chunk
    { ...ok, base_gen: null }, che(2, 0, 1, false, ISO(0), [], null), che(2, 0, 1, false, ISO(0), [], -1), che(2, 0, 1, false, ISO(0), [], 1.5),
    (({ base_gen, ...x }) => x)(ok),
    // unknown fields: a 400, never ignored (r8 section 7.7)
    { ...ok, extra: 1 }, { ...ok, seeded: true },
    che(1, 0, 1, true, ISO(0), [{ path: "proofs/a.lean", filing_at: null, pr: null, note: "x" }]),
    che(1, 0, 1, true, ISO(0), [{ path: "proofs/a.lean", filing_at: null }]),
    che(1, 0, 1, true, ISO(0), [{ path: "../x.lean", filing_at: null, pr: null }]),
    che(1, 0, 1, true, ISO(0), [{ path: "proofs/a.lean", filing_at: null, pr: null }, { path: "proofs/a.lean", filing_at: null, pr: null }]),
    che(1, 0, 1, true, ISO(0), [{ path: "proofs/a.lean", filing_at: ISO(0), pr: null }]),
    che(1, 0, 1, true, ISO(0), [{ path: "proofs/a.lean", filing_at: null, pr: 4 }]),
    che(1, 0, 1, true, ISO(0), [{ path: "proofs/a.lean", filing_at: ISO(0), pr: 0 }]),
    { ...ok, rows: Array.from({ length: 2001 }, (_, i) => ({ path: `proofs/a${i}.lean`, filing_at: null, pr: null, merged: false, blob: null })) },
    // contract 9 rows: exactly {path, filing_at, pr, merged, blob}; merged a boolean, only with a filing; blob only when
    // merged, 40 lowercase hex
    { ...ok, rows: [{ path: "proofs/a.lean", filing_at: ISO(0), pr: 1 }] }, { ...ok, rows: [{ path: "proofs/a.lean", filing_at: ISO(0), pr: 1, merged: false }] },
    { ...ok, rows: [{ path: "proofs/a.lean", filing_at: ISO(0), pr: 1, blob: null }] },
    che(1, 0, 1, true, ISO(0), [{ path: "proofs/a.lean", filing_at: ISO(0), pr: 1, merged: 1 }]),
    che(1, 0, 1, true, ISO(0), [{ path: "proofs/a.lean", filing_at: null, pr: null, merged: true }]),
    che(1, 0, 1, true, ISO(0), [{ path: "proofs/a.lean", filing_at: ISO(0), pr: 1, blob: "a".repeat(40) }]),
    che(1, 0, 1, true, ISO(0), [{ path: "proofs/a.lean", filing_at: ISO(0), pr: 1, merged: true, blob: "A".repeat(40) }]),
    che(1, 0, 1, true, ISO(0), [{ path: "proofs/a.lean", filing_at: ISO(0), pr: 1, merged: true, blob: "a".repeat(39) }]),
    // invalidate: {invalidate: true, reason} alone, the reason ^[a-z][a-z0-9-]{0,39}$
    { invalidate: true }, { invalidate: false, reason: "x" }, { invalidate: true, reason: "Hidden" }, { invalidate: true, reason: "a".repeat(41) },
    { invalidate: true, reason: "hidden", probe: true }, { probe: true, invalidate: true, reason: "hidden" }, { invalidate: true, reason: "x", gen: 1 },
  ]) assert.equal(parsePrLedgerPut(bad, NOW), null, JSON.stringify(bad).slice(0, 200));
  assert.ok(parsePrLedgerPut(che(1, 0, 1, true, ISO(0), [{ path: "proofs/it's.lean", filing_at: ISO(0), pr: 1 }]), NOW), "an apostrophe in a path (the ingester's shape)");
  assert.ok(parsePrLedgerPut(PROBE, NOW));
  assert.ok(parsePrLedgerPut({ ...PROBE, action: "pr_ledger_put", oidc: "t" }, NOW), "the envelope (action, oidc) is no extra field");
  assert.ok(parsePrLedgerPut({ ...ok, action: "pr_ledger_put", oidc: "t" }, NOW));
  assert.ok(parsePrLedgerPut(che(2, 0, 1, false, ISO(0), [], 0), NOW), "a delta on doneGen 0 (shape only)");
  assert.deepEqual(parsePrLedgerPut(che(1, 0, 1, true, ISO(0), [{ path: "proofs/a.lean", filing_at: ISO(0), pr: 1, merged: true, blob: null }]), NOW).rows,
    [{ path: "proofs/a.lean", filingAt: ISO(0), pr: 1, merged: true, blob: null }], "merged with blob null: the merge deleted the path");
  assert.deepEqual(parsePrLedgerPut({ invalidate: true, reason: "catch-up-unproven", contract: 12, action: "pr_ledger_put", oidc: "t" }, NOW).invalidate, "catch-up-unproven");
});

test("P1-c (r2 review, reproduced first): a refresh's rows are staged until its final chunk; a new gen over an incomplete one must be a seed", async () => {
  const rows = [[160, "proofs/a.lean", "claimed", CLAIM]];
  const { k, deps: dp } = await deps();
  const f = file(160, "proofs/a.lean"), go = async (t) => (await run(t, [{ ...f, receipt: await receiptFor(k, f) }]))[0].refuse;
  const t = await setup(rows, { ledger: false }); t.deps = dp;
  // seeded: a.lean has an open PR filed two days ago (refused, earlier_pr)
  await put(t, ch(1, 0, 1, true, ISO(-60_000), [{ path: "proofs/a.lean", filing_at: ISO(-2 * 86_400_000), pr: 4 }]));
  assert.deepEqual(await go(t), ["earlier_pr"]);
  // a refresh (a seed of 2 chunks) whose chunk 0 says a.lean has no PR now: a29ee11 wrote it into the ledger at
  // once, so a.lean read free (a receipt older than the PR's close credited) before chunk 1 landed. Staged: the ledger
  // still says PR 4, and while the generation is in flight the accept reads unknown
  await put(t, ch(2, 0, 2, true, null, [{ path: "proofs/a.lean", filing_at: null, pr: null }]));
  assert.deepEqual(paths(t).map((x) => [x.path, x.pr]), [["proofs/a.lean", 4]]);
  assert.deepEqual(await go(t), ["earlier_pr", "pr_ledger_unknown"]);
  // a delta over that incomplete generation (a29ee11: a higher gen advanced coverage and the paths the seed had not sent
  // yet read free): 409 (contract 9: gen_in_flight; r3: seed_required, the same rule), nothing written
  const s0 = st(t);
  assert.deepEqual(await put(t, ch(3, 0, 1, false, ISO(-30_000), [], 1)), { error: "gen_in_flight" });
  assert.deepEqual([st(t), paths(t).length, staged(t)], [s0, 1, 1]);
  assert.deepEqual(await go(t), ["earlier_pr", "pr_ledger_unknown"]);
  // a new seed over it: what the cut-short one staged is dropped; its final chunk completes it, the rows land together
  await put(t, ch(4, 0, 2, true, null, [{ path: "proofs/z.lean", filing_at: null, pr: null }]));
  assert.deepEqual(t.db.prepare("SELECT DISTINCT gen FROM pr_ledger_c9_stage").all().map((x) => x.gen), [4]);
  assert.deepEqual(await go(t), ["earlier_pr", "pr_ledger_unknown"]);
  await put(t, ch(4, 1, 2, true, ISO(-20_000), [{ path: "proofs/a.lean", filing_at: null, pr: null }]));
  assert.deepEqual([paths(t).map((x) => [x.path, x.pr, x.gen]), staged(t)], [[["proofs/a.lean", null, 4], ["proofs/z.lean", null, 4]], 0]);
  assert.deepEqual(await go(t), []);
  // deltas on the completed one are taken again
  assert.equal((await put(t, ch(5, 0, 1, false, ISO(-10_000), [], 4))).doneGen, 5);
});

test("P1-1 (reproduced first): no put before a complete seed makes a path it leaves out read 'no open PR'; freshness is not coverage", async () => {
  const rows = [[150, "proofs/a.lean", "claimed", CLAIM]];
  const { k, deps: dp } = await deps();
  const f = file(150, "proofs/a.lean"), go = async (t) => (await run(t, [{ ...f, receipt: await receiptFor(k, f) }]))[0].refuse;
  // (08045ec: one put of rows: [] advanced pr_ledger_through, and proofs/a.lean, with an open PR the sender had not sent
  // yet, read "no open PR": credited)
  const t = await setup(rows, { ledger: false }); t.deps = dp;
  assert.deepEqual(await put(t, ch(1, 0, 1, false, ISO(-60_000), [], 0)), { error: "seed_required" });
  assert.deepEqual(await go(t), ["pr_ledger_unknown"]);
  // a seed's first chunk (another path): still unknown
  await put(t, ch(2, 0, 2, true, null, [{ path: "proofs/z.lean", filing_at: ISO(-7200_000), pr: 3 }]));
  assert.deepEqual(await go(t), ["pr_ledger_unknown"]);
  // its final chunk: seeded, through 1 min ago; a.lean's open PR (filed before the receipt) refuses it
  await put(t, ch(2, 1, 2, true, ISO(-60_000), [{ path: "proofs/a.lean", filing_at: ISO(-2 * 86_400_000), pr: 4 }]));
  assert.deepEqual(await go(t), ["earlier_pr"]);
  await put(t, ch(3, 0, 1, false, ISO(-30_000), [{ path: "proofs/a.lean", filing_at: null, pr: null }], 2));
  assert.deepEqual(await go(t), []);
  // (through 10:00, the receipt received 10:10 (a PR filed 10:05 is not in it): 08045ec credited it)
  t.db.prepare("UPDATE sub_receipts SET received_at = ? WHERE seq = 150").run(ISO(-20_000));
  assert.deepEqual(await go(t), ["pr_ledger_unknown"]);
  await put(t, ch(4, 0, 1, false, ISO(-10_000), [], 3));
  assert.deepEqual(await go(t), [], "through the receipt's time: read");
  // a new seed's earlier chunks never move through_at; a seed cut short reads unknown (gen != done_gen)
  await put(t, ch(5, 0, 3, true, null, [{ path: "proofs/q.lean", filing_at: null, pr: null }]));
  assert.equal(st(t).through_at, ISO(-10_000));
  assert.deepEqual(await go(t), ["pr_ledger_unknown"]);
});

// --- the shadow comparison --------------------------------------------------------------------------------------------
test("the shadow next to the real outcome: filled by the next accept call, counted by reason; the mirror's lag", async () => {
  const t = await setup([[100, "proofs/a.lean", "claimed", CLAIM], [101, "proofs/b.lean", "claimed", CLAIM], [102, "proofs/c.lean", "claimed", CLAIM],
    [103, "proofs/d.lean", "claimed", CLAIM], [104, "proofs/e.lean", "claimed", CLAIM]]);
  const { k, deps: dp } = await deps(); t.deps = dp;
  const sig = async (f, o) => ({ ...f, receipt: await receiptFor(k, f, o) });
  await run(t, [await sig(file(100, "proofs/a.lean")), await sig(file(101, "proofs/b.lean")), file(102, "proofs/c.lean"),
    await sig(file(103, "proofs/d.lean"), { prereqs: null }), await sig(file(104, "proofs/e.lean"))]);
  // what really happened: 100 landed (agree), 101 rejected (would credit: disagree), 102 landed (refused unsigned:
  // disagree), 103 rejected (refused: agree), 104 still claimed (undecided)
  const land = t.db.prepare("UPDATE sub_queue SET state = ?, landed_sha = ?, reason = ? WHERE seq = ?");
  land.run("landed", "a".repeat(40), null, 100); land.run("rejected", null, "compile error", 101); land.run("landed", "b".repeat(40), null, 102); land.run("rejected", null, "x", 103);
  // the view reads the live outcome at once; the columns are filled by the next accept call
  const sum = await acceptSummary(t.dbx, NOW);
  assert.deepEqual({ ...sum, mirror: undefined }, { since: ISO(-7 * 86_400_000), rows: 5, decided: 4, agree: 2, disagree: 2, undecided: 1, byReason: { would_credit: 1, unsigned: 1 },
    wouldCredit: 3, wouldCreditSansLedger: 3, notAdmitted: {}, sansLedger: { agree: 2, disagree: 2, byReason: { would_credit: 1, unsigned: 1 } }, mirror: undefined,
    wouldDoubleCredit: 0, wouldDoubleCreditRows: [], redAlerts: 0, redAlertDrills: 0, redAlertRows: [] });
  await run(t, [await sig(file(104, "proofs/e.lean"))], new Date(NOW.getTime() + 1000));
  assert.deepEqual(t.db.prepare("SELECT seq, outcome, outcome_sha, outcome_reason FROM sub_accept ORDER BY seq").all().map((x) => ({ ...x })), [
    { seq: 100, outcome: "landed", outcome_sha: "a".repeat(40), outcome_reason: null }, { seq: 101, outcome: "rejected", outcome_sha: null, outcome_reason: "compile error" },
    { seq: 102, outcome: "landed", outcome_sha: "b".repeat(40), outcome_reason: null }, { seq: 103, outcome: "rejected", outcome_sha: null, outcome_reason: "x" },
    { seq: 104, outcome: null, outcome_sha: null, outcome_reason: null }]);
  // the mirror's lag: one done 90 s after its acceptance, one pending since NOW
  t.db.prepare("UPDATE sub_accept SET mirror_state = 'done', mirror_at = ? WHERE seq = 100").run(ISO(90_000));
  t.db.prepare("UPDATE sub_accept SET mirror_state = 'pending' WHERE seq = 104").run();
  assert.deepEqual((await acceptSummary(t.dbx, new Date(NOW.getTime() + 600_000))).mirror, { done: 1, medianLagS: 90, maxLagS: 90, pending: 1, oldestPendingS: 600 });
});

test("S1: the outcome fill is bounded (200 open rows a call, from a cursor): rows open for long never keep later ones from being filled; the summary's pending count and oldest are whole", async () => {
  const t = await setup([[9000, "proofs/a.lean", "claimed", CLAIM]]);
  const { k, deps: dp } = await deps(); t.deps = dp;
  for (const q of ACCEPT_SCHEMA) t.db.exec(q);
  // 450 rows already recorded: the first 250 stay open for long (queued), the last 200 landed
  const ins = t.db.prepare(`INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger) VALUES (?, 'proofs/x.lean', ?, ?, ?, 0, 0)`);
  const q = t.db.prepare("INSERT INTO sub_queue (seq, submission, state, landed_sha, updated_at) VALUES (?, 'sub1', ?, ?, ?)");
  for (let i = 1; i <= 450; i++) { ins.run(i, sha(i), ISO(0), ISO(0)); q.run(i, i <= 250 ? "queued" : "landed", i <= 250 ? null : "f".repeat(40), ISO(0)); }
  const filled = () => t.db.prepare("SELECT COUNT(*) AS n FROM sub_accept WHERE outcome IS NOT NULL").get().n;
  const f = file(9000, "proofs/a.lean"), call = async () => run(t, [{ ...f, receipt: await receiptFor(k, f) }]);
  await call();
  assert.equal(filled(), 0, "the first window: 200 rows open for long, none filled");
  assert.equal(t.db.prepare("SELECT after FROM sub_accept_fill").get().after, 200);
  await call();
  assert.equal(filled(), 150, "the next window (201..): 50 open, 150 landed");
  await call();
  assert.equal(filled(), 200, "then the rest, past the cursor");
  // (a pass ends: back to the start; nothing is ever filled twice or skipped)
  for (let i = 0; i < 3; i++) await call();
  assert.equal(filled(), 200);
  // the summary: 6000 rows mirrored long ago and one pending: the pending row is counted and its age read
  const m = t.db.prepare(`INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger, mirror_state, mirror_at) VALUES (?, 'proofs/m.lean', ?, ?, ?, 1, 1, 'done', ?)`);
  for (let i = 10_000; i < 16_000; i++) m.run(i, sha(i), ISO(-86_400_000), ISO(-86_400_000), ISO(-86_400_000 + 30_000));
  t.db.prepare("UPDATE sub_accept SET mirror_state = 'pending' WHERE seq = 9000").run();
  const mir = (await acceptSummary(t.dbx, new Date(NOW.getTime() + 3600_000))).mirror;
  assert.deepEqual([mir.pending, mir.oldestPendingS, mir.done, mir.medianLagS], [1, 3600, 5000, 30]);
  // the plan uses the partial indexes (no scan of sub_accept)
  const plan = (sql) => t.db.prepare(`EXPLAIN QUERY PLAN ${sql}`).all().map((x) => x.detail).join(" | ");
  assert.match(plan("SELECT COUNT(*) FROM sub_accept WHERE mirror_state = 'pending'"), /sub_accept_mirror_pending/);
  assert.match(plan("SELECT seq FROM sub_accept WHERE outcome IS NULL AND seq > 5 ORDER BY seq LIMIT 200"), /sub_accept_open/);
});

test("no ledger (pr_ledger_unknown on every row): would_credit_sans_ledger and the full reason list keep the shadow's number useful", async () => {
  const rows = [[110, "proofs/a.lean", "claimed", CLAIM], [111, "proofs/b.lean", "claimed", CLAIM], [112, "proofs/c.lean", "claimed", CLAIM], [113, "proofs/d.lean", "claimed", CLAIM]];
  const t = await setup(rows, { ledger: false });
  const { k, deps: dp } = await deps(); t.deps = dp;
  const sig = async (f, o) => ({ ...f, receipt: await receiptFor(k, f, o) });
  const res = await run(t, [await sig(file(110, "proofs/a.lean")), file(111, "proofs/b.lean"), await sig(file(112, "proofs/c.lean")),
    await sig(file(113, "proofs/d.lean", { envCommit: "9".repeat(40) }), { prereqs: null })]);
  assert.deepEqual(res.map((r) => [r.seq, r.wouldCredit, r.wouldCreditSansLedger, r.refuse]), [
    [110, false, true, ["pr_ledger_unknown"]], [111, false, false, ["unsigned", "pr_ledger_unknown"]], [112, false, true, ["pr_ledger_unknown"]],
    [113, false, false, ["prereqs_unknown", "env_commit_unknown", "pr_ledger_unknown"]]]);
  assert.deepEqual(t.db.prepare("SELECT seq, would_credit, would_credit_sans_ledger, refuse_reason FROM sub_accept ORDER BY seq").all().map((x) => ({ ...x })), [
    { seq: 110, would_credit: 0, would_credit_sans_ledger: 1, refuse_reason: "pr_ledger_unknown" },
    { seq: 111, would_credit: 0, would_credit_sans_ledger: 0, refuse_reason: "unsigned,pr_ledger_unknown" },
    { seq: 112, would_credit: 0, would_credit_sans_ledger: 1, refuse_reason: "pr_ledger_unknown" },
    { seq: 113, would_credit: 0, would_credit_sans_ledger: 0, refuse_reason: "prereqs_unknown,env_commit_unknown,pr_ledger_unknown" }]);
  // what really happened: 110 and 111 landed, 112 and 113 rejected
  const set = t.db.prepare("UPDATE sub_queue SET state = ?, landed_sha = ? WHERE seq = ?");
  set.run("landed", "a".repeat(40), 110); set.run("landed", "b".repeat(40), 111); set.run("rejected", null, 112); set.run("rejected", null, 113);
  assert.deepEqual(t.db.prepare("SELECT seq, agree, agree_sans_ledger FROM sub_accept_vs_outcome ORDER BY seq").all().map((x) => ({ ...x })), [
    { seq: 110, agree: 0, agree_sans_ledger: 1 }, { seq: 111, agree: 0, agree_sans_ledger: 0 }, { seq: 112, agree: 1, agree_sans_ledger: 0 }, { seq: 113, agree: 1, agree_sans_ledger: 1 }]);
  const sum = await acceptSummary(t.dbx, NOW);
  assert.deepEqual({ ...sum, mirror: undefined }, { since: ISO(-7 * 86_400_000), rows: 4, decided: 4, agree: 2, disagree: 2, undecided: 0, byReason: { pr_ledger_unknown: 2, unsigned: 1 },
    wouldCredit: 0, wouldCreditSansLedger: 2, notAdmitted: {}, sansLedger: { agree: 2, disagree: 2, byReason: { unsigned: 1, would_credit: 1 } }, mirror: undefined,
    wouldDoubleCredit: 0, wouldDoubleCreditRows: [], redAlerts: 0, redAlertDrills: 0, redAlertRows: [] });
});

// --- the kill switch and the runner re-check --------------------------------------------------------------------------
test("a re-check mismatch sets the kill switch in D1: nothing more is credited at acceptance or mirrored; what was credited stays", async () => {
  const t = await setup([[110, "proofs/a.lean", "claimed", CLAIM], [111, "proofs/b.lean", "claimed", CLAIM], [112, "proofs/c.lean", "claimed", CLAIM]]);
  const { k, deps: dp } = await deps({ store: t.store }); t.deps = dp;
  const sig = async (n, p) => { const f = file(n, p); return { ...f, receipt: await receiptFor(k, f) }; };
  assert.deepEqual((await run(t, [await sig(110, "proofs/a.lean")])).map((r) => r.credited), [true]);
  assert.equal(await acceptKillRecord(t.dbx), null);
  // a matching re-check: nothing set
  assert.deepEqual(await acceptRecheck(t.dbx, [{ seq: 110, match: true, detail: "" }], NOW), { killed: false, results: [{ seq: 110, ok: true }] });
  // a mismatch: the switch's row, the row marked
  const r = await acceptRecheck(t.dbx, [{ seq: 110, match: false, detail: "runner: compile error" }, { seq: 999, match: true, detail: "" }], NOW);
  assert.deepEqual(r, { killed: true, results: [{ seq: 110, ok: true }, { seq: 999, ok: false }] });
  const kill = JSON.parse(await acceptKillRecord(t.dbx));
  assert.deepEqual([kill.seq, kill.why, kill.detail], [110, "runner re-check mismatch", "runner: compile error"]);
  assert.equal(t.db.prepare("SELECT recheck FROM sub_accept WHERE seq = 110").get().recheck, "mismatch");
  // (live-prep review P2, 19 Dec 21:07Z: a recorded mismatch is permanent) a later match for the same row (another
  // runner, a resend) leaves it 'mismatch', its time the first one's; a second mismatch changes nothing either
  const first = t.db.prepare("SELECT recheck, recheck_at FROM sub_accept WHERE seq = 110").get();
  await acceptRecheck(t.dbx, [{ seq: 110, match: true, detail: "" }], new Date(NOW.getTime() + 5000));
  await acceptRecheck(t.dbx, [{ seq: 110, match: false, detail: "again" }], new Date(NOW.getTime() + 6000));
  assert.deepEqual({ ...t.db.prepare("SELECT recheck, recheck_at FROM sub_accept WHERE seq = 110").get() }, { ...first });
  // killed: a creditable file is not credited (the live statements' own guard, whatever the route checked), the mirror
  // marks nothing; the row credited before stays accepted, its credit owed
  const res = await run(t, [await sig(111, "proofs/b.lean")], new Date(NOW.getTime() + 1000));
  assert.deepEqual(res.map((x) => [x.seq, x.credited]), [[111, false]]);
  assert.equal(t.db.prepare("SELECT state FROM sub_queue WHERE seq = 111").get().state, "claimed");
  t.db.prepare("UPDATE sub_accept SET mirror_state = 'pending' WHERE seq = 110").run();
  assert.equal(await t.store.mirrored([110], "a".repeat(40), NOW), 0);
  assert.deepEqual({ ...t.db.prepare("SELECT state, credit FROM sub_queue WHERE seq = 110").get() }, { state: "accepted", credit: "owed" });
  // a second mismatch keeps the first record; an operator's delete lifts the switch
  await acceptRecheck(t.dbx, [{ seq: 112, match: false, detail: "again" }], NOW);
  assert.equal(JSON.parse(await acceptKillRecord(t.dbx)).seq, 110);
  t.db.prepare("DELETE FROM sub_meta WHERE k = 'accept_kill'").run();
  assert.equal(await t.store.mirrored([110], "a".repeat(40), NOW), 1);
});

// --- 'accepted' holds its path as landed until mirrored (the merger's earliest view, the claim) ------------------------
test("an accepted receipt not mirrored yet answers for its path in the earliest view (any author), only with the switch", async () => {
  const t = await setup([[120, "proofs/a.lean", "claimed", CLAIM], [121, "proofs/a.lean", "queued"], [122, "proofs/b.lean", "queued"]]);
  const { k, deps: dp } = await deps({ store: t.store }); t.deps = dp;
  const f = file(120, "proofs/a.lean");
  await run(t, [{ ...f, receipt: await receiptFor(k, f) }]);
  assert.equal(t.db.prepare("SELECT state FROM sub_queue WHERE seq = 120").get().state, "accepted");
  const hit = (seq) => ({ seq, handle: "alice", receivedAt: ISO(-86_400_000) });
  // off: today's answer (queued or claimed only)
  assert.deepEqual(Object.fromEntries(await t.store.earliestOutstandingAll(["proofs/a.lean", "proofs/b.lean"])), { "proofs/a.lean": hit(121), "proofs/b.lean": hit(122) });
  // on: the accepted one, as first and as other, whoever asks; its own author too
  assert.deepEqual(Object.fromEntries(await t.store.earliestOutstandingAll(["proofs/a.lean", "proofs/b.lean"], true)),
    { "proofs/a.lean": { ...hit(120), accepted: true, other: { ...hit(120), handle: "", accepted: true } }, "proofs/b.lean": hit(122) });
  assert.deepEqual(Object.fromEntries(await t.store.earliestOutstanding(["proofs/a.lean"], "alice", true)), { "proofs/a.lean": { ...hit(120), accepted: true } });
  assert.deepEqual(Object.fromEntries(await t.store.earliestOutstanding(["proofs/a.lean"], "alice")), {});
  // mirrored: main holds it now; the view is today's again
  await t.store.mirrored([120], "a".repeat(40), NOW);
  assert.deepEqual(Object.fromEntries(await t.store.earliestOutstandingAll(["proofs/a.lean"], true)), { "proofs/a.lean": hit(121) });
});

test("the claim: a later receipt of an accepted, unmirrored path (another submission) waits, only with acceptedHolds", async () => {
  const t = await setup([[130, "proofs/a.lean", "claimed", CLAIM]]);
  const { k, deps: dp } = await deps({ store: t.store }); t.deps = dp;
  const f = file(130, "proofs/a.lean");
  await run(t, [{ ...f, receipt: await receiptFor(k, f) }]);
  // (bob's later receipt of the same path, in a submission of its own)
  t.db.prepare("INSERT INTO sub_submissions VALUES ('sub2', 'bob', ?, 'ag', 'mo', '', '', 'k', 1, 1, 'live', '[]')").run(ISO(-3600_000));
  t.db.prepare("INSERT INTO sub_receipts VALUES (131, ?, 'bob', 'proofs/a.lean', ?, ?, 'sub2', 'd', 'p', 'h')").run(ISO(-3600_000), blob(131), sha(131));
  t.db.prepare("INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (131, 'sub2', 'queued', ?)").run(ISO(-3600_000));
  t.db.prepare("INSERT INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, 1, 'x')").run(sha(131), blob(131));
  const claimed = async (o) => (await t.store.claim(10, 8_000_000, `cX${Math.random().toString(36).slice(2, 12)}`, 3600, NOW, ISO(0), o)).map((x) => x.seq);
  const snap = t.db.prepare("SELECT seq, state, claim FROM sub_queue ORDER BY seq").all().map((x) => ({ ...x }));
  assert.deepEqual(await claimed({ acceptedHolds: true }), [], "held behind the accepted receipt");
  assert.deepEqual(t.db.prepare("SELECT seq, state, claim FROM sub_queue ORDER BY seq").all().map((x) => ({ ...x })), snap);
  await t.store.mirrored([130], "a".repeat(40), NOW);
  assert.deepEqual(await claimed({ acceptedHolds: true }), [131], "mirrored: main has it, the lane decides (already on main, or shorter)");
});

test("P2: the claim's hold of an accepted, unmirrored path covers an EARLIER receipt of another submission too ('!=', not '<')", async () => {
  const t = await setup([[141, "proofs/a.lean", "claimed", CLAIM]]);
  const { k, deps: dp } = await deps({ store: t.store }); t.deps = dp;
  // (bob's earlier receipt of the same path, queued again after the accept, e.g. released from quarantine)
  t.db.prepare("INSERT INTO sub_submissions VALUES ('sub2', 'bob', ?, 'ag', 'mo', '', '', 'k', 1, 1, 'live', '[]')").run(ISO(-3 * 86_400_000));
  t.db.prepare("INSERT INTO sub_receipts VALUES (140, ?, 'bob', 'proofs/a.lean', ?, ?, 'sub2', 'd', 'p', 'h')").run(ISO(-3 * 86_400_000), blob(140), sha(140));
  t.db.prepare("INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (140, 'sub2', 'rejected', ?)").run(ISO(-3600_000));
  t.db.prepare("INSERT INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, 1, 'x')").run(sha(140), blob(140));
  const f = file(141, "proofs/a.lean");
  assert.equal((await run(t, [{ ...f, receipt: await receiptFor(k, f) }]))[0].credited, true);
  t.db.prepare("UPDATE sub_queue SET state = 'queued' WHERE seq = 140").run();
  const claimed = async (o) => (await t.store.claim(10, 8_000_000, `cX${Math.random().toString(36).slice(2, 12)}`, 3600, NOW, ISO(0), o)).map((x) => x.seq);
  assert.deepEqual(await claimed({ acceptedHolds: true }), [], "held behind the later accepted receipt");
  await t.store.mirrored([141], "a".repeat(40), NOW);
  assert.deepEqual(await claimed({ acceptedHolds: true }), [140]);
});

test("P1-7 (reproduced first): more than 100 prerequisites are refused (prereqs_too_many), never cut to the first 100", async () => {
  const t = await setup([[180, "proofs/a.lean", "claimed", CLAIM]]);
  const { k, deps: dp } = await deps(); t.deps = dp;
  // (101 prerequisites, the 101st (sorted) a blob not main's: 08045ec cut it away and credited)
  const many = Array.from({ length: ACCEPT_MAX_PREREQS }, (_, i) => ({ path: `statements/m${String(i).padStart(3, "0")}.lean`, blob: "4".repeat(40) }));
  for (const p of many) t.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(p.path, p.blob);
  const f = file(180, "proofs/a.lean", { prereqs: [...many, { path: "statements/zz.lean", blob: "6".repeat(40) }] });
  const [r] = await run(t, [{ ...f, receipt: await receiptFor(k, f) }]);
  assert.deepEqual([r.wouldCredit, r.refuse], [false, ["prereqs_too_many"]]);
  // exactly 100, all main's: fine
  const t2 = await setup([[181, "proofs/a.lean", "claimed", CLAIM]]); t2.deps = dp;
  for (const p of many) t2.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(p.path, p.blob);
  const f2 = file(181, "proofs/a.lean", { prereqs: many });
  assert.deepEqual((await run(t2, [{ ...f2, receipt: await receiptFor(k, f2) }]))[0].refuse, []);
});

test("P1-4 (reproduced first): a file the lane's own landing rules do not admit now (headers, flags, rules, stop) is never credited (not_admitted)", async () => {
  const t = await setup([[190, "proofs/a.lean", "claimed", CLAIM], [191, "proofs/b.lean", "claimed", CLAIM], [192, "proofs/c.lean", "claimed", CLAIM]]);
  const { k, deps: dp } = await deps({ store: t.store }); t.deps = dp;
  const sig = async (f) => ({ ...f, receipt: await receiptFor(k, f) });
  // (08045ec credited a shorter replacement that dropped main's -- Credit: line: the lane's header rule runs only in plan())
  const res = await run(t, [await sig(file(190, "proofs/a.lean", { admit: "replacement proof for proofs/a.lean must preserve existing -- Credit: and -- Source: header lines" })),
    await sig(file(191, "proofs/b.lean", { admit: undefined })), await sig(file(192, "proofs/c.lean"))]);
  // (r7: with its reason code: a code the lane did not send as one is "other", none sent "none")
  assert.deepEqual(res.map((r) => [r.seq, r.refuse, r.credited]), [[190, ["not_admitted", "admit:other"], false], [191, ["not_admitted", "admit:none"], false], [192, [], true]]);
  assert.deepEqual(t.db.prepare("SELECT seq, state FROM sub_queue ORDER BY seq").all().map((x) => [x.seq, x.state]), [[190, "claimed"], [191, "claimed"], [192, "accepted"]]);
});

test("P1-3: whether any receipt credited at acceptance is not mirrored yet (the holds after a rollback): no table, none, one; a 'none' kept 60 s", async () => {
  const t = await setup([]);
  assert.equal(await acceptUnmirroredExist(t.dbx, 0), false, "no table: none");
  resetAcceptUnmirrored();
  for (const q of ACCEPT_SCHEMA) t.db.exec(q);
  assert.equal(await acceptUnmirroredExist(t.dbx, 0), false);
  t.db.prepare("INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger, mirror_state) VALUES (1, 'proofs/a.lean', ?, ?, ?, 1, 1, 'pending')").run(sha(1), ISO(0), ISO(0));
  assert.equal(await acceptUnmirroredExist(t.dbx, 30_000), false, "(kept: CREDIT off makes no new pending row)");
  assert.equal(await acceptUnmirroredExist(t.dbx, 61_000), true);
  assert.equal(await acceptUnmirroredExist(t.dbx, 62_000), true, "a pending row: read each time");
  const bad = { prepare: () => ({ first: async () => { throw new Error("D1_ERROR: overloaded"); } }) };
  assert.equal(await acceptUnmirroredExist(bad, 0), true, "unreadable: held (fail closed)");
});

test("contract 9 reader: a merged row reads free only on the usable main's exact blob (null: main lacks the path); a closed or open PR's row is a filing", async () => {
  const P = { 300: "proofs/m0.lean", 301: "proofs/m1.lean", 302: "proofs/m2.lean", 303: "proofs/m3.lean", 304: "proofs/m4.lean", 305: "proofs/m5.lean" };
  const t = await setup(Object.entries(P).map(([s, p]) => [Number(s), p, "claimed", CLAIM])); const { k, deps: dp } = await deps(); t.deps = dp;
  const B = "b".repeat(40), filed = ISO(-2 * 86_400_000);
  const row = t.db.prepare("INSERT INTO pr_ledger_c9_rows (path, filing_at, pr, merged, blob, gen, updated_at) VALUES (?, ?, 9, ?, ?, 1, ?)");
  row.run(P[300], filed, 1, B, ISO(0));      // merged at B, main has B: free
  row.run(P[301], filed, 1, B, ISO(0));      // merged at B, main has other bytes: held
  row.run(P[302], filed, 1, B, ISO(0));      // merged at B, main lacks the path: held
  row.run(P[303], filed, 1, null, ISO(0));   // merged, deleted; main lacks the path: free
  row.run(P[304], filed, 1, null, ISO(0));   // merged, deleted; main still has it: held
  row.run(P[305], filed, 0, null, ISO(0));   // an open (or closed: never released by the ledger) PR: held
  const ins = t.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)");
  ins.run(P[300], B); ins.run(P[301], "7".repeat(40)); ins.run(P[304], "7".repeat(40));
  const ledger = async () => Object.fromEntries((await run(t, await Promise.all(Object.entries(P).map(async ([s, p]) => {
    const f = file(Number(s), p, { replacesBlob: null }); return { ...f, receipt: await receiptFor(k, f) };
  })))).map((r) => [r.seq, r.refuse.filter((x) => x === "earlier_pr" || x === "pr_ledger_unknown")]));
  assert.deepEqual(await ledger(), { 300: [], 301: ["earlier_pr"], 302: ["earlier_pr"], 303: [], 304: ["earlier_pr"], 305: ["earlier_pr"] });
  // the same through the read helper (one SQL definition)
  assert.deepEqual(await prLedgerRead(t.dbx, [P[300], P[301], P[303], P[305], "proofs/none.lean"], ISO(-86_400_000), NOW),
    { [P[300]]: null, [P[301]]: filed, [P[303]]: null, [P[305]]: filed, "proofs/none.lean": null });
  // a main that cannot be compared (a load in flight, or not confirmed within 30 min): every row UNKNOWN, merged ones
  // are never read free
  for (const sql of ["UPDATE main_sync SET pending = 'x'", `UPDATE main_sync SET observed_at = '${ISO(-31 * 60_000)}'`, "UPDATE main_sync SET commit_sha = ''"]) {
    t.db.exec("UPDATE main_sync SET pending = NULL, commit_sha = '" + ENV + "', observed_at = '" + ISO(-60_000) + "'"); t.db.exec(sql);
    assert.ok(Object.values(await ledger()).every((r) => r.includes("pr_ledger_unknown")), sql);
    assert.equal(await prLedgerRead(t.dbx, [P[300]], ISO(-86_400_000), NOW), null, sql);
  }
});

test("contract 9 invalidate: seeded false and no generation open (its later parts 409 out_of_order, its staged rows dropped); unknown until a later seed completes; idempotent", async () => {
  const rows = [[310, "proofs/a.lean", "claimed", CLAIM]];
  const { k, deps: dp } = await deps();
  const f = file(310, "proofs/a.lean"), go = async (t) => (await run(t, [{ ...f, receipt: await receiptFor(k, f) }]))[0].refuse;
  const t = await setup(rows, { ledger: false }); t.deps = dp;
  assert.deepEqual(await put(t, { invalidate: true, reason: "budget" }), { ...C9, applied: 0, throughAt: null, seeded: false, gen: 0, doneGen: 0, mainSha: ENV, ...E(1) }, "on an empty site");
  await put(t, ch(1, 0, 1, true, ISO(-60_000), [{ path: "proofs/z.lean", filing_at: ISO(-7200_000), pr: 3 }]));
  assert.deepEqual(await go(t), []);
  await put(t, ch(2, 0, 2, true, null, [{ path: "proofs/a.lean", filing_at: ISO(-2 * 86_400_000), pr: 4 }]));
  assert.equal(staged(t), 1);
  const inv = await put(t, { invalidate: true, reason: "step-failed" });
  assert.deepEqual(inv, { ...C9, applied: 0, throughAt: ISO(-60_000), seeded: false, gen: 2, doneGen: 1, mainSha: ENV, ...E(2) });
  assert.deepEqual([st(t).next_part, st(t).seeded, staged(t), paths(t).length], [null, 0, 0, 1], "rows and through kept");
  assert.deepEqual(t.db.prepare("SELECT invalid_reason FROM pr_ledger_c9_head").get().invalid_reason, "step-failed");
  assert.deepEqual(await put(t, ch(2, 1, 2, true, ISO(-30_000), [])), { error: "out_of_order" }, "the dead generation's later part");
  assert.deepEqual(await go(t), ["pr_ledger_unknown"]);
  assert.deepEqual(await put(t, ch(3, 0, 1, false, ISO(-30_000), [], 1)), { error: "seed_required" });
  assert.deepEqual((await put(t, { invalidate: true, reason: "step-failed" })).seeded, false, "idempotent");
  // a later seed's final chunk: known again
  await put(t, ch(4, 0, 2, true, null, []));
  assert.deepEqual(await go(t), ["pr_ledger_unknown"], "its first chunk only");
  assert.equal((await put(t, ch(4, 1, 2, true, ISO(-30_000), [{ path: "proofs/a.lean", filing_at: null, pr: null }]))).seeded, true);
  assert.deepEqual(await go(t), []);
});

test("wouldDoubleCredit (Julian, 19 Dec): a row that would have been credited at acceptance and then hits path_on_main is counted, once; nothing else moves", async () => {
  const P = { 320: "proofs/d0.lean", 321: "proofs/d1.lean", 322: "proofs/d2.lean", 323: "proofs/d3.lean", 324: "proofs/d4.lean", 325: "proofs/d5.lean" };
  const t = await setup(Object.entries(P).map(([s, p]) => [Number(s), p, "claimed", CLAIM])); const { k, deps: dp } = await deps(); t.deps = dp;
  const go = async (n, o = {}) => { const f = file(n, P[n], o); return (await run(t, [{ ...f, receipt: await receiptFor(k, f) }]))[0]; };
  for (const n of [320, 321, 322, 324]) assert.equal((await go(n)).wouldCredit, true, String(n));
  assert.equal((await go(323, { admit: "flagged" })).wouldCredit, false, "323: never would have been credited");
  assert.deepEqual(t.db.prepare("SELECT seq FROM sub_accept_double ORDER BY seq").all().map((x) => x.seq), [320, 321, 322, 324]);
  // then main gets: d0 with other bytes (a PR merged it), d1 with this receipt's own bytes (it landed), d3 with other
  // bytes (but 323 never would have credited), d4 with other bytes while 324 is credited live (mirror pending: not a shadow)
  const ins = t.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)");
  ins.run(P[320], "7".repeat(40)); ins.run(P[321], blob(321)); ins.run(P[323], "7".repeat(40)); ins.run(P[324], "7".repeat(40));
  t.db.exec("UPDATE sub_accept SET mirror_state = 'pending' WHERE seq = 324");
  const before = dump(t.db);
  // d2 with other bytes, found when the lane sends 322 again: path_on_main on a row an earlier evaluation would credit
  ins.run(P[322], "8".repeat(40));
  assert.deepEqual((await go(322)).refuse, ["path_on_main", "pre_state_changed"]);
  // the next accept call (another file) fills the open window: 320 is found on main with other bytes
  assert.equal((await go(325)).wouldCredit, true);
  const dbl = () => t.db.prepare("SELECT seq, double_why FROM sub_accept_double WHERE double_at IS NOT NULL ORDER BY seq").all().map((x) => [x.seq, x.double_why]);
  assert.deepEqual(dbl(), [[320, "main_other_bytes"], [322, "path_on_main"]]);
  // once, never cleared: main moving on (d0 back to 320's own bytes) and more calls change nothing
  t.db.prepare("UPDATE main_files SET blob = ? WHERE path = ?").run(blob(320), P[320]);
  await go(325);
  assert.deepEqual(dbl(), [[320, "main_other_bytes"], [322, "path_on_main"]]);
  // counted in accept_summary (the go-live gate: 0 or explained), listed for that
  const sum = await acceptSummary(t.dbx, NOW);
  assert.equal(sum.wouldDoubleCredit, 2);
  assert.deepEqual(sum.wouldDoubleCreditRows.map((x) => [x.seq, x.path, x.why]), [[320, P[320], "main_other_bytes"], [322, P[322], "path_on_main"]]);
  // never a credit revoked, never a state moved: sub_queue, sub_receipts, main_* as they were (only sub_accept* written)
  t.db.prepare("UPDATE main_files SET blob = ? WHERE path = ?").run("7".repeat(40), P[320]);   // (the test's own change, undone)
  t.db.prepare("DELETE FROM main_files WHERE path = ?").run(P[322]);
  assert.deepEqual(dump(t.db), before);
  assert.equal(t.db.prepare("SELECT mirror_state FROM sub_accept WHERE seq = 324").get().mirror_state, "pending");
  // a window before the rows: none
  assert.equal((await acceptSummary(t.dbx, new Date(NOW.getTime() + 9 * 86_400_000))).wouldDoubleCredit, 0);
});

// --- live-prep review of a4ebb677 (Codex + Neon), P1 5: the scorecard keeps each row's FIRST decision ---------------
test("P1 5 (a4ebb677 review): a row eligible first, refused later and rejected is a disagreement (first_would_credit kept); a later landing of other bytes after the fill sets double_at", async () => {
  const P = { 330: "proofs/f0.lean", 331: "proofs/f1.lean", 332: "proofs/f2.lean" };
  const t = await setup(Object.entries(P).map(([s, p]) => [Number(s), p, "claimed", CLAIM])); const { k, deps: dp } = await deps(); t.deps = dp;
  const go = async (n, o = {}, now = NOW) => { const f = file(n, P[n], o); return (await run(t, [{ ...f, receipt: await receiptFor(k, f) }], now))[0]; };
  for (const n of [330, 331]) assert.equal((await go(n)).wouldCredit, true, String(n));
  // 330: main gets other bytes, the lane sends it again: refused path_on_main (would_credit now 0), then rejected
  t.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(P[330], "7".repeat(40));
  assert.equal((await go(330, {}, new Date(NOW.getTime() + 60_000))).wouldCredit, false);
  const row = (n) => t.db.prepare("SELECT would_credit, first_would_credit, first_decided_at, accepted_at FROM sub_accept WHERE seq = ?").get(n);
  assert.deepEqual({ ...row(330) }, { would_credit: 0, first_would_credit: 1, first_decided_at: NOW.toISOString(), accepted_at: NOW.toISOString() });
  t.db.prepare("UPDATE sub_queue SET state = 'rejected', reason = 'already on main' WHERE seq = 330").run();
  const v = t.db.prepare("SELECT would_credit, last_would_credit, outcome, agree FROM sub_accept_vs_outcome WHERE seq = 330").get();
  assert.deepEqual({ ...v }, { would_credit: 1, last_would_credit: 0, outcome: "rejected", agree: 0 }, "eligible then refused, rejected: NOT agreement");
  const sum = await acceptSummary(t.dbx, new Date(NOW.getTime() + 120_000));
  assert.equal(sum.byReason.would_credit, 1, JSON.stringify(sum.byReason));
  // 331: landed with its own bytes, the fill records it; THEN main holds the path with other bytes: double_at set
  t.db.prepare("UPDATE sub_queue SET state = 'landed', landed_sha = ? WHERE seq = 331").run("f".repeat(40));
  t.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(P[331], blob(331));
  for (let i = 0; i < 3; i++) await go(332, {}, new Date(NOW.getTime() + 180_000 + i));
  assert.equal(t.db.prepare("SELECT outcome FROM sub_accept WHERE seq = 331").get().outcome, "landed");
  const dbl = () => t.db.prepare("SELECT double_why FROM sub_accept_double WHERE seq = 331 AND double_at IS NOT NULL").get()?.double_why ?? null;
  assert.equal(dbl(), null, "its own bytes: no double");
  t.db.prepare("UPDATE main_files SET blob = ? WHERE path = ?").run("8".repeat(40), P[331]);
  await go(332, {}, new Date(NOW.getTime() + 240_000));
  assert.equal(dbl(), "main_other_bytes_late");
  assert.ok(t.db.prepare("SELECT 1 FROM sub_accept_alert WHERE seq = 331 AND kind = 'would_double_credit'").get(), "alerted");
});

test("the live-reserve review P1 4: the FIRST POSITIVE decision: a row refused first, eligible later, refused again and rejected is a disagreement at its eligible time", async () => {
  const P = { 335: "proofs/h0.lean", 336: "proofs/h1.lean" };
  const t = await setup(Object.entries(P).map(([s, p]) => [Number(s), p, "claimed", CLAIM])); const { k, deps: dp } = await deps(); t.deps = dp;
  const go = async (n, now) => { const f = file(n, P[n]); return (await run(t, [{ ...f, receipt: await receiptFor(k, f) }], now))[0]; };
  const at = (s) => new Date(NOW.getTime() + s * 1000);
  const row = (n) => ({ ...t.db.prepare("SELECT would_credit, first_would_credit, first_decided_at FROM sub_accept WHERE seq = ?").get(n) });
  const onMain = (n) => t.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(P[n], "7".repeat(40));
  const offMain = (n) => t.db.prepare("DELETE FROM main_files WHERE path = ?").run(P[n]);
  // 335: refused first (path_on_main), eligible on the next evaluation (live credits it then), refused again, rejected
  onMain(335);
  assert.equal((await go(335, at(0))).wouldCredit, false);
  assert.deepEqual(row(335), { would_credit: 0, first_would_credit: 0, first_decided_at: null }, "no positive decision yet");
  offMain(335);
  assert.equal((await go(335, at(60))).wouldCredit, true);
  onMain(335);
  assert.equal((await go(335, at(120))).wouldCredit, false);
  assert.deepEqual(row(335), { would_credit: 0, first_would_credit: 1, first_decided_at: at(60).toISOString() }, "the first positive kept");
  t.db.prepare("UPDATE sub_queue SET state = 'rejected', reason = 'already on main' WHERE seq = 335").run();
  const v = t.db.prepare("SELECT would_credit, last_would_credit, outcome, agree, first_decided_at FROM sub_accept_vs_outcome WHERE seq = 335").get();
  assert.deepEqual({ ...v }, { would_credit: 1, last_would_credit: 0, outcome: "rejected", agree: 0, first_decided_at: at(60).toISOString() },
    "refused, then eligible, then rejected: a false credit, NOT agreement");
  // 336: refused at every evaluation, then rejected: agreement (never positive)
  onMain(336);
  for (const s of [0, 60]) assert.equal((await go(336, at(s))).wouldCredit, false);
  t.db.prepare("UPDATE sub_queue SET state = 'rejected', reason = 'already on main' WHERE seq = 336").run();
  assert.deepEqual(row(336), { would_credit: 0, first_would_credit: 0, first_decided_at: null });
  assert.equal(t.db.prepare("SELECT agree FROM sub_accept_vs_outcome WHERE seq = 336").get().agree, 1);
  // a row from before the columns (first_* NULL) whose stored decision was positive: positive at its updated_at
  t.db.prepare("UPDATE sub_accept SET first_would_credit = NULL, first_would_credit_sans_ledger = NULL, first_decided_at = NULL, would_credit = 1, updated_at = ? WHERE seq = 336").run(at(30).toISOString());
  t.db.prepare("UPDATE sub_queue SET state = 'claimed' WHERE seq = 336").run();
  assert.equal((await go(336, at(90))).wouldCredit, false);
  assert.deepEqual(row(336), { would_credit: 0, first_would_credit: 1, first_decided_at: at(30).toISOString() });
});

test("P1 5 (a4ebb677 review) + r2 review P2 (7d8c50f): migration 0020 is a no-op (no duplicate column, in either order); the code's columns, view and index on first use", async () => {
  const MIG20 = readFileSync(new URL("../migrations/submissions/0020_sub_accept_first_decision.sql", import.meta.url), "utf8");
  const MIG11 = readFileSync(new URL("../migrations/submissions/0011_pr_ledger_c9.sql", import.meta.url), "utf8");
  const shape = (sqls) => { const db = new DatabaseSync(":memory:"); db.exec("CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, state TEXT, landed_sha TEXT)"); for (const q of sqls) db.exec(q);
    return [db.prepare("PRAGMA table_info(sub_accept)").all().map((x) => ({ ...x })), db.prepare("PRAGMA table_info(sub_accept_vs_outcome)").all().map((x) => x.name),
      db.prepare("SELECT name FROM sqlite_master WHERE name = 'sub_accept_double_at'").all().length]; };
  assert.doesNotMatch(MIG20.replace(/^--.*$/gm, ""), /ALTER|UPDATE|DELETE|INSERT|CREATE|DROP/i, "0020 changes nothing");
  const code = [...ACCEPT_FIRST_ALTERS, ...ACCEPT_VIEW_FIRST, ...ACCEPT_DOUBLE_INDEXES];
  assert.deepEqual(shape([MIG, MIG11, MIG20]), shape([MIG, MIG11]), "0020 first: nothing");
  const full = shape([...ACCEPT_SCHEMA, ...code]);
  assert.deepEqual(shape([MIG, MIG11, MIG20, ...code]), full, "0002 + 0011 + 0020 + the code's ALTERs, view and index = the code's table");
  // (7d8c50f: the code's ALTERs first, then 0020 failed with "duplicate column name: first_would_credit")
  assert.deepEqual(shape([MIG, MIG11, ...code, MIG20, MIG20]), full, "the code first, then 0020 twice: no duplicate column");
  assert.ok(full[1].includes("last_would_credit") && full[2] === 1, "the view on the first decision and the index");
  // an old sub_accept (0002 only) and its old view: the first accept call adds the columns and replaces the view
  const t = await setup([[340, "proofs/g.lean", "claimed", CLAIM]]); t.db.exec(MIG); const { k, deps: dp } = await deps(); t.deps = dp;
  const f = file(340, "proofs/g.lean");
  assert.equal((await run(t, [{ ...f, receipt: await receiptFor(k, f) }]))[0].wouldCredit, true);
  assert.equal(t.db.prepare("SELECT first_would_credit, last_would_credit FROM sub_accept a JOIN sub_accept_vs_outcome o USING (seq)").get().last_would_credit, 1);
});

// --- r3 review (Julian, Codex + Neon, 08:08Z, of db049be): each reproduced against 59a65d2 first -----------------------
test("r3 review P1-a: a seed's final chunk ASSIGNS through_at (a seed of 10:30 over 11:58 answers 10:30); only a delta's takes the later", async () => {
  const t = await setup([], { ledger: false });
  const at = (hm) => `2026-12-18T${hm}:00.000Z`;   // (NOW is 2026-12-19T00:00Z)
  const a = { path: "proofs/a.lean", filing_at: null, pr: null };
  assert.equal((await put(t, ch(1, 0, 1, true, at("11:58"), [a]))).throughAt, at("11:58"));
  assert.equal((await put(t, ch(2, 0, 1, true, at("10:30"), [a]))).throughAt, at("10:30"), "a one-chunk seed claiming 10:30 over 11:58");
  assert.equal(st(t).through_at, at("10:30"));
  // a seed in two chunks: the same, on its final chunk
  await put(t, ch(3, 0, 2, true, null, [a]));
  assert.equal((await put(t, ch(3, 1, 2, true, at("10:15"), []))).throughAt, at("10:15"));
  // a delta: the later of the two, never back
  assert.equal((await put(t, ch(4, 0, 1, false, at("10:00"), [a], 3))).throughAt, at("10:15"));
  assert.equal((await put(t, ch(5, 0, 1, false, at("11:00"), [a], 4))).throughAt, at("11:00"));
});

test("r3 review P1-b: identical bytes already on main are refused (path_on_main: any occupant at load_gen, whatever its blob), never credited", async () => {
  // a statement and a reduction a pull request merged first, with exactly these bytes; a proof too
  const P = { 400: "statements/same.lean", 401: "reductions/same.R1.lean", 402: "proofs/same.lean", 403: "proofs/new.lean" };
  const t = await setup(Object.entries(P).map(([s, p]) => [Number(s), p, "claimed", CLAIM]));
  const { k, deps: dp } = await deps(); t.deps = dp;
  for (const s of [400, 401, 402]) t.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(P[s], blob(s));
  const go = async (f) => { const [r] = await run(t, [{ ...f, receipt: await receiptFor(k, f) }]); return [r.refuse, r.wouldCredit, r.credited]; };
  // (the lane declares the exact pre-state main has: only path_on_main is left; 59a65d2: [[], true, false])
  for (const s of [400, 401, 402]) assert.deepEqual(await go(file(s, P[s], { replacesBlob: blob(s) })), [["path_on_main"], false, false], P[s]);
  assert.deepEqual(await go(file(403, P[403])), [[], true, false], "a path main does not have: as before");
  // live (OMA_ACCEPT_CREDIT): such a file is never made 'accepted'
  const u = await setup([[410, P[400], "claimed", CLAIM]]);
  const { k: k2, deps: live } = await deps({ store: u.store }); u.deps = live;
  u.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(P[400], blob(410));
  const f = file(410, P[400], { replacesBlob: blob(410) });
  const [r] = await run(u, [{ ...f, receipt: await receiptFor(k2, f) }]);
  assert.deepEqual([r.refuse, r.credited, u.db.prepare("SELECT state FROM sub_queue WHERE seq = 410").get().state], [["path_on_main"], false, "claimed"]);
});

test("r3 review P2: the outcome fill closes a row credited at acceptance once mirrored (outcome 'credited'): the cursor no longer crawls such rows forever", async () => {
  const t = await setup([[9000, "proofs/a.lean", "claimed", CLAIM]]);
  const { k, deps: dp } = await deps(); t.deps = dp;
  for (const q of ACCEPT_SCHEMA) t.db.exec(q);
  // 300 rows credited at acceptance and mirrored (sub_queue state 'accepted' for good), 1 still pending its mirror
  const ins = t.db.prepare(`INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger, mirror_state, mirror_sha) VALUES (?, 'proofs/x.lean', ?, ?, ?, 1, 1, ?, ?)`);
  const q = t.db.prepare("INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (?, 'sub1', 'accepted', ?)");
  for (let i = 1; i <= 301; i++) { ins.run(i, sha(i), ISO(0), ISO(0), i <= 300 ? "done" : "pending", i <= 300 ? "d".repeat(40) : null); q.run(i, ISO(0)); }
  const open = () => t.db.prepare("SELECT COUNT(*) AS n FROM sub_accept WHERE outcome IS NULL AND seq <= 301").get().n;
  const f = file(9000, "proofs/a.lean"), call = async () => run(t, [{ ...f, receipt: await receiptFor(k, f) }]);
  await call(); await call();
  // (59a65d2: all 301 stay open, in sub_accept_open, on every pass)
  assert.equal(open(), 1, "only the row whose mirror is pending stays open");
  assert.deepEqual({ ...t.db.prepare("SELECT outcome, outcome_sha, outcome_reason FROM sub_accept WHERE seq = 7").get() }, { outcome: "credited", outcome_sha: "d".repeat(40), outcome_reason: null });
  // not comparable with a landing: agree NULL, counted as before (undecided), never as a disagreement
  assert.equal(t.db.prepare("SELECT agree FROM sub_accept_vs_outcome WHERE seq = 7").get().agree, null);
  const sum = await acceptSummary(t.dbx, NOW);
  assert.deepEqual([sum.decided, sum.disagree], [0, 0]);
  // its mirror done later: closed by the next pass
  t.db.exec("UPDATE sub_accept SET mirror_state = 'done', mirror_sha = '" + "e".repeat(40) + "' WHERE seq = 301");
  await call(); await call();
  assert.equal(open(), 0);
});

test("r3 review P2: the final ledger chunk copies its generation PR_LEDGER_MAX_ROWS at a time (one D1 batch each), the generation unknown until the last; a cut final resumes", async () => {
  const mk = (db, log, cut) => {   // (d1() with each batch's copy into pr_ledger_c9_rows counted; cut: the batch number that fails, the
    // schema's own batch first on a new handle)
    const m = (sql, args) => ({ sql, bind: (...a) => m(sql, a), first: async () => db.prepare(sql).get(...args) ?? null,
      all: async () => ({ results: db.prepare(sql).all(...args) }), run: async () => db.prepare(sql).run(...args),
      _run: () => (/^\s*SELECT/i.test(sql) ? { results: db.prepare(sql).all(...args) } : db.prepare(sql).run(...args)) });
    let n = 0;
    return { prepare: (sql) => m(sql, []), async batch(stmts) {
      if (cut && ++n === cut) throw new Error("D1_ERROR: cut");
      db.exec("BEGIN");
      try {
        const out = stmts.map((s) => s._run()); db.exec("COMMIT");
        const h = db.prepare("SELECT gen, done_gen FROM pr_ledger_c9_head").get();
        log.push({ copied: stmts.reduce((x, s, i) => x + (/^\s*INSERT INTO pr_ledger_c9_rows/.test(s.sql) ? Number(out[i].changes) : 0), 0), done: h ? h.gen === h.done_gen : null });
        return out;
      } catch (e) { db.exec("ROLLBACK"); throw e; }
    } };
  };
  const rows = (g) => Array.from({ length: 2000 }, (_, i) => ({ path: `proofs/g${g}_${String(i).padStart(4, "0")}.lean`, filing_at: null, pr: null }));
  const t = await setup([], { ledger: false });
  const log = []; const dbx = mk(t.db, log);
  const putx = async (p, x = dbx) => prLedgerPut(x, parsePrLedgerPut(p, NOW), NOW);
  await putx(che(7, 0, 3, true, null, rows(0))); await putx(che(7, 1, 3, true, null, rows(1)));
  log.length = 0;
  const r = await putx(che(7, 2, 3, true, ISO(-60_000), rows(2)));
  assert.deepEqual([r.doneGen, r.seeded, r.throughAt, r.applied], [7, true, ISO(-60_000), 2000]);
  // (59a65d2: one batch copied all 6,000)
  assert.deepEqual(log.map((x) => x.copied), [2000, 2000, 2000], "three batches of 2,000");
  assert.deepEqual(log.map((x) => x.done), [false, false, true], "unknown until the batch that copies the last piece");
  assert.deepEqual([t.db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_rows").get().n, staged(t), st(t).next_part], [6000, 0, null]);
  // a small final chunk: one batch, as before
  log.length = 0;
  assert.equal((await putx(che(8, 0, 1, false, ISO(-30_000), rows(3).slice(0, 5), 7))).doneGen, 8);
  assert.deepEqual(log.map((x) => [x.copied, x.done]), [[5, true]]);
  // a final request cut after its first batch: the generation stays unknown (publishing: a later part is out_of_order, a
  // delta gen_in_flight); the same final chunk sent again resumes it
  const u = await setup([], { ledger: false }); const ulog = [];
  await prLedgerPut(mk(u.db, ulog), parsePrLedgerPut(che(9, 0, 3, true, null, rows(0)), NOW), NOW);
  await prLedgerPut(mk(u.db, ulog), parsePrLedgerPut(che(9, 1, 3, true, null, rows(1)), NOW), NOW);
  // (contract 11: a new handle runs two schema batches first, the table statements and the rollout's check)
  await assert.rejects(prLedgerPut(mk(u.db, ulog, 4), parsePrLedgerPut(che(9, 2, 3, true, ISO(-60_000), rows(2)), NOW), NOW));
  assert.deepEqual([st(u).gen, st(u).done_gen, st(u).next_part, st(u).seeded], [9, 0, 3, 0]);
  assert.equal(await prLedgerRead(u.dbx, ["proofs/g0_0000.lean"], ISO(-120_000), NOW), null, "unknown while publishing");
  assert.deepEqual(await prLedgerPut(u.dbx, parsePrLedgerPut(che(10, 0, 1, false, ISO(-60_000), [], 0), NOW), NOW), { error: "seed_required" });
  const back = await prLedgerPut(u.dbx, parsePrLedgerPut(che(9, 2, 3, true, ISO(-60_000), rows(2)), NOW), NOW);
  assert.deepEqual([back.doneGen, back.seeded, u.db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_rows").get().n, staged(u)], [9, true, 6000, 0]);
});

test("r3 review P2: mirrorPending reads sub_accept_mirror_pending as the OUTER loop (CROSS JOIN: INDEXED BY alone let SQLite start from sub_queue)", async () => {
  const db = new DatabaseSync(":memory:"); const seen = [];
  const base = d1(db);
  const store = new D1SubmitStore({ prepare: (sql) => { seen.push(sql); return base.prepare(sql); }, batch: base.batch });
  // (the route ensures the schema first, the receipt id columns too: lib/acceptshadow.ts ensureAcceptSchema)
  await store.init(); for (const q of [...ACCEPT_SCHEMA, ...ACCEPT_HZ_ALTERS, ACCEPT_HZ_INDEX]) db.exec(q);
  await store.mirrorPending(10, 0, 1_000_000);
  const sql = seen.find((x) => /INDEXED BY sub_accept_mirror_pending/.test(x));
  assert.ok(sql);
  const plan = db.prepare(`EXPLAIN QUERY PLAN ${sql}`).all().map((x) => x.detail);
  // (59a65d2: 'SEARCH q USING COVERING INDEX sub_queue_state (state=? AND seq>?)' first, then a temp b-tree for the order)
  assert.match(plan[0], /^SEARCH a USING INDEX sub_accept_mirror_pending/, plan.join(" | "));
  assert.ok(!plan.some((x) => /TEMP B-TREE/.test(x)), plan.join(" | "));
});

test("Julian 19 Dec P1: ACCEPT_ALERT_TWICE reads only the call's seqs and the receipts of their paths (never every accepted row): plan and result", async () => {
  const db = new DatabaseSync(":memory:");
  await new D1SubmitStore(d1(db)).init(); for (const q of ACCEPT_SCHEMA) db.exec(q);
  // 2000 historical accepted receipts on 1000 other paths (two each: credited twice, but not in this call), and the
  // call's three: 901 and 902 credited on the same path, 903 alone on its path
  const rec = db.prepare("INSERT INTO sub_receipts VALUES (?, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')");
  const que = db.prepare("INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (?, 'sub1', ?, ?)");
  for (let i = 0; i < 2000; i++) { rec.run(10_000 + i, ISO(0), `proofs/old${i >> 1}.lean`, blob(i), sha(i)); que.run(10_000 + i, "accepted", ISO(0)); }
  for (const [seq, path, state] of [[900, "proofs/dup.lean", "landed"], [901, "proofs/dup.lean", "accepted"], [902, "proofs/dup.lean", "accepted"], [903, "proofs/one.lean", "accepted"]]) {
    rec.run(seq, ISO(0), path, blob(seq), sha(seq)); que.run(seq, state, ISO(0));
  }
  // (live-prep review 19 Dec 21:07Z P1: 3000 more receipts of the call's own path, never credited (queued, rejected, and
  // shadow rows in sub_accept with mirror_state NULL): the alert must not read them)
  const acc = db.prepare(`INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger, mirror_state)
    VALUES (?, ?, ?, ?, ?, 1, 1, ?)`);
  for (let i = 0; i < 3000; i++) { const q = 20_000 + i; rec.run(q, ISO(0), "proofs/dup.lean", blob(q), sha(q)); que.run(q, i % 2 ? "queued" : "rejected", ISO(0)); acc.run(q, "proofs/dup.lean", sha(q), ISO(0), ISO(0), null); }
  // (the credited ones: mirror_state set in the batch that made them 'accepted', lib/submitstore.ts acceptCreditStmts)
  for (let i = 0; i < 2000; i++) acc.run(10_000 + i, `proofs/old${i >> 1}.lean`, sha(10_000 + i), ISO(0), ISO(0), i % 3 ? "done" : "pending");
  for (const [seq, path] of [[901, "proofs/dup.lean"], [902, "proofs/dup.lean"], [903, "proofs/one.lean"]]) acc.run(seq, path, sha(seq), ISO(0), ISO(0), seq === 902 ? "done" : "pending");
  // the plan without statistics (a fresh D1) and with them (ANALYZE, as a long-running one may have): the same order
  // (e6c38ca without statistics: 'SEARCH oq USING COVERING INDEX sub_queue_state (state=?)' first: every accepted row ever,
  // each call)
  for (const stats of [false, true]) {
    if (stats) db.exec("ANALYZE");
    const plan = db.prepare(`EXPLAIN QUERY PLAN ${ACCEPT_ALERT_TWICE}`).all().map((x) => x.detail);
    assert.match(plan[0], /^SCAN s VIRTUAL TABLE/, `stats ${stats}: ${plan.join(" | ")}`);
    assert.ok(plan.some((x) => /^SEARCH o USING (COVERING )?INDEX sub_accept_credited_path \(path=\?\)/.test(x)), `stats ${stats}: ${plan.join(" | ")}`);
    assert.ok(!plan.some((x) => /sub_receipts_path/.test(x)), `stats ${stats}: every receipt of the path read: ${plan.join(" | ")}`);
    // (oq may be read through sub_queue_state as a point lookup, state AND seq: bounded; never by state alone, never a scan)
    assert.ok(!plan.some((x) => /sub_queue_state \(state=\?\)|^SCAN (q|oq|r|o)\b/.test(x)), `stats ${stats}: ${plan.join(" | ")}`);
  }
  // (the work: the rows SQLite visits for the call's 3 seqs stay those of the credited receipts, not the 3000 others; a
  // count of the inner side as the alert joins it)
  const inner = db.prepare(`SELECT COUNT(*) AS n FROM json_each(?) s CROSS JOIN sub_receipts r ON r.seq = s.value
    CROSS JOIN sub_accept o INDEXED BY sub_accept_credited_path ON o.path = r.path AND o.mirror_state IS NOT NULL`).get(JSON.stringify([901, 902, 903])).n;
  assert.equal(inner, 5, "901 and 902 see each other and themselves (4), 903 itself (1)");
  db.prepare(ACCEPT_ALERT_TWICE).run(ISO(0), JSON.stringify([901, 902, 903]), "op1");
  assert.deepEqual(db.prepare("SELECT seq, kind, path, detail FROM sub_accept_alert ORDER BY seq").all().map((x) => [x.seq, x.kind, x.path, x.detail]),
    [[901, "credited_twice", "proofs/dup.lean", "also credited: 902"], [902, "credited_twice", "proofs/dup.lean", "also credited: 901"]]);
});

// --- the double-credit RED ALERT (Julian, 08:29Z: required before go-live) ---------------------------------------------
// (the log lines an accept call writes: console.error captured)
async function logged(fn) {
  const lines = [], orig = console.error;
  console.error = (...a) => { lines.push(a.join(" ")); };
  try { return { value: await fn(), lines: lines.filter((l) => l.startsWith(`${ACCEPT_RED_ALERT_PREFIX} `)).map((l) => JSON.parse(l.slice(ACCEPT_RED_ALERT_PREFIX.length + 1))) }; }
  finally { console.error = orig; }
}
const alerts = (t) => t.db.prepare("SELECT seq, kind, path, detail, forced FROM sub_accept_alert ORDER BY seq, kind").all().map((x) => [x.seq, x.kind, x.detail, x.forced]);
test("RED ALERT (shadow): a would-double-credit row is alerted: a durable row, accept_summary's counter, one ACCEPT_RED_ALERT log line; nothing revoked or moved", async () => {
  const P = { 330: "proofs/r0.lean", 331: "proofs/r1.lean" };
  const t = await setup(Object.entries(P).map(([s, p]) => [Number(s), p, "claimed", CLAIM])); const { k, deps: dp } = await deps(); t.deps = dp;
  const go = async (n) => { const f = file(n, P[n]); return (await run(t, [{ ...f, receipt: await receiptFor(k, f) }]))[0]; };
  assert.equal((await go(330)).wouldCredit, true);
  t.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(P[330], "7".repeat(40));
  const before = dump(t.db);
  const a = await logged(() => go(330));   // (the lane sends it again: path_on_main on a row that would have credited)
  assert.ok(a.value.refuse.includes("path_on_main"));
  assert.deepEqual(alerts(t), [[330, "would_double_credit", "path_on_main", 0]]);
  assert.deepEqual(a.lines.map((x) => [x.seq, x.kind, x.path, x.forced]), [[330, "would_double_credit", P[330], false]], "one log line");
  // once: later calls neither add a row nor log it again
  const b = await logged(async () => { await go(331); return go(330); });
  assert.deepEqual([alerts(t).length, b.lines.length], [1, 0]);
  const sum = await acceptSummary(t.dbx, NOW);
  assert.deepEqual([sum.redAlerts, sum.redAlertDrills, sum.redAlertRows.map((x) => [x.seq, x.kind, x.forced])], [1, 0, [[330, "would_double_credit", false]]]);
  // nothing else: sub_queue, receipts, main as they were (the shadow's own tables aside)
  assert.deepEqual(dump(t.db), before);
});

test("RED ALERT (live): a credited row whose path main holds with other bytes, and a path credited twice, are alerted; the credits stay, the rows stay on their path", async () => {
  const t = await setup([[340, "proofs/q.lean", "claimed", CLAIM], [341, "proofs/q.lean", "claimed", CLAIM], [342, "proofs/w.lean", "claimed", CLAIM]]);
  const { k, deps: dp } = await deps({ store: t.store }); t.deps = dp;
  const go = async (n, path) => { const f = file(n, path); return (await logged(async () => (await run(t, [{ ...f, receipt: await receiptFor(k, f) }]))[0])); };
  const a = await go(340, "proofs/q.lean");
  assert.deepEqual([a.value.credited, a.lines.length], [true, 0], "the first credit: no alert");
  // (a second receipt of the same path credited too: forced here, as a lane bug or a race would)
  t.db.exec("UPDATE sub_queue SET state = 'accepted' WHERE seq = 341");
  const b = await go(341, "proofs/q.lean");
  assert.deepEqual(b.lines.map((x) => [x.seq, x.kind, x.detail]), [[341, "credited_twice", "also credited: 340"]]);
  // main then holds the path with other bytes while 340's mirror is pending
  t.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run("proofs/q.lean", "7".repeat(40));
  const c = await go(342, "proofs/w.lean");
  assert.deepEqual(c.lines.map((x) => [x.seq, x.kind, x.detail]), [[340, "credited_on_main", "main has " + "7".repeat(40)], [341, "credited_on_main", "main has " + "7".repeat(40)]]);
  assert.deepEqual(alerts(t), [[340, "credited_on_main", "main has " + "7".repeat(40), 0], [341, "credited_on_main", "main has " + "7".repeat(40), 0], [341, "credited_twice", "also credited: 340", 0]]);
  // never revoked: still accepted, credit owed, mirror pending
  assert.deepEqual({ ...t.db.prepare("SELECT q.state, q.credit, a.mirror_state FROM sub_queue q JOIN sub_accept a ON a.seq = q.seq WHERE q.seq = 340").get() },
    { state: "accepted", credit: "owed", mirror_state: "pending" });
  assert.equal((await acceptSummary(t.dbx, NOW)).redAlerts, 3);
});

test("RED ALERT drill: one forced alert for a shadow row (row, counter, log line, forced); never for a credited row; nothing credited or moved", async () => {
  const t = await setup([[350, "proofs/x.lean", "claimed", CLAIM], [351, "proofs/y.lean", "claimed", CLAIM]]);
  const { k, deps: dp } = await deps({ store: t.store }); t.deps = dp;
  const f = file(351, "proofs/y.lean");
  assert.equal((await run(t, [{ ...f, receipt: await receiptFor(k, f) }]))[0].credited, true);
  t.deps = (await deps()).deps;   // (the shadow alone for 350)
  const g = file(350, "proofs/x.lean", { admit: "flagged" });
  await run(t, [{ ...g, receipt: await receiptFor(k, g) }]);
  const before = { d: dump(t.db), a: t.db.prepare("SELECT * FROM sub_accept ORDER BY seq").all() };
  const d = await logged(() => acceptRedAlertDrill(t.dbx, 350, NOW));
  assert.deepEqual(d.value, { alerted: true });
  assert.deepEqual(d.lines.map((x) => [x.seq, x.kind, x.forced]), [[350, "drill", true]]);
  assert.deepEqual(alerts(t), [[350, "drill", "forced in shadow", 1]]);
  assert.deepEqual((await logged(() => acceptRedAlertDrill(t.dbx, 350, NOW))).value, { alerted: false }, "once");
  assert.deepEqual((await logged(() => acceptRedAlertDrill(t.dbx, 351, NOW))).value, { alerted: false }, "never a credited row");
  assert.deepEqual((await logged(() => acceptRedAlertDrill(t.dbx, 999, NOW))).value, { alerted: false }, "no such row");
  const sum = await acceptSummary(t.dbx, NOW);
  assert.deepEqual([sum.redAlerts, sum.redAlertDrills], [0, 1], "a drill is counted apart");
  assert.deepEqual({ d: dump(t.db), a: t.db.prepare("SELECT * FROM sub_accept ORDER BY seq").all() }, before, "nothing credited, nothing moved");
});

// Prod 19 Dec 2026 (claim c20261219161352381816038): hz1's record carries hz1's OWN result counter as "seq" (1712..1719),
// never the site's receipt number (88023..95018), so all 55 rows read receipt_mismatch. The record is this receipt's
// when it was made for the claim making the call (client_batch_id <claim>-r<round>-p<part>) with its path, bytes, blob.
test("hz1's own seq: a receipt of this claim's batch credits; another claim's, another blob or a receipt of no batch does not", async () => {
  const t = await setup([[40, "proofs/hz.lean", "claimed", CLAIM], [41, "proofs/hz2.lean", "claimed", CLAIM], [42, "proofs/hz3.lean", "claimed", CLAIM],
    [43, "proofs/hz4.lean", "claimed", CLAIM], [44, "proofs/hz5.lean", "claimed", CLAIM]]);
  const { k, deps: dp } = await deps(); t.deps = dp;
  const before = dump(t.db);
  const f = [40, 41, 42, 43, 44].map((s) => file(s, ["proofs/hz.lean", "proofs/hz2.lean", "proofs/hz3.lean", "proofs/hz4.lean", "proofs/hz5.lean"][s - 40]));
  const res = await run(t, [
    { ...f[0], receipt: await receiptFor(k, f[0], { seq: 1712, client_batch_id: `${CLAIM}-r1-p1` }) },
    { ...f[1], receipt: await receiptFor(k, f[1], { seq: 1713, client_batch_id: "c20261219000000abce-r1-p1" }) },   // (another claim)
    { ...f[2], receipt: await receiptFor(k, f[2], { seq: 1714 }) },                                                    // (no batch named)
    { ...f[3], receipt: await receiptFor(k, f[3], { seq: 1715, client_batch_id: `${CLAIM}-r2-p1`, git_blob: "9".repeat(40) }) },   // (another blob)
    { ...f[4], receipt: await receiptFor(k, f[4], { seq: 44, client_batch_id: "unrelated" }) },                        // (the site's own seq: as before)
  ]);
  const by = Object.fromEntries(res.map((r) => [r.seq, r]));
  assert.deepEqual(by[40], { seq: 40, wouldCredit: true, wouldCreditSansLedger: true, refuse: [], sigOk: true, credited: false });
  for (const s of [41, 42, 43]) {
    assert.equal(by[s].sigOk, false, String(s));
    assert.ok(by[s].refuse.includes("receipt_mismatch"), `${s}: ${by[s].refuse}`);
  }
  assert.deepEqual(by[44].refuse, []);
  assert.equal(t.db.prepare("SELECT sig_ok FROM sub_accept WHERE seq = 40").get().sig_ok, 1);
  assert.deepEqual(dump(t.db), before, "nothing but sub_accept was written");
  // the same receipt for the same claim's other file (another path): refused, a receipt binds one file
  const [x] = await run(t, [{ ...f[1], receipt: await receiptFor(k, f[0], { seq: 1712, client_batch_id: `${CLAIM}-r1-p1` }) }]);
  assert.ok(x.refuse.includes("receipt_mismatch"), String(x.refuse));
  // another claim's call with this claim's receipt: refused at verify (and not_held in SQL)
  const other = await acceptShadow(t.dbx, "c20261219000000abce", parseAcceptFiles([{ ...f[0], receipt: await receiptFor(k, f[0], { seq: 1712, client_batch_id: `${CLAIM}-r1-p1` }) }]), NOW, t.deps);
  assert.ok(other[0].refuse.includes("receipt_mismatch") && other[0].refuse.includes("not_held"), String(other[0].refuse));
});

// Julian's anti-replay (19 Dec 2026): hz1's seq is its own global counter, signed, never reused; the row stores the
// VERIFIED receipt's (key_id, seq) and one hz1 receipt credits at most one site row (receipt_reused; migration 0015).
const HZSEQ = 1712;
const hzRow = (db, seq) => ({ ...db.prepare("SELECT hz_key_id, hz_seq, would_credit, refuse_reason FROM sub_accept WHERE seq = ?").get(seq) });
// (two site receipts of the same file in this claim: hz1's one receipt, its own seq, made for this claim's batch, verifies for both)
const hzFile = (seq) => file(seq, "proofs/r.lean", { sha256: sha(40), gitBlob: blob(40) });
const hzReceipt = (k, f, o = {}) => receiptFor(k, f, { seq: HZSEQ, client_batch_id: `${CLAIM}-r1-p1`, ...o });

test("receipt id: migration 0015 is a no-op (r14 item 17: no duplicate column, in either order); an existing sub_accept (0002, rows) gets the columns and the unique index from the code", async () => {
  const MIG15 = readFileSync(new URL("../migrations/submissions/0015_sub_accept_hz_receipt.sql", import.meta.url), "utf8");
  const shape = (sqls) => {
    const db = new DatabaseSync(":memory:"); for (const q of sqls) db.exec(q);
    return [db.prepare("PRAGMA table_info(sub_accept)").all().map((x) => ({ ...x })),
      db.prepare("SELECT name, sql FROM sqlite_master WHERE name = 'sub_accept_hz_receipt'").all().map((x) => ({ ...x }))];
  };
  assert.doesNotMatch(MIG15.replace(/^--.*$/gm, ""), /ALTER|UPDATE|DELETE|INSERT|CREATE|DROP/i, "0015 changes nothing");
  assert.deepEqual(shape([MIG, MIG15]), shape([MIG]), "0015 first: nothing");
  const full = shape([...ACCEPT_SCHEMA, ...ACCEPT_HZ_ALTERS, ACCEPT_HZ_INDEX]);
  assert.deepEqual(shape([MIG, MIG15, ...ACCEPT_HZ_ALTERS, ACCEPT_HZ_INDEX]), full, "0002 + 0015 + the code's ALTERs and index = the code's table");
  assert.deepEqual(shape([MIG, ...ACCEPT_HZ_ALTERS, ACCEPT_HZ_INDEX, MIG15, MIG15]), full, "the code first, then 0015 twice: no duplicate column");
  assert.equal(full[1].length, 1, "the unique index");
  // prod: sub_accept made by 0002 (older code), with rows; the action adds the columns once, keeps every row
  const t = await setup([[40, "proofs/r.lean", "claimed", CLAIM, sha(40), blob(40)]]);
  t.db.exec(MIG);
  t.db.prepare(`INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger)
    VALUES (7, 'proofs/old.lean', ?, ?, ?, 0, 0)`).run(sha(7), ISO(-1000), ISO(-1000));
  const { k, deps: dp } = await deps(); t.deps = dp;
  const f = hzFile(40);
  const [r] = await run(t, [{ ...f, receipt: await hzReceipt(k, f) }]);
  assert.deepEqual(r.refuse, []);
  assert.deepEqual(hzRow(t.db, 7), { hz_key_id: null, hz_seq: null, would_credit: 0, refuse_reason: null }, "the old row kept, NULL ids");
  assert.deepEqual(hzRow(t.db, 40), { hz_key_id: k.id, hz_seq: HZSEQ, would_credit: 1, refuse_reason: null });
  // (a new isolate: the columns are there, nothing is altered twice)
  resetAcceptSchema();
  await run(t, [{ ...f, receipt: await hzReceipt(k, f) }]);
  assert.equal(t.db.prepare("SELECT COUNT(*) AS n FROM sub_accept").get().n, 2);
  // the backstop: a second row with the same (key_id, seq) cannot be written at all
  assert.throws(() => t.db.prepare("UPDATE sub_accept SET hz_key_id = ?, hz_seq = ? WHERE seq = 7").run(k.id, HZSEQ), /UNIQUE/);
});

test("receipt id: one hz1 receipt credits at most one row (receipt_reused across two site seqs); the same row sent again is fine", async () => {
  const t = await setup([[40, "proofs/r.lean", "claimed", CLAIM, sha(40), blob(40)], [41, "proofs/r.lean", "claimed", CLAIM, sha(40), blob(40)]]);
  const { k, deps: dp } = await deps(); t.deps = dp;
  const f40 = hzFile(40), f41 = hzFile(41), X = await hzReceipt(k, f40);
  const [a] = await run(t, [{ ...f40, receipt: X }]);
  assert.deepEqual([a.wouldCredit, a.refuse, a.sigOk], [true, [], true]);
  assert.deepEqual(hzRow(t.db, 40), { hz_key_id: k.id, hz_seq: HZSEQ, would_credit: 1, refuse_reason: null });
  // the same row sent again (a later wave, a retry): it keeps its receipt, still creditable
  const [a2] = await run(t, [{ ...f40, receipt: X }], new Date(NOW.getTime() + 60_000));
  assert.deepEqual([a2.wouldCredit, a2.refuse], [true, []]);
  assert.deepEqual(hzRow(t.db, 40), { hz_key_id: k.id, hz_seq: HZSEQ, would_credit: 1, refuse_reason: null });
  assert.equal(t.db.prepare("SELECT seen FROM sub_accept WHERE seq = 40").get().seen, 2);
  // another site row presenting the same hz1 receipt (40 out of the way, so nothing else refuses 41): refused, no slot
  t.db.exec("UPDATE sub_queue SET state = 'rejected', claim = NULL, claim_until = NULL WHERE seq = 40");
  const [b] = await run(t, [{ ...f41, receipt: X }]);
  assert.deepEqual([b.wouldCredit, b.wouldCreditSansLedger, b.refuse, b.sigOk], [false, false, ["receipt_reused"], true]);
  assert.deepEqual(hzRow(t.db, 41), { hz_key_id: null, hz_seq: null, would_credit: 0, refuse_reason: "receipt_reused" });
  assert.deepEqual(hzRow(t.db, 40).hz_seq, HZSEQ, "the first row keeps it");
  // ... and again, still refused (never credited by a retry)
  const [b2] = await run(t, [{ ...f41, receipt: X }]);
  assert.deepEqual(b2.refuse, ["receipt_reused"]);
  // the same receipt for both rows in ONE call: the first takes it, the second is refused, the batch does not fail
  const u = await setup([[40, "proofs/r.lean", "claimed", CLAIM, sha(40), blob(40)], [41, "proofs/r.lean", "claimed", CLAIM, sha(40), blob(40)]]);
  u.deps = dp;
  const res = await run(u, [{ ...f40, receipt: X }, { ...f41, receipt: X }]);
  assert.deepEqual(res.map((x) => [x.seq, x.wouldCredit]), [[40, true], [41, false]]);
  assert.ok(res[1].refuse.includes("receipt_reused"));
  assert.deepEqual([hzRow(u.db, 40).hz_seq, hzRow(u.db, 41).hz_seq], [HZSEQ, null]);
});

test("receipt id: an unverified receipt never takes the slot; a different hz1 seq is not a reuse", async () => {
  const t = await setup([[40, "proofs/r.lean", "claimed", CLAIM, sha(40), blob(40)], [41, "proofs/r.lean", "claimed", CLAIM, sha(40), blob(40)]]);
  const { k, deps: dp } = await deps(); t.deps = dp;
  const other = await makeKey();
  const f40 = hzFile(40), f41 = hzFile(41), X = await hzReceipt(k, f40);
  // 40 with X's record under a bad signature, then with the same record signed by a key not trusted: neither verifies
  const [a] = await run(t, [{ ...f40, receipt: { ...X, sig: Buffer.alloc(64, 1).toString("base64") } }]);
  assert.deepEqual([a.sigOk, a.refuse.includes("bad_sig")], [false, true]);
  assert.deepEqual([hzRow(t.db, 40).hz_key_id, hzRow(t.db, 40).hz_seq], [null, null]);
  const [a2] = await run(t, [{ ...f40, receipt: await hzReceipt(other, f40, { key_id: other.id }) }]);
  assert.deepEqual([a2.sigOk, a2.refuse.includes("unknown_key")], [false, true]);
  assert.deepEqual([hzRow(t.db, 40).hz_key_id, hzRow(t.db, 40).hz_seq], [null, null]);
  // 41 with the real X: the slot is free, it is taken
  t.db.exec("UPDATE sub_queue SET state = 'rejected', claim = NULL, claim_until = NULL WHERE seq = 40");
  const [b] = await run(t, [{ ...f41, receipt: X }]);
  assert.deepEqual([b.wouldCredit, b.refuse], [true, []]);
  assert.deepEqual(hzRow(t.db, 41), { hz_key_id: k.id, hz_seq: HZSEQ, would_credit: 1, refuse_reason: null });
  // 40 now with X: refused receipt_reused (41 holds it); with hz1's other result (another seq) it is not a reuse
  t.db.exec("UPDATE sub_queue SET state = 'claimed', claim = '" + CLAIM + "', claim_until = '" + ISO(3600_000) + "' WHERE seq = 40");
  t.db.exec("UPDATE sub_queue SET state = 'rejected', claim = NULL, claim_until = NULL WHERE seq = 41");
  const [c] = await run(t, [{ ...f40, receipt: X }]);
  assert.deepEqual(c.refuse, ["receipt_reused"]);
  const [d] = await run(t, [{ ...f40, receipt: await hzReceipt(k, f40, { seq: HZSEQ + 1 }) }]);
  assert.deepEqual([d.wouldCredit, d.refuse], [true, []]);
  assert.deepEqual(hzRow(t.db, 40).hz_seq, HZSEQ + 1);
});
