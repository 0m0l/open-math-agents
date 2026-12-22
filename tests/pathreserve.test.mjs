// The final reservation of a path (lib/acceptshadow.ts PATH_RESERVE_*, the queue's path_reserve action; Julian's P1,
// 19 Dec 2026 13:36Z, the cross-lane race): a pull request passed the accepted-hold check, a site receipt of the same
// path was credited at acceptance after it, and the pull request still published: two credit identities for one path.
// Reproduced here against the D1 store's real tables on SQLite (node:sqlite), both orders, the lease's end and recovery,
// the receipt's own landing, the mirror, legacy credited rows, and the shadow unchanged without leases.
// Run: node --experimental-strip-types --no-warnings --test tests/pathreserve.test.mjs   (Node 22.13+, node:sqlite)
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { DatabaseSync } from "node:sqlite";
import { D1SubmitStore } from "../lib/submitstore.ts";
import { ACCEPT_SCHEMA, PR_LEDGER_SCHEMA, acceptShadow, parseAcceptFiles, parsePathReserve, pathReserve, resetAcceptSchema, resetAcceptUnmirrored, resetPrLedgerSchema } from "../lib/acceptshadow.ts";
import { canonicalJson, parseReceiptKeys, verifyReceipt } from "../lib/hzreceipt.ts";

const NOW = new Date("2026-12-19T00:00:00Z");
const ISO = (ms) => new Date(NOW.getTime() + ms).toISOString();
const at = (ms) => new Date(NOW.getTime() + ms);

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
const CLAIM = "c20261219000000abcd", ENV = "e".repeat(40), STMT = "statements/s1.lean", STMT_BLOB = "5".repeat(40);
const P = "proofs/a.lean";
const sha = (n) => String(n % 10).repeat(64), blob = (n) => String(n % 10).repeat(40);
async function setup(rows, { live = true } = {}) {
  resetAcceptSchema(); resetPrLedgerSchema(); resetAcceptUnmirrored();
  const db = new DatabaseSync(":memory:");
  const store = new D1SubmitStore(d1(db));
  await store.init();
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, obs_commit, gen, load_gen) VALUES (1, ?, ?, ?, ?, 3, 2)")
    .run(ENV, ISO(-60_000), ISO(-60_000), ENV);
  db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(STMT, STMT_BLOB);
  for (const [seq, path, state, claim] of rows) {
    db.prepare("INSERT INTO sub_receipts VALUES (?, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(seq, ISO(-86_400_000), path, blob(seq), sha(seq));
    db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, landed_sha, updated_at) VALUES (?, 'sub1', ?, ?, ?, NULL, ?)")
      .run(seq, state, claim ?? null, claim ? ISO(3 * 3600_000) : null, ISO(-60_000));
  }
  for (const q of PR_LEDGER_SCHEMA) db.exec(q);
  db.prepare("INSERT INTO pr_ledger_c9_head (k, gen, next_part, gen_parts, gen_seed, gen_base, done_gen, seeded, through_at, updated_at, from_at) VALUES (1, 1, NULL, 1, 1, 0, 1, 1, ?, ?, '2000-01-01T00:00:00.000Z')").run(ISO(0), ISO(0));
  // (a head seeded by contract 12: its c12_gen = done_gen, as a contract-12 seed's final chunk leaves it (round 3,
  // lib/acceptshadow.ts ledgerSeededC12); added when the head came from the migrations, as the Worker's first use adds it)
  if (!db.prepare("SELECT 1 FROM pragma_table_info('pr_ledger_c9_head') WHERE name = 'c12_gen'").get()) db.exec("ALTER TABLE pr_ledger_c9_head ADD COLUMN c12_gen INTEGER");
  db.exec("UPDATE pr_ledger_c9_head SET c12_gen = done_gen");
  const k = await makeKey();
  const keys = await parseReceiptKeys({ [k.id]: k.pub });
  const deps = { maxAgeMs: 30 * 60_000, verify: (rc, e, now) => verifyReceipt(rc, keys, e, now),
    ...(live ? { live: (q, c, n) => store.acceptCreditStmts(q, c, n) } : {}) };
  return { db, dbx: d1(db), store, k, deps };
}
const file = (seq, path) => ({ seq, path, sha256: sha(seq), gitBlob: blob(seq), envCommit: ENV, verdict: "accepted", prereqs: [{ path: STMT, blob: STMT_BLOB }], admit: "ok", admitAt: ENV, envOnMain: { env: ENV, main: ENV }, replacesBlob: null });
const receiptFor = (k, f, now) => k.sign({
  alg: "ed25519", attempt: 1, bytes: 12, checker_sha256: "c".repeat(64), checks: ["compile", "guard", "axioms"], env_commit: f.envCommit, expires: Math.floor(now.getTime() / 1000) + 3600,
  failed_check: null, git_blob: f.gitBlob, issued: Math.floor(now.getTime() / 1000) - 60, job_id: `j_${f.seq}`, key_id: k.id, lts_check_commit: "1".repeat(40),
  path: f.path, prereqs: f.prereqs.map((p) => ({ ...p, module: "M" })), seq: f.seq, sha256: f.sha256, toolchain: "lean-4.33.1", v: 1, verdict: "accepted",
});
/** The accept of one receipt (the checking server accepted it), at `now`. */
async function accept(t, seq, path, now = NOW) {
  // (the PR ledger and the index stay fresh at `now`: the accept's other reasons are not what this tests)
  t.db.prepare("UPDATE pr_ledger_c9_head SET through_at = ?").run(now.toISOString());
  const f = file(seq, path);
  const [r] = await acceptShadow(t.dbx, CLAIM, parseAcceptFiles([{ ...f, receipt: await receiptFor(t.k, f, now) }]), now, t.deps);
  return r;
}
/** A publisher's reservation right before its push (the queue's path_reserve action). */
const reserve = (t, holder, items, now = NOW, ttl = 1800) => pathReserve(t.dbx, parsePathReserve({ holder, items, ttl }) ?? assert.fail("body"), now);
const row = (t) => t.db.prepare("SELECT kind, holder, seq FROM sub_path_reserve WHERE path = ?").get(P);
const state = (t, seq) => t.db.prepare("SELECT state FROM sub_queue WHERE seq = ?").get(seq).state;

test("the migration (0014) and the code create the same table", () => {
  const MIG = readFileSync(new URL("../migrations/submissions/0014_sub_path_reserve.sql", import.meta.url), "utf8");
  const cols = (sqls) => { const db = new DatabaseSync(":memory:"); for (const q of sqls) db.exec(q); return db.prepare("PRAGMA table_info(sub_path_reserve)").all().map((x) => ({ ...x })); };
  assert.deepEqual(cols([MIG]), cols(ACCEPT_SCHEMA));
  assert.equal(cols([MIG]).length, 7);
});

test("the body: holder, 1-200 distinct paths (paths or items with a seq), ttl 300-3600", () => {
  assert.deepEqual(parsePathReserve({ holder: "batch:7", paths: [P] }), { holder: "batch:7", ttl: 1800, items: [{ path: P, seq: null }] });
  assert.deepEqual(parsePathReserve({ holder: "site:c1", items: [{ path: P, seq: 9 }], ttl: 300 }).items, [{ path: P, seq: 9 }]);
  for (const b of [{ paths: [P] }, { holder: "x y", paths: [P] }, { holder: "h", paths: [] }, { holder: "h", paths: ["../a.lean"] },
    { holder: "h", paths: [P, P] }, { holder: "h", paths: [P], ttl: 10 }, { holder: "h", paths: [P], ttl: 7200 },
    { holder: "h", items: [{ path: P, seq: 0 }] }, { holder: "h", paths: Array.from({ length: 201 }, (_, i) => `proofs/p${i}.lean`) }]) {
    assert.equal(parsePathReserve(b), null, JSON.stringify(b).slice(0, 80));
  }
});

test("Julian's race, order 1 (reproduced): the PR passed its hold check, THEN the receipt is credited at acceptance: the PR's reservation right before its push is refused, so it does not publish", async () => {
  const t = await setup([[60, P, "claimed", CLAIM]]);
  // (the PR's filing-order check ran earlier and saw no accepted receipt: nothing on the site said otherwise)
  const r = await accept(t, 60, P, at(60_000));
  assert.deepEqual([r.credited, r.refuse], [true, []]);
  assert.deepEqual({ ...row(t) }, { kind: "accept", holder: "receipt:60", seq: 60 });
  // the PR's publisher, right before its push
  const pr = await reserve(t, "batch:7", [{ path: P }], at(120_000));
  assert.deepEqual(pr.results[P], { ok: false, by: "receipt 60" }, "not reserved: not pushed (held)");
  assert.deepEqual({ ...row(t) }, { kind: "accept", holder: "receipt:60", seq: 60 }, "the accept's reservation stays");
  assert.equal(state(t, 60), "accepted", "nothing revoked");
  // the merger's slot and the publisher: the same
  for (const h of ["merger:9", "publisher", "durable-writer"]) assert.equal((await reserve(t, h, [{ path: P }], at(130_000))).results[P].ok, false);
});

test("order 2 (the reverse): the PR's publisher reserved first; the receipt accepted after it is NOT credited ('path_reserved') and stays on the normal landing path", async () => {
  const t = await setup([[60, P, "claimed", CLAIM]]);
  const pr = await reserve(t, "batch:7", [{ path: P }], NOW);
  assert.deepEqual(pr.results[P], { ok: true });
  const r = await accept(t, 60, P, at(60_000));
  assert.equal(r.credited, false);
  assert.ok(r.refuse.includes("path_reserved"), r.refuse.join(","));
  assert.deepEqual(r.refuse, ["path_reserved"], "nothing else refuses it: the reservation alone");
  assert.equal(state(t, 60), "claimed", "still the claim's: the lane lands or rejects it by the git rules");
  assert.deepEqual({ ...row(t) }, { kind: "publish", holder: "batch:7", seq: null });
  // another publisher (a second PR on the same path) is not excluded: the git rules decide between pull requests
  assert.equal((await reserve(t, "merger:8", [{ path: P }], at(90_000))).results[P].ok, true);
});

test("a crash between reserve and push: the lease blocks acceptance until it ends AND the index of main was observed after; then it is dead (released), or its push is on main (honoured: path_on_main)", async () => {
  const t = await setup([[60, P, "claimed", CLAIM]]);
  await reserve(t, "batch:7", [{ path: P }], NOW, 300);   // (lease until NOW + 5 min)
  // after the lease's end, but the index of main still from before it: a push made under it may not be in it yet
  let r = await accept(t, 60, P, at(10 * 60_000));
  assert.ok(r.refuse.includes("path_reserved"), "an expired lease still holds until main is observed after it");
  // main observed after the lease ended, without the path: the push never landed; the lease is dead
  t.db.prepare("UPDATE main_sync SET observed_at = ?, synced_at = ? WHERE k = 1").run(ISO(9 * 60_000), ISO(9 * 60_000));
  r = await accept(t, 60, P, at(11 * 60_000));
  assert.deepEqual([r.credited, r.refuse], [true, []], "released by time: credited");
  assert.equal(row(t).kind, "accept", "the dead lease is replaced by the accept's reservation");

  // honoured: the push DID land under the lease: the index observed after it has the path; path_on_main refuses
  const u = await setup([[61, P, "claimed", CLAIM]]);
  await reserve(u, "batch:7", [{ path: P }], NOW, 300);
  u.db.prepare("UPDATE main_sync SET observed_at = ?, synced_at = ? WHERE k = 1").run(ISO(9 * 60_000), ISO(9 * 60_000));
  u.db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(P, "9".repeat(40));
  const s = await accept(u, 61, P, at(11 * 60_000));
  assert.equal(s.credited, false);
  assert.ok(s.refuse.includes("path_on_main") && !s.refuse.includes("path_reserved"), s.refuse.join(","));
});

test("a reservation is renewed before every push attempt and never shortened by a shorter one", async () => {
  const t = await setup([[60, P, "claimed", CLAIM]]);
  await reserve(t, "batch:7", [{ path: P }], NOW, 3600);
  await reserve(t, "merger:8", [{ path: P }], at(60_000), 300);
  const end = t.db.prepare("SELECT expires_at FROM sub_path_reserve WHERE path = ?").get(P).expires_at;
  assert.equal(end, ISO(3600_000));
});

test("the site's own landing of a receipt (seq) is never held by that receipt's own acceptance; another receipt's landing is", async () => {
  const t = await setup([[60, P, "claimed", CLAIM], [61, P, "claimed", CLAIM]]);
  assert.equal((await accept(t, 60, P, at(60_000))).credited, true);
  assert.deepEqual((await reserve(t, "site:c1", [{ path: P, seq: 60 }], at(120_000))).results[P], { ok: true });
  assert.equal(row(t).kind, "accept", "its own landing keeps the accept's reservation");
  assert.deepEqual((await reserve(t, "site:c1", [{ path: P, seq: 61 }], at(120_000))).results[P], { ok: false, by: "receipt 60" });
  // and the site lane's own lease of receipt 61 never refuses 61's own accept as 'path_reserved'
  const u = await setup([[61, "proofs/b.lean", "claimed", CLAIM]]);
  await reserve(u, "site:c2", [{ path: "proofs/b.lean", seq: 61 }], NOW);
  assert.ok(!(await accept(u, 61, "proofs/b.lean", at(60_000))).refuse.includes("path_reserved"));
});

test("once the accepted receipt's mirror is done, its reservation no longer holds publishers (the bytes are on main: the git rules decide)", async () => {
  const t = await setup([[60, P, "claimed", CLAIM]]);
  assert.equal((await accept(t, 60, P, at(60_000))).credited, true);
  t.db.prepare("UPDATE sub_accept SET mirror_state = 'done', mirror_sha = ? WHERE seq = 60").run("a".repeat(40));
  assert.deepEqual((await reserve(t, "batch:7", [{ path: P }], at(120_000))).results[P], { ok: true });
});

test("a receipt credited before sub_path_reserve existed (state 'accepted', mirror pending, no reservation row) holds its path too", async () => {
  const t = await setup([[60, P, "claimed", CLAIM]]);
  assert.equal((await accept(t, 60, P, at(60_000))).credited, true);
  t.db.prepare("DELETE FROM sub_path_reserve").run();
  assert.deepEqual((await reserve(t, "batch:7", [{ path: P }, { path: "proofs/z.lean" }], at(120_000))).results,
    { [P]: { ok: false, by: "receipt 60" }, "proofs/z.lean": { ok: true } });
});

test("shadow (no live credit): no lease, no change: the same decision as before for every row; with a lease, the shadow records 'path_reserved' and credits nothing", async () => {
  const t = await setup([[60, P, "claimed", CLAIM], [62, "proofs/c.lean", "claimed", CLAIM]], { live: false });
  const a = await accept(t, 60, P, at(60_000));
  assert.deepEqual([a.wouldCredit, a.credited, a.refuse], [true, false, []]);
  assert.equal(t.db.prepare("SELECT count(*) AS n FROM sub_path_reserve").get().n, 0, "the shadow writes no reservation");
  await reserve(t, "batch:7", [{ path: "proofs/c.lean" }], at(60_000));
  const c = await accept(t, 62, "proofs/c.lean", at(90_000));
  assert.deepEqual([c.wouldCredit, c.credited, c.refuse], [false, false, ["path_reserved"]]);
  assert.equal(state(t, 62), "claimed");
});
