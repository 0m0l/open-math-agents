// lib/submitstore.ts, the desk's holds (B(2)), over node:sqlite: deskFinalHolds (one shared set: credited at acceptance,
// or accepted by the checking server and still open), receiptSeqAtOrAfter (the window's first receipt) and
// deskWindowHolds (per path and handle the earliest outstanding receipt of the window, from that receipt on).
// Run: node --experimental-strip-types --no-warnings --test tests/desk-holds-store.test.mjs   (Node 22.13+, node:sqlite)
import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import test from "node:test";
import { D1SubmitStore, INIT_NAMES } from "../lib/submitstore.ts";
import { ACCEPT_SCHEMA } from "../lib/acceptshadow.ts";

function d1(db) {
  const stmt = (sql, args = []) => ({
    bind: (...a) => stmt(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => db.prepare(sql).run(...args),
  });
  return { prepare: (sql) => stmt(sql), batch: async (list) => { const out = []; for (const s of list) out.push(await s.all()); return out; } };
}

const NOW = Date.parse("2026-12-21T12:00:00Z");
const ago = (h) => new Date(NOW - h * 3600_000).toISOString();
const SINCE = ago(24);

async function setup(withAcceptTable = true) {
  const db = new DatabaseSync(":memory:");
  const store = new D1SubmitStore(d1(db));
  await store.init();
  if (withAcceptTable) {
    for (const q of ACCEPT_SCHEMA) db.exec(q);   // (the real table and its partial indexes)
  }
  const add = (seq, path, handle, receivedH, state = "queued") => {
    db.prepare(`INSERT INTO sub_receipts (seq, received_at, handle, path, git_blob, sha256, submission, sig_digest, prev_hash, entry_hash)
      VALUES (?, ?, ?, ?, 'b', 's', 'sub', 'd', 'p', 'e')`).run(seq, ago(receivedH), handle, path);
    db.prepare(`INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (?, 'sub', ?, ?)`).run(seq, state, ago(0));
  };
  const accept = (seq, o = {}) => db.prepare(`INSERT INTO sub_accept (seq, path, sha256, key_id, sig_ok, refuse_reason, outcome, mirror_state,
      accepted_at, updated_at, would_credit, would_credit_sans_ledger) VALUES (?, 'p', 's', ?, ?, ?, ?, ?, ?, ?, 0, 0)`)
    .run(seq, o.key ?? "hz1-1", o.sig ?? 1, o.refuse ?? null, o.outcome ?? null, o.mirror ?? null, ago(0), ago(0));
  return { db, store, add, accept };
}


test("deskWindowHolds: per path and handle the earliest outstanding receipt of the window; stale ones before it never hide it", async () => {
  const { store, add } = await setup();
  add(1, "proofs/a.lean", "old-1", 72);        // stale: before the window
  add(2, "proofs/a.lean", "fresh-1", 3);
  add(3, "proofs/a.lean", "Fresh-1", 2);       // same handle, any case: one entry, the earliest
  add(4, "proofs/a.lean", "fresh-2", 1);
  add(7, "proofs/d.lean", "gone", 1, "rejected");   // decided: not outstanding
  add(8, "proofs/e.lean", "claim-1", 2, "claimed");
  const from = await store.receiptSeqAtOrAfter(SINCE);
  assert.equal(from, 2);
  const h = await store.deskWindowHolds(["proofs/a.lean", "proofs/d.lean", "proofs/e.lean"], from, SINCE);
  assert.deepEqual(Object.fromEntries([...h].map(([p, l]) => [p, l.map((e) => [e.seq, e.handle])])), {
    "proofs/a.lean": [[2, "fresh-1"], [4, "fresh-2"]],
    "proofs/e.lean": [[8, "claim-1"]],
  });
});

test("receiptSeqAtOrAfter: the first receipt of the window by binary search, with gaps; past the end when none", async () => {
  const { store, add } = await setup();
  const hours = [100, 90, 80, 50, 30, 23, 10, 5, 1];
  hours.forEach((h, i) => add(i * 3 + 1, `proofs/x${i}.lean`, "h", h));   // seqs 1, 4, 7, ... (gaps)
  assert.equal(await store.receiptSeqAtOrAfter(ago(24)), 16);              // the 23 h receipt is seq 16
  assert.equal(await store.receiptSeqAtOrAfter(ago(200)), 1);
  assert.equal(await store.receiptSeqAtOrAfter(ago(0)), 26);              // after the last (25)
  const empty = await setup();
  assert.equal(await empty.store.receiptSeqAtOrAfter(ago(24)), 1);
});

test("receiptSeqAtOrAfter: one query whatever the number of receipts (22 Dec: 19 round trips spent the desk's budget far from the database, a 503 each time)", async () => {
  const { db, store, add } = await setup();
  let seq = 0, h = 400;
  for (let i = 0; i < 700; i++) { seq += 1 + (i * 7919) % 3; h -= ((i * 31) % 5) / 10; add(seq, `proofs/y${i}.lean`, "h", h); }   // (gaps, equal times)
  let queries = 0;
  const base = d1(db);
  const counted = new D1SubmitStore({ ...base, prepare: (sql) => { queries++; return base.prepare(sql); } });
  await counted.init();
  for (let t = -20; t <= 420; t += 3.7) {
    const want = db.prepare("SELECT MIN(seq) AS s FROM sub_receipts WHERE received_at >= ?").get(ago(t)).s ?? seq + 1;
    queries = 0;
    assert.equal(await counted.receiptSeqAtOrAfter(ago(t)), want, `${t} h`);
    assert.equal(queries, 1);
  }
  assert.equal(await store.receiptSeqAtOrAfter(ago(1000)), 1);
});

test("init: one round trip once everything is there (22 Dec: 8 on every isolate start); anything missing is made as before", async () => {
  assert.ok(INIT_NAMES.length > 40 && !INIT_NAMES.includes("?"), "every statement of the schema is named");
  const { db } = await setup(false);
  const start = async () => {
    const base = d1(db);
    let trips = 0;
    const count = (s) => ({ bind: (...a) => count(s.bind(...a)), first: async () => { trips++; return s.first(); }, all: async () => { trips++; return s.all(); }, run: async () => { trips++; return s.run(); }, raw: s });
    const store = new D1SubmitStore({ prepare: (q) => count(base.prepare(q)), batch: async (l) => { trips++; return base.batch(l.map((x) => x.raw)); } });
    await store.init();
    return trips;
  };
  assert.ok(await start() > 1, "sub_taken and sub_claim_files are empty: the fills are looked at, as before");
  db.exec("INSERT INTO sub_taken (sha256, path, seq, handle) VALUES ('s', 'proofs/a.lean', 1, 'x'); INSERT INTO sub_claim_files (claim, seq) VALUES ('c', 1)");
  assert.equal(await start(), 1);
  const has = (n) => db.prepare("SELECT COUNT(*) AS n FROM sqlite_master WHERE name = ?").get(n).n;
  for (const n of ["sub_keeps_lone", "sub_receipts_path"]) {
    db.exec(`DROP INDEX ${n}`);
    assert.ok(await start() > 1, n);
    assert.equal(has(n), 1, `${n} is made again`);
    assert.equal(await start(), 1);
  }
  db.exec("DROP INDEX sub_keeps_lone; ALTER TABLE sub_keeps DROP COLUMN lone_at");
  assert.ok(await start() > 1);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pragma_table_info('sub_keeps') WHERE name = 'lone_at'").get().n, 1);
  assert.equal(await start(), 1);
  db.exec("DROP TABLE main_sync");
  assert.ok(await start() > 1);
  assert.equal(has("main_sync"), 1);
});

test("deskFinalHolds checked: an open production-key acceptance of an outstanding receipt, any age or author; not test keys, bad signatures, refused verdicts, decided rows", async () => {
  const { store, add, accept } = await setup();
  add(1, "proofs/a.lean", "me", 100); accept(1);
  add(2, "proofs/b.lean", "x", 100); accept(2, { key: "hz1-test-1" });
  add(3, "proofs/c.lean", "x", 100); accept(3, { sig: 0 });
  add(4, "proofs/d.lean", "x", 100); accept(4, { refuse: "unsigned,not_accepted" });
  add(5, "proofs/e.lean", "x", 100); accept(5, { outcome: "rejected" });
  add(6, "proofs/f.lean", "x", 100); accept(6, { refuse: "earlier_pr" });   // accepted, credit refused for another reason: held
  add(7, "proofs/g.lean", "x", 100, "rejected"); accept(7);                 // receipt no longer outstanding
  add(8, "proofs/a.lean", "y", 10); accept(8);                              // a later one of the same path: the earliest kept
  const { holds, truncated } = await store.deskFinalHolds(false);
  assert.equal(truncated, false);
  assert.deepEqual(Object.fromEntries([...holds].map(([p, e]) => [p, [e.seq, !!e.checked, !!e.accepted]])), {
    "proofs/a.lean": [1, true, false],
    "proofs/f.lean": [6, true, false],
  });
});

test("deskFinalHolds: credited at acceptance (withAccepted, mirror pending) wins over checked; limit marks truncated; no sub_accept table: none", async () => {
  const { store, add, accept } = await setup();
  add(4, "proofs/b.lean", "c-1", 2); accept(4);
  add(5, "proofs/b.lean", "acc-1", 50, "accepted"); accept(5, { mirror: "pending" });
  add(6, "proofs/c.lean", "acc-2", 50, "accepted"); accept(6, { mirror: "done" });
  const r = await store.deskFinalHolds(true);
  assert.equal(r.holds.get("proofs/b.lean").seq, 5);
  assert.equal(r.holds.get("proofs/b.lean").accepted, true);
  assert.equal(r.holds.has("proofs/c.lean"), false);
  const off = await store.deskFinalHolds(false);
  assert.equal(off.holds.get("proofs/b.lean").seq, 4);
  assert.equal((await store.deskFinalHolds(true, 1)).truncated, true);
  const s2 = await setup(false);
  s2.db.exec("DROP TABLE IF EXISTS sub_accept");
  assert.equal((await s2.store.deskFinalHolds(true)).holds.size, 0);
});

test("deskWindowHolds: 200 paths in chunks of 90, all answered", async () => {
  const { store, add } = await setup();
  const paths = Array.from({ length: 200 }, (_, i) => `proofs/p${i}.lean`);
  paths.forEach((p, i) => add(i + 1, p, "other", 1));
  const h = await store.deskWindowHolds(paths, 1, SINCE);
  assert.equal(h.size, 200);
});

test("the window read uses the path index range from the window's first receipt (EXPLAIN)", async () => {
  const { db } = await setup();
  const plan = db.prepare(`EXPLAIN QUERY PLAN SELECT r.path, MIN(r.seq) AS seq, r.handle, r.received_at FROM sub_receipts r INDEXED BY sub_receipts_path
    CROSS JOIN sub_queue q ON q.seq = r.seq WHERE r.path IN (?, ?) AND r.seq >= ? AND r.received_at >= ? AND q.state IN ('queued', 'claimed')
    GROUP BY r.path, lower(r.handle)`).all("a", "b", 1, SINCE).map((x) => x.detail).join(" | ");
  assert.match(plan, /sub_receipts_path \(path=\? AND seq>\?\)/);
});
