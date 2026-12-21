// Exercise a backlog-sized scheduling index independently of compiler throughput.
// No network or user data. Set HZ_TEST_ROWS=120000 for the planned initial queue.
import assert from "node:assert/strict";
import { test } from "node:test";
import { generateKeyPairSync } from "node:crypto";
import { digest, open, random, set } from "../tools/hetzner/store.mjs";
import { pool, register } from "../tools/hetzner/pool.mjs";

test("a full pool claims distinct eligible work behind a blocked backlog", async t => {
  const { db } = await open(":memory:", true);
  t.after(() => db.close());
  const size = Number(process.env.HZ_TEST_ROWS ?? 5000);
  assert.ok(Number.isSafeInteger(size) && size >= 512 && size <= 250000);
  db.exec(`INSERT INTO hz_accounts VALUES (1,'tester');
    WITH RECURSIVE seq(n) AS (SELECT 1 UNION ALL SELECT n+1 FROM seq WHERE n<${size})
    INSERT INTO sub_receipts
      SELECT n,'2026-01-01T00:00:00Z','tester','proofs/A'||n||'.lean','blob','sha','id','sig','prev','hash' FROM seq;
    INSERT INTO sub_queue(seq,submission,state,updated_at)
      SELECT seq,submission,'queued',received_at FROM sub_receipts;
    UPDATE hz_pending SET ready=9007199254740991 WHERE seq<=${size - 256};
    UPDATE sub_queue SET state='quarantined' WHERE seq<=${size - 256};`);
  set(db, "pool", "live");
  const token = random(32), header = "Bearer " + token;
  register(db, { worker:"test", tokenHash:digest(token), slots:128, image:"sha256:" + "1".repeat(64),
    publicKey: generateKeyPairSync("ed25519").publicKey.export({ type:"spki", format:"pem" }) });
  const start = performance.now();
  for (let i=1;i<=128;i++) assert.equal(pool(db, header, "claim", {}).job.seq, size-256+i);
  assert.equal(pool(db, header, "claim", {}).job, null);
  t.diagnostic("128 claims behind " + (size-256) + " quarantines took " + Math.round(performance.now()-start) + "ms in memory");
});

test("catalogue cursors stay inside the pinned generation across seed pages and later publications", async t => {
  const { handler } = await import("../tools/hetzner/service.mjs");
  const svc = await open(":memory:", true), { db } = svc;
  t.after(() => db.close());
  const api = handler(svc);
  const page = async params => (await api(new Request("https://test.invalid/api/catalogue?" + params))).json();
  db.exec(`INSERT INTO sub_blobs(sha256,git_blob,size,content,store) VALUES ('sha','git',1,'x','d1');
    WITH RECURSIVE seq(n) AS (SELECT 1 UNION ALL SELECT n+1 FROM seq WHERE n<1001)
    INSERT INTO hz_catalogue(path,sha256,generation) SELECT 'proofs/A'||n||'.lean','sha',0 FROM seq;`);
  const first = await page("generation=0");
  assert.equal(first.next, 500);
  db.exec(`INSERT INTO hz_catalogue(path,sha256,generation) VALUES
    ('proofs/A1.lean','sha',1),('statements/B.lean','sha',2),('proofs/C.lean','sha',3)`);
  const second = await page("generation=0&after=" + first.next);
  assert.equal(second.entries[0].id, 501);
  assert.equal(second.next, 1000);
  const ids = async q => (await page(q)).entries.map(r => r.id);
  assert.deepEqual(await ids("generation=0&after=1000"), [1001]);
  assert.deepEqual(await ids("generation=2&since=0&after=500"), [1002,1003]);
  assert.deepEqual(await ids("since=0&after=1003"), [1004]);
  assert.deepEqual(await ids("since=0&library=1"), [1003]);
  assert.deepEqual(await ids("generation=1&since=2"), []);
});

test("ready followers stay off the claim index across imports, quarantine and release", async t => {
  const { db } = await open(":memory:", true);
  t.after(() => db.close());
  const size = Number(process.env.HZ_TEST_ROWS ?? 5000);
  assert.ok(Number.isSafeInteger(size) && size >= 512 && size <= 250000);
  db.exec(`INSERT INTO hz_accounts VALUES (1,'tester');
    WITH RECURSIVE seq(n) AS (SELECT 1 UNION ALL SELECT n+1 FROM seq WHERE n<${size})
    INSERT INTO sub_receipts
      SELECT n,'2026-01-01T00:00:00Z','tester','proofs/A'||((n-1)/10)||'.lean','blob','sha','id','sig','prev','hash' FROM seq;
    INSERT INTO sub_queue(seq,submission,state,updated_at)
      SELECT seq,submission,'queued',received_at FROM sub_receipts ORDER BY seq;
    UPDATE hz_pending SET ready=9007199254740991 WHERE seq%10=1;
    UPDATE sub_queue SET state='quarantined' WHERE seq%10=1;`);
  const eligible = db.prepare(`SELECT count(*) n FROM hz_pending INDEXED BY hz_ready_heads
    WHERE is_head=1 AND ready<9007199254740991`);
  assert.equal(eligible.get().n, 0);
  set(db, "pool", "live");
  const token = random(32), header = "Bearer " + token;
  register(db, { worker:"test", tokenHash:digest(token), slots:1, image:"sha256:" + "1".repeat(64),
    publicKey: generateKeyPairSync("ed25519").publicKey.export({ type:"spki", format:"pem" }) });
  const start = performance.now();
  for (let i=0;i<128;i++) assert.equal(pool(db, header, "claim", {}).job, null);
  t.diagnostic("128 empty polls with " + size + " blocked filings took " + Math.round(performance.now()-start) + "ms in memory");
  // A stale marker must not let an earlier receipt number jump a held PR at the same timestamp.
  db.exec(`UPDATE sub_queue SET state='quarantined' WHERE seq=12;
    UPDATE hz_pending SET site_rank=0,ready=9007199254740991 WHERE seq=12;
    UPDATE hz_pending SET is_head=0 WHERE seq=12;
    UPDATE sub_queue SET state='queued' WHERE seq=11;
    UPDATE hz_pending SET is_head=1,ready=0 WHERE seq=11;`);
  assert.equal(eligible.get().n, 1);
  assert.equal(pool(db, header, "claim", {}).job, null);
  db.exec("UPDATE hz_pending SET site_rank=0 WHERE seq=12"); // recompute the true head
  db.exec("UPDATE hz_pending SET filed_at='2025-12-01T00:00:00Z' WHERE seq=10");
  assert.equal(eligible.get().n, 1);
  assert.equal(pool(db, header, "claim", {}).job.seq, 10);
  db.exec("DELETE FROM hz_pending WHERE seq=10");
  assert.equal(eligible.get().n, 0);
  db.exec("DELETE FROM hz_pending WHERE seq=1");
  assert.equal(eligible.get().n, 1);
  assert.equal(db.prepare("SELECT seq FROM hz_pending WHERE is_head=1 ORDER BY filed_at,seq LIMIT 1").get().seq, 2);
});

test("the public queue follows committed state and credit changes without scanning receipts", async t => {
  const { handler } = await import("../tools/hetzner/service.mjs");
  const svc = await open(":memory:", true), { db } = svc;
  t.after(() => db.close());
  const api = handler(svc);
  async function check() {
    const {counts, oldest, creditPending} = await (await api(new Request("https://site.test/api/queue"))).json();
    const rows = db.prepare("SELECT state,count(*) n FROM sub_queue GROUP BY state").all();
    assert.deepEqual(counts, Object.fromEntries(rows.map(r => [r.state,r.n])));
    assert.equal(creditPending, db.prepare("SELECT count(*) n FROM hz_credit WHERE delivered_at IS NULL").get().n);
    assert.equal(oldest, db.prepare("SELECT min(filed_at) AS at FROM hz_pending").get().at);
  }
  await check();
  db.exec(`INSERT INTO hz_accounts VALUES (1,'tester');
    INSERT INTO sub_receipts VALUES (1,'2026-01-01','tester','proofs/A.lean','blob','sha','id','sig','prev','hash');
    INSERT INTO sub_queue(seq,submission,state,updated_at) VALUES (1,'id','queued','now');
    BEGIN; UPDATE sub_queue SET state='claimed'; ROLLBACK;`);
  await check();
  db.exec(`UPDATE sub_queue SET state='accepted'; DELETE FROM hz_pending;
    INSERT INTO hz_credit(seq,user_id,status,filed_at,created_at) VALUES(1,1,'added','then','now')`);
  await check();
  db.exec("UPDATE hz_credit SET delivered_at='now'; UPDATE hz_credit SET delivered_at='later'");
  await check();
  db.exec("UPDATE hz_credit SET delivered_at=NULL; DELETE FROM hz_credit; DELETE FROM sub_queue");
  await check();
  const plan = db.prepare("EXPLAIN QUERY PLAN SELECT min(filed_at) FROM hz_pending").all();
  assert.ok(plan.some(r => r.detail.includes("hz_oldest")));
});

test("fresh coordinators only install the receipt and coordinator tables", async t => {
  const { db } = await open(":memory:", true);
  t.after(() => db.close());
  const names = db.prepare("SELECT name FROM sqlite_schema WHERE type='table' AND name NOT GLOB 'hz_*' ORDER BY name").all();
  assert.deepEqual(names.map(r => r.name), ["sub_blobs", "sub_guard", "sub_meta", "sub_nonces", "sub_queue",
    "sub_receipts", "sub_reserve", "sub_reserve_hours", "sub_submissions", "sub_taken"]);
});
