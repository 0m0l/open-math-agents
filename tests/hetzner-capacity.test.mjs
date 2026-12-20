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
