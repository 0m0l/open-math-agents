import { test } from "node:test";
import assert from "node:assert/strict";
import { CONSENT_V1, gitBlobId, MANIFEST_HEADER, verifyChain } from "../lib/submitcore.ts";
import { digest, manageKeys, open, random, set } from "../tools/hetzner/store.mjs";
import { handler } from "../tools/hetzner/service.mjs";

async function setup(t) {
  const svc = await open(":memory:", true), { db } = svc;
  t.after(() => db.close());
  set(db, "intake", "live");
  const api = handler(svc);
  const content = "fixture", hash = await gitBlobId(Buffer.from(content));
  return { ...svc, api, submit(i, size = 1, prefix = i) {
    const handle = "user" + i;
    const { token } = manageKeys(db, { action: "create", userId: i, handle });
    const paths = Array.from({ length: size }, (_, j) => `proofs/A${prefix}_${j}.lean`).sort();
    const manifest = [MANIFEST_HEADER, "handle " + handle, "agent agent", "model model",
      "time " + new Date().toISOString().slice(0,19) + "Z", "nonce " + random(), "consent " + CONSENT_V1,
      ...paths.map(path => ["file", path, hash, digest(content)].join(" ")), ""].join("\n");
    return api(new Request("https://site.test/api/submit", {
      method: "POST", headers: { authorization: "Bearer " + token },
      body: JSON.stringify({ manifest, signature: "", files: Object.fromEntries(paths.map(path => [path, content])) }),
    }));
  } };
}

test("a full burst appends every batch exactly once to a contiguous receipt log", async t => {
  const { store, submit } = await setup(t);
  const commit = t.mock.method(store, "commit");
  const replies = await Promise.all(Array.from({ length: 32 }, (_, i) => submit(i + 1, 100)));
  for (const reply of replies) {
    assert.equal(reply.status, 200);
    assert.equal((await reply.json()).receipts.length, 100);
  }
  assert.equal(commit.mock.callCount(), 32);
  const rows = await store.receiptsAfter(0, 3200);
  assert.equal(rows.length, 3200);
  assert.ok(await verifyChain(rows));
  assert.equal((await store.head()).hash, rows.at(-1).entryHash);
});

test("bounded FIFO releases on failure and refuses overflow without retaining a reservation", async t => {
  const { db, store, submit } = await setup(t);
  const gate = Promise.withResolvers(), order = [];
  const first = store.withReceiptWriter(async () => {
    await gate.promise;
    throw Error("fixture failure");
  });
  const queued = Array.from({ length: 31 }, (_, i) => store.withReceiptWriter(async () => order.push(i)));
  const busy = await submit(1);
  assert.equal(busy.status, 503);
  assert.equal((await busy.json()).error, "busy");
  assert.equal(db.prepare("SELECT count(*) n FROM sub_reserve").get().n, 0);
  assert.equal(db.isTransaction, false);
  assert.deepEqual(order, []);
  gate.resolve();
  await assert.rejects(first, /fixture failure/);
  await Promise.all(queued);
  assert.deepEqual(order, Array.from({ length: 31 }, (_, i) => i));
  assert.equal((await submit(2)).status, 200);
  assert.equal((await store.head()).seq, 1);
});

test("exact seed copies get a terminal receipt without checker work, claims or credit", async t => {
  const { db, store, submit, api } = await setup(t);
  const seed = async (path, body) => {
    db.prepare("INSERT INTO sub_blobs(sha256,git_blob,size,content) VALUES (?,?,?,?)")
      .run(digest(body), await gitBlobId(Buffer.from(body)), body.length, body);
    db.prepare("INSERT INTO hz_catalogue(path,sha256,generation) VALUES (?,?,0)").run(path, digest(body));
  };
  await seed("proofs/A1_0.lean", "fixture");
  await seed("proofs/A1_1.lean", "a substantially longer incumbent proof body");
  const reply = await (await submit(1, 3)).json();
  assert.deepEqual(reply.receipts.map(r => r.seq), [1,2,3]);
  const get = async path => (await api(new Request("https://site.test" + path))).json();
  const saved = await get("/api/submissions/" + reply.submission);
  assert.deepEqual(saved.receipts.map(r => r.state), ["rejected","queued","queued"]);
  assert.equal(saved.receipts[0].reason, "already_accepted");
  assert.equal((await get("/r/1")).handle, "user1");
  const queue = await get("/api/queue");
  assert.deepEqual(queue.counts, { rejected: 1, queued: 2 });
  assert.equal(queue.creditPending, 0);
  for (const table of ["hz_pending","sub_taken"])
    assert.deepEqual(db.prepare("SELECT seq FROM " + table + " ORDER BY seq").all().map(r => r.seq), [2,3]);
  assert.ok(await verifyChain(await store.receiptsAfter(0, 3)));
  const other = await (await submit(2, 2, 1)).json();
  assert.deepEqual(other.rejected, [{ path: "proofs/A1_1.lean", reason: "identical_to_a_queued_receipt", receipt: 2 }]);
  assert.equal((await get("/r/4")).state, "rejected");
});

test("a claim predating the seed keeps its receipt and priority", async t => {
  const { db, submit } = await setup(t);
  await submit(1);
  db.exec("INSERT INTO hz_catalogue(path,sha256,generation) SELECT path,sha256,0 FROM sub_receipts");
  const duplicate = async i => (await (await submit(i, 1, 1)).json()).rejected[0];
  assert.equal((await duplicate(1)).reason, "already_received");
  assert.equal((await duplicate(2)).reason, "identical_to_a_queued_receipt");
  assert.equal(db.prepare("SELECT seq FROM hz_pending").get().seq, 1);
  db.exec("UPDATE sub_queue SET state='landed' WHERE seq=1; DELETE FROM hz_pending");
  assert.deepEqual(await duplicate(3), { path: "proofs/A1_0.lean", reason: "identical_to_an_earlier_receipt", receipt: 1 });
  assert.equal(db.prepare("SELECT count(*) n FROM sub_receipts").get().n, 1);
});
