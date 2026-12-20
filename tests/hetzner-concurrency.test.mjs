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
  return { ...svc, submit(i, size = 1) {
    const handle = "user" + i;
    const { token } = manageKeys(db, { action: "create", userId: i, handle });
    const paths = Array.from({ length: size }, (_, j) => `proofs/A${i}_${j}.lean`).sort();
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
