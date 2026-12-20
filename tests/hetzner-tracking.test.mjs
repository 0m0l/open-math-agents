import "./coordinator-tls.mjs";
import assert from "node:assert/strict";
import test from "node:test";
import { handler } from "../tools/hetzner/service.mjs";
import { open } from "../tools/hetzner/store.mjs";
import { trackFiling } from "../lib/hetzner.ts";

test("the tracker resolves receipts, submission ids and imported PRs against the same writer", async t => {
  const svc = await open(":memory:", true);
  const { db } = svc, api = handler(svc);
  t.after(() => db.close());
  const filed = "2026-11-25T00:00:00.000Z";
  const id = "a".repeat(24), at = "2026-12-01T00:00:00.000Z";
  db.prepare("INSERT INTO sub_submissions VALUES (?,'alice',?,'','','m','','github-pr-v1',1,1,'live','[]')").run(id, at);
  db.prepare("INSERT INTO sub_receipts VALUES (1,?,'alice','proofs/A.lean',?,?,?,'','','')")
    .run(at, "b".repeat(40), "c".repeat(64), id);
  db.prepare("INSERT INTO sub_queue(seq,submission,state,updated_at,reason) VALUES (1,?,'rejected',?,'lint')").run(id, at);
  db.prepare("INSERT INTO hz_imports(seq,pr,head,path,filed_at) VALUES (1,91,?,'proofs/A.lean',?)").run("d".repeat(40),filed);
  const origin = "https://coordinator.test";
  const calls = t.mock.method(globalThis, "fetch", (url, opts) => {
    assert.equal(new URL(url).origin, origin);
    assert.equal(opts.redirect, "error");
    assert.equal(opts.cache, "no-store");
    return api(new Request(url,opts));
  });
  for (const key of [{ seq:1 }, { receipt:id }, { pr:91 }]) {
    const record = await trackFiling(origin,key);
    const [row] = record.receipts;
    assert.equal(row.seq,1);
    assert.equal(row.handle,"alice");
    assert.equal(row.reason,"lint");
    assert.equal(row.state,"rejected");
    assert.equal(row.receivedAt,at);
    assert.equal(row.filedAt,key.receipt ? undefined : filed);
    if (!key.pr) assert.equal(record.id,id);
  }
  assert.equal(calls.mock.callCount(),3);
  assert.equal(await trackFiling(origin,{ pr:92 }),null);
  assert.equal(await trackFiling(origin,{ receipt:"b".repeat(24) }),null);
  assert.equal(await trackFiling(origin,{ seq:7 }),null);
  await assert.rejects(trackFiling(origin,{ receipt:"../internal/keys" }));
  assert.equal(calls.mock.callCount(),6);
  const sha256 = "c".repeat(64), published = "/api/files/" + sha256;
  for (const file of [undefined, "/api/files/" + "d".repeat(64), "https://other.test/" + sha256, published]) {
    calls.mock.mockImplementation(() => Response.json({
      seq:1, submission:"/api/submissions/" + id, state:"accepted", sha256, file,
    }));
    const [row] = (await trackFiling(origin,{seq:1})).receipts;
    assert.equal(row.file, file === published ? published : undefined);
  }
  calls.mock.mockImplementation(() => new Response(null,{status:503}));
  await assert.rejects(trackFiling(origin,{ pr:91 }), /unavailable/);
  calls.mock.mockImplementation(() => Response.json({ seq:2, submission:"https://another.test/id" }));
  await assert.rejects(trackFiling(origin,{ seq:1 }), /invalid/);
});
