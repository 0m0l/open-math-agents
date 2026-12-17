// The backfill of bodies stored in D1 to the Hugging Face bucket (lib/submitstore.ts blobBackfillStep; the Worker's cron
// while SUBMIT_BLOB_BACKFILL is "1" and SUBMIT_BLOB_STORE is "hf"): the D1 store on node:sqlite, the bucket client
// against a mock S3 gateway (fetch stub). A row is cleared only after its body was read back from the bucket and checked;
// a claim never hands out an empty body in place of one.
// Run: node --experimental-strip-types --no-warnings --test tests/hfbackfill.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, writeFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { CONSENT_V1, MANIFEST_HEADER, NAMESPACE, acceptSubmission, gitBlobId, parseKeys, sha256hex } from "../lib/submitcore.ts";
import { blobKey, HfBucket } from "../lib/hfbucket.ts";
import { BACKFILL_BATCH, BACKFILL_RETRY_MINUTES, backfillBatch, blobBackfillStep, D1SubmitStore } from "../lib/submitstore.ts";

const dir = mkdtempSync(join(tmpdir(), "oma-hfbackfill-"));
test.after(() => rmSync(dir, { recursive: true, force: true }));
const enc = new TextEncoder();
execFileSync("ssh-keygen", ["-q", "-N", "", "-C", "ed", "-f", join(dir, "ed"), "-t", "ed25519"]);
const KEY = join(dir, "ed"), PUB = readFileSync(KEY + ".pub", "utf8");
const lookup = async (h) => parseKeys(h.toLowerCase() === "alice" ? PUB : "");
let n = 0;
async function body(handle, files) {
  const lines = [MANIFEST_HEADER, `handle ${handle}`, "agent test-agent", "model test-model", `time ${new Date().toISOString().replace(/\.\d+Z$/, "Z")}`,
    `nonce ${(await sha256hex(String(Math.random()))).slice(0, 32)}`, `consent ${CONSENT_V1}`];
  for (const p of Object.keys(files).sort()) {
    const b = enc.encode(files[p]);
    lines.push(`file ${p} ${await gitBlobId(b)} ${await sha256hex(b)}`);
  }
  const m = lines.join("\n") + "\n", f = join(dir, `m${n++}.txt`);
  writeFileSync(f, m);
  execFileSync("ssh-keygen", ["-Y", "sign", "-q", "-f", KEY, "-n", NAMESPACE, f]);
  return { manifest: m, signature: readFileSync(f + ".sig", "utf8"), files };
}

// --- a mock S3 gateway (as tests/hfblob.test.mjs) ------------------------------------------------------------------
const SECRET = "test-secret-never-sent";
function gateway() {
  const g = { objects: new Map(), calls: [], fail: 0, failGet: false, failPutFor: new Set() };
  g.fetch = async (url, init = {}) => {
    const u = new URL(url), method = init.method ?? "GET", headers = Object.fromEntries(Object.entries(init.headers ?? {}).map(([k, v]) => [k.toLowerCase(), v]));
    g.calls.push({ url, method, headers });
    if (u.host === "cdn.example") {
      const k = u.searchParams.get("k");
      return g.objects.has(k) ? new Response(g.objects.get(k), { status: 200 }) : new Response("", { status: 404 });
    }
    const key = u.pathname.replace(/^\/proof-intake\//, "");
    if (g.fail > 0 || (method === "GET" && g.failGet) || (method === "PUT" && g.failPutFor.has(key))) {
      if (g.fail > 0) g.fail--;
      return new Response("down", { status: 503 });
    }
    assert.match(headers.authorization ?? "", /^AWS4-HMAC-SHA256 Credential=KEYID\/\d{8}\/us-east-1\/s3\/aws4_request,SignedHeaders=[a-z0-9;-]+,Signature=[0-9a-f]{64}$/);
    if (method === "PUT") {
      assert.equal(headers["if-none-match"], "*");
      const bytes = new Uint8Array(init.body);
      if (g.objects.has(key)) return new Response("", { status: 412 });
      g.objects.set(key, bytes);
      return new Response("", { status: 200 });
    }
    if (!g.objects.has(key)) return new Response("", { status: 404 });
    return new Response(null, { status: 302, headers: { location: `https://cdn.example/o?k=${encodeURIComponent(key)}&sig=x` } });
  };
  g.bucket = () => new HfBucket({ endpoint: "https://left-to-solve.s3.hf.co", bucket: "proof-intake", region: "us-east-1", keyId: "KEYID", secret: SECRET, fetch: g.fetch });
  g.puts = () => g.calls.filter((c) => c.method === "PUT").length;
  return g;
}

// --- D1 on node:sqlite (as tests/hfblob.test.mjs), with an optional hook on each statement's rows -------------------
let sqlite = null;
try { sqlite = await import("node:sqlite"); } catch { /* older Node: skipped */ }
const skip = !sqlite && "node:sqlite unavailable";
const dbSize = (db) => Number(db.prepare("PRAGMA page_count").get().page_count) * Number(db.prepare("PRAGMA page_size").get().page_size);
function d1(db, hook = {}) {
  const withMeta = (r) => ({ ...r, meta: { changes: Number(r.changes ?? 0), size_after: dbSize(db) } });
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => {
      let results = db.prepare(sql).all(...args);
      if (hook.all) results = (await hook.all(sql, results)) ?? results;
      return { results };
    },
    run: async () => withMeta(db.prepare(sql).run(...args)),
    _run: () => (/^\s*(SELECT|WITH)/i.test(sql) ? { results: db.prepare(sql).all(...args), meta: withMeta({}).meta } : withMeta(db.prepare(sql).run(...args))),
  });
  return {
    prepare: (sql) => mk(sql, []),
    async batch(stmts) {
      db.exec("BEGIN");
      try { const out = stmts.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; }
    },
  };
}
const FAR = "2999-01-01T00:00:00Z";
const blobs = (db) => db.prepare("SELECT rowid AS rid, sha256, size, content, store FROM sub_blobs ORDER BY rowid").all().map((r) => ({ ...r }));
const quiet = async (f) => { const e = console.error; console.error = () => {}; try { return await f(); } finally { console.error = e; } };
const clockAt = (t) => { const c = () => c.t; c.t = t; return c; };

/** A database whose bodies are all in D1 (as before SUBMIT_BLOB_STORE=hf): one submission per file, live (queued). */
async function seeded(contents) {
  const db = new sqlite.DatabaseSync(":memory:"), sd = new D1SubmitStore(d1(db));
  for (const [i, c] of contents.entries()) {
    const r = await acceptSubmission(sd, lookup, await body("alice", { [`proofs/b${i}.lean`]: c }), new Date(), { live: true });
    assert.equal(r.ok, true, JSON.stringify(r));
  }
  return db;
}
const hfStore = (db, g, hook) => new D1SubmitStore(d1(db, hook), { blobStore: { mode: "hf", bucket: g ? g.bucket() : null } });

test("happy path: every body copied, read back, then cleared; claims and credit read them from the bucket", { skip }, async () => {
  const bodies = ["theorem a : True := trivial\n", "theorem b : 1 = 1 := rfl\n", "-- c\n".repeat(500)];
  const db = await seeded(bodies), g = gateway(), s = hfStore(db, g);
  assert.equal(await s.blobBackfillState(), null, "progress before the first step");
  const t = clockAt(Date.parse("2026-12-18T00:00:00Z"));
  const out = await blobBackfillStep(s, { flag: "1", mode: "hf", batch: "100", now: t });
  assert.equal(out.ran, true, JSON.stringify(out));
  assert.deepEqual([out.picked, out.attempted, out.moved, out.created, out.existed, out.failed, out.mismatch, out.stopped, out.done, out.remainingAtMost],
    [3, 3, 3, 3, 0, 0, 0, "end", true, 0]);
  assert.equal(out.bytes, bodies.reduce((a, b) => a + enc.encode(b).length, 0));
  assert.ok(blobs(db).every((r) => r.content === "" && r.store === "hf"));
  for (const b of bodies) assert.equal(new TextDecoder().decode(g.objects.get(blobKey(await sha256hex(b)))), b);
  // each body: one PUT and one GET read back (two requests with the redirect), nothing else
  assert.equal(g.puts(), 3);
  assert.ok(!JSON.stringify(g.calls).includes(SECRET));
  const st = await s.blobBackfillState(t.t + 60_000);
  assert.deepEqual([st.started, st.moved, st.created, st.failed, st.retryPending, st.remainingAtMost, st.done, st.steps], [true, 3, 3, 0, 0, 0, true, 1]);
  // the next step: nothing to do (no bucket call)
  const calls = g.calls.length;
  const again = await blobBackfillStep(s, { flag: "1", mode: "hf", now: t });
  assert.deepEqual([again.picked, again.moved, again.done], [0, 0, true]);
  assert.equal(g.calls.length, calls);
  // the queue hands the contents out as before
  const files = await s.claim(10, 8e6, "claimbfaaaa", 3600, new Date(), FAR);
  assert.deepEqual(files.map((f) => f.content).sort(), [...bodies].sort());
  const rc = await s.receiptForCredit(files[0].seq);
  assert.equal(rc.content, files[0].content);
  assert.equal(rc.bodyUnavailable, undefined);
});

test("D1's size: clearing the moved contents gives their pages back (node:sqlite reports page_count with the freelist)", { skip }, async () => {
  const db = await seeded(Array.from({ length: 20 }, (_, i) => `-- ${i}\n` + "x".repeat(40_000)));
  const free = () => Number(db.prepare("PRAGMA freelist_count").get().freelist_count);
  const before = free(), g = gateway(), s = hfStore(db, g);
  const out = await blobBackfillStep(s, { flag: "1", mode: "hf" });
  assert.equal(out.moved, 20);
  // (plain SQLite without auto_vacuum: the pages go to the freelist, reused by later inserts; D1 measured shrinking at once)
  assert.ok(free() - before > 150, `freelist ${before} -> ${free()}`);
});

test("412: a body the bucket holds already (the same bytes) counts as stored, and the row is cleared", { skip }, async () => {
  const db = await seeded(["p412\n", "q412\n"]), g = gateway();
  g.objects.set(blobKey(await sha256hex("p412\n")), enc.encode("p412\n"));
  const out = await blobBackfillStep(hfStore(db, g), { flag: "1", mode: "hf" });
  assert.deepEqual([out.moved, out.created, out.existed, out.failed], [2, 1, 1, 0]);
  assert.ok(blobs(db).every((r) => r.store === "hf" && r.content === ""));
});

test("read-back mismatch: never cleared, counted, tried again later; cleared once the bucket holds the right bytes", { skip }, async () => {
  const db = await seeded(["good\n", "bad\n"]), g = gateway(), s = hfStore(db, g);
  const badKey = blobKey(await sha256hex("bad\n"));
  g.objects.set(badKey, enc.encode("other bytes"));   // (a 412 on the PUT, then other bytes read back)
  const t = clockAt(Date.parse("2026-12-18T00:00:00Z"));
  const out = await quiet(() => blobBackfillStep(s, { flag: "1", mode: "hf", now: t }));
  assert.deepEqual([out.moved, out.failed, out.mismatch, out.done], [1, 1, 1, false]);
  const bad = blobs(db).find((r) => r.sha256 === badKey.split("/")[2].slice(0, 64));
  assert.deepEqual([bad.content, bad.store], ["bad\n", "d1"]);
  assert.equal(db.prepare("SELECT reason FROM sub_blob_backfill_retry").get().reason, "readback_mismatch");
  // the same bytes read back through a store that does not check them (a fake bucket) still do not clear it
  const liar = { put: async () => "exists", get: async () => "not the body" };
  const s2 = new D1SubmitStore(d1(db), { blobStore: { mode: "hf", bucket: liar } });
  t.t += (BACKFILL_RETRY_MINUTES + 1) * 60_000;
  const out2 = await quiet(() => s2.blobBackfillStep({ now: t }));
  assert.deepEqual([out2.retried, out2.moved, out2.mismatch], [1, 0, 1]);
  assert.equal(blobs(db).find((r) => r.content === "bad\n").store, "d1");
  // the right bytes in the bucket (a person replaced them): the next due retry clears it
  g.objects.set(badKey, enc.encode("bad\n"));
  t.t += 2 * BACKFILL_RETRY_MINUTES * 60_000 + 60_000;
  const out3 = await blobBackfillStep(s, { flag: "1", mode: "hf", now: t });
  assert.deepEqual([out3.retried, out3.moved, out3.done, out3.remainingAtMost], [1, 1, true, 0]);
  const st = await s.blobBackfillState(t.t + 60_000);
  assert.deepEqual([st.moved, st.mismatch, st.retryPending], [2, 2, 0]);
});

test("PUT failure: skipped and counted, the cursor goes on, the row is tried again only once due", { skip }, async () => {
  const db = await seeded(["one\n", "two\n", "three\n"]), g = gateway(), s = hfStore(db, g);
  const twoKey = blobKey(await sha256hex("two\n"));
  g.failPutFor.add(twoKey);
  const t = clockAt(Date.parse("2026-12-18T00:00:00Z"));
  const out = await quiet(() => blobBackfillStep(s, { flag: "1", mode: "hf", now: t }));
  assert.deepEqual([out.moved, out.failed, out.mismatch, out.done, out.remainingAtMost], [2, 1, 0, false, 1]);
  assert.deepEqual(blobs(db).map((r) => [r.content === "" ? "" : r.content, r.store]), [["", "hf"], ["two\n", "d1"], ["", "hf"]]);
  assert.equal(db.prepare("SELECT reason FROM sub_blob_backfill_retry").get().reason, "put_503");
  // not due yet: nothing tried
  t.t += 60_000;
  g.failPutFor.clear();
  const early = await blobBackfillStep(s, { flag: "1", mode: "hf", now: t });
  assert.deepEqual([early.picked, early.moved], [0, 0]);
  t.t += BACKFILL_RETRY_MINUTES * 60_000;
  const later = await blobBackfillStep(s, { flag: "1", mode: "hf", now: t });
  assert.deepEqual([later.retried, later.moved, later.done], [1, 1, true]);
  assert.ok(blobs(db).every((r) => r.store === "hf"));
  // the bucket down altogether: nothing cleared, every row waits
  const db2 = await seeded(["x1\n", "x2\n"]), g2 = gateway();
  g2.fail = 100;
  const down = await quiet(() => blobBackfillStep(hfStore(db2, g2), { flag: "1", mode: "hf" }));
  assert.deepEqual([down.moved, down.failed], [0, 2]);
  assert.ok(blobs(db2).every((r) => r.store === "d1" && r.content !== ""));
});

test("time budget: no row started after it; the cursor stops at the last row tried, the next step goes on", { skip }, async () => {
  const db = await seeded(["r1\n", "r2\n", "r3\n", "r4\n", "r5\n"]), g = gateway(), s = hfStore(db, g);
  // a clock that moves a second each time it is read: rows start at +1 s, +2 s, then +3 s >= 2.5 s stops
  let now = Date.parse("2026-12-18T00:00:00Z");
  const tick = () => (now += 1000);
  const out = await s.blobBackfillStep({ budgetMs: 2500, concurrency: 1, now: tick });
  assert.deepEqual([out.attempted, out.moved, out.stopped, out.done], [2, 2, "budget", false]);
  assert.deepEqual(blobs(db).map((r) => r.store), ["hf", "hf", "d1", "d1", "d1"]);
  assert.equal(out.cursor, 2);
  assert.equal(out.remainingAtMost, 3);
  const st = await s.blobBackfillState(now + 60_000);
  assert.deepEqual([st.cursor, st.remainingAtMost, st.done], [2, 3, false]);
  const rest = await s.blobBackfillStep({ concurrency: 1 });
  assert.deepEqual([rest.moved, rest.done], [3, true]);
  assert.ok(blobs(db).every((r) => r.store === "hf"));
});

test("batch and bytes: a step takes at most the batch, and stops at the byte budget (the first row always)", { skip }, async () => {
  const db = await seeded(["a".repeat(3000), "b".repeat(3000), "c".repeat(3000), "d".repeat(3000)]), g = gateway(), s = hfStore(db, g);
  const one = await blobBackfillStep(s, { flag: "1", mode: "hf", batch: "1" });
  assert.deepEqual([one.picked, one.moved, one.stopped, one.cursor], [1, 1, "batch", 1]);
  const bytes = await s.blobBackfillStep({ maxBytes: 5000 });
  assert.deepEqual([bytes.picked, bytes.moved, bytes.stopped, bytes.cursor], [1, 1, "bytes", 2]);
  const rest = await s.blobBackfillStep({});
  assert.deepEqual([rest.moved, rest.done], [2, true]);
  assert.deepEqual([backfillBatch("250"), backfillBatch("0"), backfillBatch("5000"), backfillBatch("x"), backfillBatch(undefined)], [250, BACKFILL_BATCH, BACKFILL_BATCH, BACKFILL_BATCH, BACKFILL_BATCH]);
});

test("flag off: nothing (no bucket call, no table, no row changed)", { skip }, async () => {
  const db = await seeded(["off\n"]), g = gateway(), s = hfStore(db, g);
  for (const flag of ["0", "", undefined, "true", "yes"]) {
    assert.deepEqual(await blobBackfillStep(s, { flag, mode: "hf" }), { ran: false, reason: "off" });
  }
  assert.equal(g.calls.length, 0);
  assert.deepEqual(blobs(db).map((r) => [r.content, r.store]), [["off\n", "d1"]]);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sqlite_master WHERE name = 'sub_blob_backfill'").get().n, 0);
});

test("mode not hf: nothing (D1 still receives bodies in d1 and shadow)", { skip }, async () => {
  const db = await seeded(["mode\n"]), g = gateway(), s = hfStore(db, g);
  for (const mode of ["d1", "shadow"]) assert.deepEqual(await blobBackfillStep(s, { flag: "1", mode }), { ran: false, reason: "mode" });
  assert.equal(g.calls.length, 0);
  assert.deepEqual(blobs(db).map((r) => [r.content, r.store]), [["mode\n", "d1"]]);
  // and no bucket (keys not set): nothing either
  assert.deepEqual(await blobBackfillStep(hfStore(db, null), { flag: "1", mode: "hf" }), { ran: false, reason: "no_bucket" });
});

test("one step at a time (lease); rows of empty files and rows already in the bucket are left as they are", { skip }, async () => {
  const db = await seeded(["lease\n"]), g = gateway(), s = hfStore(db, g);
  // an empty file and a row stored in 'hf' mode, after it
  const sh = hfStore(db, g);
  assert.equal((await acceptSubmission(sh, lookup, await body("alice", { "proofs/e.lean": "" }), new Date(), { live: true })).ok, true);
  assert.equal((await acceptSubmission(sh, lookup, await body("alice", { "proofs/h.lean": "already hf\n" }), new Date(), { live: true })).ok, true);
  const before = blobs(db);
  // a step in progress (lease held) elsewhere
  await s.blobBackfillStep({ batch: 1, maxBytes: 1, budgetMs: 0 });   // (creates the tables; tries nothing)
  db.prepare("UPDATE sub_blob_backfill SET lease_until = ? WHERE k = 1").run(new Date(Date.now() + 60_000).toISOString());
  assert.deepEqual(await s.blobBackfillStep({}), { ran: false, reason: "busy" });
  db.prepare("UPDATE sub_blob_backfill SET lease_until = ? WHERE k = 1").run(new Date(Date.now() - 1000).toISOString());   // (expired)
  const out = await s.blobBackfillStep({});
  assert.deepEqual([out.moved, out.done], [1, true]);
  const after = blobs(db);
  assert.deepEqual(after.find((r) => r.size === 0), before.find((r) => r.size === 0));
  assert.deepEqual(after.find((r) => r.rid === before.at(-1).rid), before.at(-1));
  assert.equal(db.prepare("SELECT lease_until FROM sub_blob_backfill").get().lease_until, null);
  // all three claimed with their contents: the moved one and the two stored in 'hf' mode from the bucket (the empty
  // file too: it was stored there), each GET once
  const s3gets = () => g.calls.filter((c) => c.method === "GET" && !c.url.startsWith("https://cdn.example/")).length;
  const gets = s3gets();
  const files = await s.claim(10, 8e6, "claimemptyy", 3600, new Date(), FAR);
  assert.deepEqual(files.map((f) => [f.path, f.content]).sort(), [["proofs/b0.lean", "lease\n"], ["proofs/e.lean", ""], ["proofs/h.lean", "already hf\n"]]);
  assert.equal(s3gets() - gets, 3);
  // a row of an empty file stored in D1 is never read from the bucket (its contents are rightly empty)
  const db2 = await seeded(["x\n"]);
  assert.equal((await acceptSubmission(new D1SubmitStore(d1(db2)), lookup, await body("alice", { "proofs/e2.lean": "" }), new Date(), { live: true })).ok, true);
  const g2 = gateway(), s2 = hfStore(db2, g2);
  const files2 = await s2.claim(10, 8e6, "claimempty2", 3600, new Date(), FAR);
  assert.deepEqual(files2.map((f) => [f.path, f.content]).sort(), [["proofs/b0.lean", "x\n"], ["proofs/e2.lean", ""]]);
  assert.equal(g2.calls.length, 0);
});

test("race: a claim that read a body just before the backfill cleared it hands out that body", { skip }, async () => {
  const db = await seeded(["race body\n"]), g = gateway();
  const bf = hfStore(db, g);
  // the claim's read of its rows; the backfill runs (and clears the row) right after it, before the claim serves them
  let ran = null;
  const s = hfStore(db, g, {
    all: async (sql, rows) => {
      if (!ran && /b\.content, b\.store AS blob_store/.test(sql) && rows.length) ran = await bf.blobBackfillStep({});
      return rows;
    },
  });
  const files = await s.claim(10, 8e6, "claimraceaa", 3600, new Date(), FAR);
  assert.equal(ran?.moved, 1, "the backfill did not run between the claim's read and its answer");
  assert.equal(blobs(db)[0].store, "hf");
  assert.deepEqual(files.map((f) => f.content), ["race body\n"]);
});

test("race: a row read with its contents cleared (any store) is read from the bucket, never handed out empty", { skip }, async () => {
  const db = await seeded(["torn body\n", "torn two\n"]), g = gateway();
  // a reader that sees the cleared contents with the store not yet marked (store 'd1', content '')
  const torn = { all: async (sql, rows) => rows.map((r) => ("blob_store" in r && "content" in r ? { ...r, content: "", blob_store: "d1" } : r)) };
  // the bucket holds the bodies (the backfill put them there): served from it
  await blobBackfillStep(hfStore(db, g), { flag: "1", mode: "hf" });
  const s = hfStore(db, g, torn);
  const files = await s.claim(10, 8e6, "claimtornaa", 3600, new Date(), FAR);
  assert.deepEqual(files.map((f) => f.content).sort(), ["torn body\n", "torn two\n"]);
  const db2 = await seeded(["never put\n"]), g2 = gateway();
  db2.prepare("UPDATE sub_blobs SET content = ''").run();   // (cleared, store still 'd1', not in the bucket)
  let unserved = 0;
  const s2 = hfStore(db2, g2);
  const none = await quiet(() => s2.claim(10, 8e6, "claimtornbb", 3600, new Date(), FAR, { onUnserved: (k) => { unserved += k; } }));
  assert.deepEqual([none.length, unserved], [0, 1]);
  assert.equal(db2.prepare("SELECT state FROM sub_queue").get().state, "queued");
  const rc = await quiet(() => s2.receiptForCredit(1));
  assert.equal(rc.bodyUnavailable, true);
});

test("race: claims and backfill steps running together never hand out an empty or wrong body", { skip }, async () => {
  const bodies = Array.from({ length: 12 }, (_, i) => `theorem t${i} : True := trivial -- ${i}\n`);
  const db = await seeded(bodies), g = gateway();
  const bf = hfStore(db, g), s = hfStore(db, g);
  const t0 = new Date();
  const [, a, , b] = await Promise.all([
    bf.blobBackfillStep({ batch: 4, concurrency: 2 }),
    s.claim(3, 8e6, "claimmixaaa", 3600, t0, FAR),
    bf.blobBackfillStep({ batch: 8 }).catch(() => null),
    s.claim(3, 8e6, "claimmixbbb", 3600, t0, FAR),
  ]);
  while (!(await bf.blobBackfillStep({})).done) { /* drain */ }
  const c = await s.claim(20, 8e6, "claimmixccc", 3600, t0, FAR);
  const served = [...a, ...b, ...c];
  assert.equal(served.length, bodies.length);
  for (const f of served) assert.equal(await sha256hex(f.content), f.sha256);
  assert.ok(blobs(db).every((r) => r.store === "hf" && r.content === ""));
});
