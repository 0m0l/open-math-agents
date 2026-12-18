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
import { blobKey, HfBucket, R2Mirror } from "../lib/hfbucket.ts";
import { BACKFILL_RETRY_AFTER_MAX_MS, backfillPauseMs, BACKFILL_RUN_MS, BACKFILL_THROTTLE_PAUSES, BACKFILL_THROTTLE_PAUSE_MS, BACKFILL_SAMPLE_PREFIX, BACKFILL_BATCH, BACKFILL_BUDGET_MS, BACKFILL_RETRY_MINUTES, BACKFILL_RUN_SUBREQUESTS, BACKFILL_STEPS, BACKFILL_SUBREQUESTS_PER_ROW, backfillBatch, backfillSteps,
  blobBackfillRun, blobBackfillStep, D1SubmitStore } from "../lib/submitstore.ts";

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
  // checksum: what the gateway does with x-amz-checksum-sha256 on a PUT: "ignore" (as before: no echo), "verify" (S3:
  // checked against the bytes, 400 BadDigest otherwise, echoed), "reject" (400 for any PUT that carries it), "lie" (echoed,
  // other bytes stored). throttleAfter: PUTs taken before every later one is answered 503 SlowDown (Retry-After: 7).
  const g = { objects: new Map(), calls: [], fail: 0, failGet: false, failPutFor: new Set(), checksum: "ignore", throttleAfter: Infinity, putsOk: 0 };
  g.fetch = async (url, init = {}) => {
    const u = new URL(url), method = init.method ?? "GET", headers = Object.fromEntries(Object.entries(init.headers ?? {}).map(([k, v]) => [k.toLowerCase(), v]));
    g.calls.push({ url, method, headers });
    if (u.host === "cas-bridge.xethub.hf.co") {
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
      const bytes = new Uint8Array(init.body), sum = headers["x-amz-checksum-sha256"];
      if (sum !== undefined) assert.match(headers.authorization, /SignedHeaders=[a-z0-9;-]*x-amz-checksum-sha256/, "the checksum header is signed");
      if (g.putsOk >= g.throttleAfter) {
        return new Response("<?xml version=\"1.0\"?><Error><Code>SlowDown</Code><Message>Please reduce your request rate.</Message></Error>",
          { status: 503, headers: { "retry-after": "7", ratelimit: '"api";r=0;t=7' } });
      }
      if (sum !== undefined && g.checksum === "reject") return new Response("<Error><Code>InvalidArgument</Code></Error>", { status: 400 });
      const real = Buffer.from(await sha256hex(bytes), "hex").toString("base64");
      if (sum !== undefined && g.checksum === "verify" && sum !== real) return new Response("<Error><Code>BadDigest</Code></Error>", { status: 400 });
      if (g.objects.has(key)) return new Response("", { status: 412 });
      g.putsOk++;
      g.objects.set(key, g.checksum === "lie" ? enc.encode("something else\n") : bytes);
      const echo = sum !== undefined && (g.checksum === "verify" || g.checksum === "lie") ? { "x-amz-checksum-sha256": sum } : {};
      return new Response("", { status: 200, headers: echo });
    }
    if (!g.objects.has(key)) return new Response("", { status: 404 });
    return new Response(null, { status: 302, headers: { location: `https://cas-bridge.xethub.hf.co/o?k=${encodeURIComponent(key)}&sig=x` } });
  };
  g.bucket = () => new HfBucket({ endpoint: "https://left-to-solve.s3.hf.co", bucket: "proof-intake", region: "us-east-1", keyId: "KEYID", secret: SECRET, fetch: g.fetch });
  g.puts = () => g.calls.filter((c) => c.method === "PUT").length;
  g.gets = () => g.calls.filter((c) => c.method === "GET" && new URL(c.url).host !== "cas-bridge.xethub.hf.co").length;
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
  const s3gets = () => g.calls.filter((c) => c.method === "GET" && !c.url.startsWith("https://cas-bridge.xethub.hf.co/")).length;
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

// --- several steps per cron run (SUBMIT_BLOB_BACKFILL_STEPS: blobBackfillRun) -------------------------------------
test("a run: SUBMIT_BLOB_BACKFILL_STEPS steps back to back, each one a whole step; 1 by default", { skip }, async () => {
  const bodies = Array.from({ length: 7 }, (_, i) => `theorem r${i} : True := trivial\n`);
  const db = await seeded(bodies), g = gateway(), s = hfStore(db, g);
  // default (no variable): one step, as before
  const one = await blobBackfillRun(s, { flag: "1", mode: "hf", batch: "2" });
  assert.deepEqual([one.ran, one.steps, one.moved, one.stopped], [true, 1, 2, "steps"]);
  const seen = [];
  const run = await blobBackfillRun(s, { flag: "1", mode: "hf", batch: "2", steps: "2", onStep: (x) => seen.push(x.moved) });
  assert.deepEqual([run.steps, run.moved, run.created, run.failed, run.stopped, run.done], [2, 4, 4, 0, "steps", false]);
  assert.deepEqual(seen, [2, 2]);
  assert.equal(blobs(db).filter((r) => r.store === "hf").length, 6);
  // the last row: the run stops at the end, done
  const end = await blobBackfillRun(s, { flag: "1", mode: "hf", batch: "2", steps: "6" });
  assert.deepEqual([end.steps, end.moved, end.stopped, end.done, end.remainingAtMost], [1, 1, "end", true, 0]);
  // every row read back and checked before it was cleared (one PUT each), steps counted one by one in D1
  assert.ok(blobs(db).every((r) => r.content === "" && r.store === "hf"));
  for (const b of bodies) assert.equal(new TextDecoder().decode(g.objects.get(blobKey(await sha256hex(b)))), b);
  assert.equal(g.puts(), 7);
  assert.equal(db.prepare("SELECT steps FROM sub_blob_backfill").get().steps, 4);
  assert.equal(db.prepare("SELECT lease_until FROM sub_blob_backfill").get().lease_until, null);
  // off or another mode: nothing
  assert.deepEqual(await blobBackfillRun(s, { flag: "0", mode: "hf", steps: "6" }), { ran: false, reason: "off" });
  assert.deepEqual(await blobBackfillRun(s, { flag: "1", mode: "shadow", steps: "6" }), { ran: false, reason: "mode" });
  assert.deepEqual([backfillSteps("6"), backfillSteps("20"), backfillSteps("0"), backfillSteps("21"), backfillSteps("x"), backfillSteps(undefined), backfillSteps(" 3 ")],
    [6, 20, BACKFILL_STEPS, BACKFILL_STEPS, BACKFILL_STEPS, BACKFILL_STEPS, 3]);
});

test("a run stops at the first failure (counted, the row kept in D1 and retried later), and when another run holds the lease", { skip }, async () => {
  const bodies = Array.from({ length: 6 }, (_, i) => `theorem f${i} : True := trivial\n`);
  const db = await seeded(bodies), g = gateway(), s = hfStore(db, g);
  const badKey = blobKey(await sha256hex(bodies[1]));
  g.failPutFor.add(badKey);
  const run = await quiet(() => blobBackfillRun(s, { flag: "1", mode: "hf", batch: "2", steps: "5", throttlePauses: 0 }));
  // (a 503: the gateway's "slow down", so "throttled" (with no pause left); any other failure stops it as "failed")
  assert.deepEqual([run.steps, run.moved, run.failed, run.stopped], [1, 1, 1, "throttled"]);
  const bad = blobs(db).find((r) => r.content === bodies[1]);
  assert.equal(bad.store, "d1", "a row whose PUT failed keeps its body in D1");
  assert.equal(db.prepare("SELECT reason FROM sub_blob_backfill_retry").get().reason, "put_503");
  assert.equal(db.prepare("SELECT failed FROM sub_blob_backfill").get().failed, 1);
  assert.equal(blobs(db).filter((r) => r.store === "hf").length, 1, "no step after the failing one");
  g.failPutFor.clear();
  // another run takes the lease between two steps: this one stops, nothing done twice
  const busy = await blobBackfillRun(s, {
    flag: "1", mode: "hf", batch: "1", steps: "5",
    onStep: () => db.prepare("UPDATE sub_blob_backfill SET lease_until = ? WHERE k = 1").run(FAR),
  });
  assert.deepEqual([busy.steps, busy.moved, busy.stopped], [1, 1, "busy"]);
  assert.deepEqual(await blobBackfillRun(s, { flag: "1", mode: "hf", steps: "5" }), { ran: false, reason: "busy" });
  db.prepare("UPDATE sub_blob_backfill SET lease_until = NULL WHERE k = 1").run();
  // the restore guard closing mid-run stops it before the next step
  let open = true;
  const closed = await blobBackfillRun(s, { flag: "1", mode: "hf", batch: "1", steps: "5", onStep: () => { open = false; }, stillOpen: async () => open });
  assert.deepEqual([closed.steps, closed.moved, closed.stopped], [1, 1, "closed"]);
});

test("a run keeps to its time and subrequest budgets: no step starts late, each step's budget cut to what is left", { skip }, async () => {
  // a fake step: records what it was given, moves the whole batch, takes 30 s
  const t = clockAt(Date.parse("2026-12-18T00:00:00Z"));
  const given = [];
  const fake = (mins = 30_000) => ({
    blobBackfillStep: async (opts) => {
      given.push({ batch: opts.batch, budgetMs: opts.budgetMs });
      t.t += mins;
      return { ran: true, picked: opts.batch, attempted: opts.batch, moved: opts.batch, bytes: opts.batch, created: opts.batch, existed: 0, failed: 0, mismatch: 0,
        retried: 0, stopped: "batch", ms: mins, cursor: 0, end: 1e9, remainingAtMost: 1e9, done: false };
    },
  });
  const run = await blobBackfillRun(fake(), { flag: "1", mode: "hf", batch: "300", steps: "6", now: t });
  // (BACKFILL_RUN_MS, 110 s: steps start at 0, 30, 60 and 90 s; the last one's budget cut to the 20 s left)
  assert.equal(BACKFILL_RUN_MS, 110_000);
  assert.deepEqual([run.steps, run.stopped, run.ms], [4, "time", 120_000]);
  assert.deepEqual(given, [{ batch: 300, budgetMs: BACKFILL_BUDGET_MS }, { batch: 300, budgetMs: BACKFILL_BUDGET_MS }, { batch: 300, budgetMs: BACKFILL_BUDGET_MS }, { batch: 300, budgetMs: 20_000 }]);
  // with steps = 1, the step gets exactly what it got before the runs (the batch, BACKFILL_BUDGET_MS)
  given.length = 0;
  await blobBackfillRun(fake(), { flag: "1", mode: "hf", batch: "300", now: t });
  assert.deepEqual(given, [{ batch: 300, budgetMs: BACKFILL_BUDGET_MS }]);
  // fast steps: the rows tried stay under the subrequest budget (the last batch cut to fit)
  given.length = 0;
  const big = await blobBackfillRun(fake(1), { flag: "1", mode: "hf", batch: "1000", steps: "20", now: t });
  const rowsMax = Math.floor(BACKFILL_RUN_SUBREQUESTS / BACKFILL_SUBREQUESTS_PER_ROW);
  assert.equal(big.stopped, "subrequests");
  assert.equal(big.attempted, rowsMax);
  assert.ok(big.attempted * BACKFILL_SUBREQUESTS_PER_ROW <= 10_000 - 100);
  assert.deepEqual(given.map((x) => x.batch), [1000, rowsMax - 1000]);
});

// --- throughput: a throttled gateway stops the step; rows cleared on the bucket's attestation and their R2 copy -----
/** A stub of the R2 binding (as tests/r2mirror.test.mjs): head, put with its sha256 check, get. */
function r2stub() {
  const r = { objects: new Map(), calls: [], fail: false };
  r.binding = {
    head: async (k) => { r.calls.push({ op: "head", k }); return r.objects.has(k) ? { size: r.objects.get(k).length } : null; },
    put: async (k, v, o = {}) => {
      r.calls.push({ op: "put", k });
      if (r.fail) throw new Error("r2 down");
      const b = new Uint8Array(v);
      if (o.sha256 && o.sha256 !== await sha256hex(b)) throw new Error("digest mismatch");
      r.objects.set(k, b);
      return { key: k, size: b.length };
    },
    get: async (k) => { r.calls.push({ op: "get", k }); const b = r.objects.get(k); return b ? { arrayBuffer: async () => b.slice().buffer } : null; },
  };
  r.ops = (op) => r.calls.filter((c) => c.op === op).length;
  return r;
}
const mirrored = (db, g, r, write = true) =>
  new D1SubmitStore(d1(db), { blobStore: { mode: "hf", bucket: g.bucket(), mirror: { write, bucket: r ? new R2Mirror(r.binding) : null } } });
/** n bodies whose hashes do not start with BACKFILL_SAMPLE_PREFIX, and k that do (the ones always read back). */
async function bodiesSampled(n, k) {
  const out = [], sampled = [];
  for (let i = 0; out.length < n || sampled.length < k; i++) {
    const b = `theorem t${i} : ${i} = ${i} := rfl\n`;
    const s = (await sha256hex(b)).startsWith(BACKFILL_SAMPLE_PREFIX);
    if (s && sampled.length < k) sampled.push(b); else if (!s && out.length < n) out.push(b);
  }
  return { plain: out, sampled };
}

test("throttled (503 SlowDown): the step starts no more rows; those left are tried next, never counted failed; what the gateway said is kept", { skip }, async () => {
  const bodies = Array.from({ length: 10 }, (_, i) => `theorem s${i} : True := trivial\n`);
  const db = await seeded(bodies), g = gateway(), s = hfStore(db, g);
  g.throttleAfter = 3;
  const out = await quiet(() => s.blobBackfillStep({ concurrency: 2 }));
  // the first rows taken; then 503 for the one or two in flight (two workers); no row started after the first 503
  assert.deepEqual([out.stopped, out.mismatch, out.moved + out.failed], ["throttled", 0, out.attempted]);
  assert.ok(out.moved >= 3 && out.failed >= 1 && out.failed <= 2 && out.attempted <= out.moved + 2, JSON.stringify(out));
  const tried = out.attempted, failed = out.failed;
  assert.deepEqual(out.throttle, { op: "put", status: 503, code: "SlowDown", retryAfter: "7", rateLimit: '"api";r=0;t=7' });
  assert.equal(out.cursor, tried, "the cursor stops at the last row tried");
  assert.equal(g.puts(), tried);
  assert.deepEqual(db.prepare("SELECT reason, COUNT(*) AS n FROM sub_blob_backfill_retry GROUP BY reason").all().map((x) => ({ ...x })), [{ reason: "put_503", n: failed }]);
  // every row not moved keeps its body in D1
  assert.ok(blobs(db).every((r) => (r.store === "hf" && r.content === "") || (r.store === "d1" && bodies.includes(r.content))));
  const st = await s.blobBackfillState();
  assert.equal(st.last.throttle.code, "SlowDown");
  // a run stops there too (stopped "throttled"); once the gateway takes PUTs again the rest goes on from the cursor
  const run = await quiet(() => blobBackfillRun(s, { flag: "1", mode: "hf", steps: "5", throttlePauses: 0 }));
  assert.deepEqual([run.steps, run.moved, run.stopped], [1, 0, "throttled"]);
  assert.equal(blobs(db).filter((r) => r.store === "d1").length, 10 - out.moved, "nothing cleared while throttled");
  g.throttleAfter = Infinity;
  const later = Date.now() + 2 * BACKFILL_RETRY_MINUTES * 60_000;
  const rest = await blobBackfillRun(s, { flag: "1", mode: "hf", steps: "5", now: () => later });
  assert.equal(rest.moved, 10 - out.moved);
  assert.ok(blobs(db).every((r) => r.store === "hf" && r.content === ""));
  // with one row at a time, nothing after the first 503 starts
  const db2 = await seeded(bodies.slice(0, 4)), g2 = gateway();
  g2.throttleAfter = 1;
  const one = await quiet(() => hfStore(db2, g2).blobBackfillStep({ concurrency: 1 }));
  assert.deepEqual([one.moved, one.failed, one.attempted, one.stopped, g2.puts()], [1, 1, 2, "throttled", 2]);
});

test("a throttled step pauses the run (doubling), then the next step goes on; never past the pauses, the steps or the time; a mismatch still stops it", { skip }, async () => {
  const bodies = Array.from({ length: 12 }, (_, i) => `theorem p${i} : True := trivial\n`);
  const db = await seeded(bodies), g = gateway(), s = hfStore(db, g);
  g.throttleAfter = 2;
  const slept = [];
  // the gateway takes PUTs again after the first pause (as SlowDown does once the rate drops)
  const sleep = async (ms) => { slept.push(ms); g.throttleAfter = Infinity; };
  // (random 1: the pause without its jitter, backfillPauseMs; the jitter is tested below)
  const run = await quiet(() => blobBackfillRun(s, { flag: "1", mode: "hf", batch: "4", steps: "10", sleep, random: () => 1 }));
  assert.deepEqual(slept, [BACKFILL_THROTTLE_PAUSE_MS]);
  assert.equal(run.pauses, 1);
  assert.equal(run.mismatch, 0);
  // every row put after the pause is read back and cleared; the throttled ones wait for their retry (never cleared unproved)
  const left = blobs(db).filter((r) => r.store === "d1");
  assert.equal(left.length, run.failed);
  assert.ok(blobs(db).every((r) => (r.store === "hf" && r.content === "") || (r.store === "d1" && bodies.includes(r.content))));
  assert.ok(run.moved >= 12 - run.failed && run.steps >= 2, JSON.stringify({ ...run, last: undefined }));
  // a gateway that keeps throttling: BACKFILL_THROTTLE_PAUSES pauses (8 s, 16 s, 32 s), then the run stops "throttled"
  const many = Array.from({ length: 40 }, (_, i) => `theorem q${i} : True := trivial\n`);
  const db2 = await seeded(many), g2 = gateway(), s2 = hfStore(db2, g2);
  g2.throttleAfter = 0;
  const slept2 = [];
  const t = clockAt(Date.now());
  const run2 = await quiet(() => blobBackfillRun(s2, { flag: "1", mode: "hf", batch: "4", steps: "20", now: t, random: () => 1, sleep: async (ms) => { slept2.push(ms); t.t += ms; } }));
  assert.equal(BACKFILL_THROTTLE_PAUSES, 3);
  assert.deepEqual(slept2, [8_000, 16_000, 32_000]);
  assert.deepEqual([run2.pauses, run2.moved, run2.stopped], [3, 0, "throttled"]);
  assert.ok(blobs(db2).every((r) => r.store === "d1"), "nothing cleared while throttled");
  // no pause that would end past the run's time
  const db3 = await seeded(bodies), g3 = gateway(), s3 = hfStore(db3, g3);
  g3.throttleAfter = 0;
  const slept3 = [];
  const run3 = await quiet(() => blobBackfillRun(s3, { flag: "1", mode: "hf", batch: "4", steps: "20", runMs: 9_000, random: () => 1, sleep: async (ms) => { slept3.push(ms); } }));
  assert.deepEqual([slept3, run3.stopped], [[], "throttled"]);
});

test("a throttled run's pauses: jittered (half to all of the doubled pause), never shorter than Retry-After; a Retry-After too long ends the run", { skip }, async () => {
  // equal jitter over pauseMs * 2^n
  assert.equal(backfillPauseMs(0, 8_000, null, () => 0), 4_000);
  assert.equal(backfillPauseMs(0, 8_000, null, () => 1), 8_000);
  assert.equal(backfillPauseMs(2, 8_000, null, () => 0.5), 24_000);
  for (let i = 0; i < 500; i++) {
    const w = backfillPauseMs(1, 8_000, null);
    assert.ok(w >= 8_000 && w <= 16_000, String(w));
  }
  // Retry-After (whole seconds) as a floor; past BACKFILL_RETRY_AFTER_MAX_MS: null (no pause: the run stops)
  assert.equal(backfillPauseMs(0, 8_000, "20", () => 0), 20_000);
  assert.equal(backfillPauseMs(0, 8_000, "3", () => 0), 4_000);
  assert.equal(backfillPauseMs(0, 8_000, "junk", () => 0), 4_000);
  assert.equal(BACKFILL_RETRY_AFTER_MAX_MS, 60_000);
  assert.equal(backfillPauseMs(0, 8_000, "61", () => 1), null);
  // in a run: a fake step throttled with Retry-After 20, then one that moves rows
  const t = clockAt(Date.parse("2026-12-18T00:00:00Z"));
  const step = (throttle) => ({ ran: true, picked: 4, attempted: 4, moved: throttle ? 0 : 4, bytes: 4, created: 4, existed: 0, failed: 0, mismatch: 0, retried: 0,
    stopped: throttle ? "throttled" : "batch", ms: 1, cursor: 0, end: 1e9, remainingAtMost: 1e9, done: false, ...(throttle ? { throttle } : {}) });
  const fake = (retryAfter) => { let n = 0; return { blobBackfillStep: async () => step(n++ === 0 ? { op: "put", status: 503, code: "SlowDown", retryAfter, rateLimit: null } : null) }; };
  const slept = [];
  const run = await blobBackfillRun(fake("20"), { flag: "1", mode: "hf", steps: "3", now: t, random: () => 0, sleep: async (ms) => { slept.push(ms); t.t += ms; } });
  assert.deepEqual([slept, run.pauses, run.steps], [[20_000], 1, 3]);
  // Retry-After 120 s: not waited for here (the run stops "throttled"; the next cron run carries on)
  const slept2 = [];
  const run2 = await blobBackfillRun(fake("120"), { flag: "1", mode: "hf", steps: "3", now: t, sleep: async (ms) => { slept2.push(ms); } });
  assert.deepEqual([slept2, run2.pauses, run2.steps, run2.stopped], [[], 0, 1, "throttled"]);
  // the real gateway's SlowDown (Retry-After: 7) with the jitter at its lowest: 7 s, not 4 s
  const bodies = Array.from({ length: 8 }, (_, i) => `theorem ra${i} : True := trivial\n`);
  const db = await seeded(bodies), g = gateway(), s = hfStore(db, g);
  g.throttleAfter = 2;
  const slept3 = [];
  await quiet(() => blobBackfillRun(s, { flag: "1", mode: "hf", batch: "4", steps: "3", random: () => 0, sleep: async (ms) => { slept3.push(ms); g.throttleAfter = Infinity; } }));
  assert.deepEqual(slept3, [7_000]);
});

test("attested: the gateway checks and echoes x-amz-checksum-sha256 and R2 holds a copy: cleared without a GET, but 1 in 16 still read back", { skip }, async () => {
  const { plain, sampled } = await bodiesSampled(6, 2);
  const db = await seeded([...plain, ...sampled]), g = gateway(), r = r2stub();
  g.checksum = "verify";
  const s = mirrored(db, g, r);
  const out = await blobBackfillStep(s, { flag: "1", mode: "hf" });
  assert.deepEqual([out.moved, out.failed, out.mismatch, out.attested, out.done], [8, 0, 0, 6, true]);
  assert.equal(g.gets(), 2, "only the sampled rows are read back");
  assert.deepEqual([r.ops("head"), r.ops("put")], [0, 8], "R2: one put a row, no head");
  for (const c of g.calls.filter((x) => x.method === "PUT")) assert.ok(c.headers["x-amz-checksum-sha256"]);
  assert.ok(blobs(db).every((x) => x.store === "hf" && x.content === ""));
  // every body is in both copies, byte for byte
  for (const b of [...plain, ...sampled]) {
    const k = blobKey(await sha256hex(b));
    assert.equal(new TextDecoder().decode(g.objects.get(k)), b);
    assert.equal(new TextDecoder().decode(r.objects.get(k)), b);
  }
  // claims read them back (bucket, then R2 if the bucket fails)
  assert.equal((await s.blobBackfillState()).last.attested, 6);
});

test("not attested: no echo, a 412, mirror writes off or unbound: every such row read back before it is cleared, as before; R2 down: none cleared", { skip }, async () => {
  const { plain } = await bodiesSampled(4, 0);
  // the gateway ignores the header (no echo)
  const db = await seeded(plain), g = gateway(), r = r2stub();
  const out = await blobBackfillStep(mirrored(db, g, r), { flag: "1", mode: "hf" });
  assert.deepEqual([out.moved, out.attested, g.gets()], [4, 0, 4]);
  // 412 (already there): never attested
  const db2 = await seeded(plain), g2 = gateway(), r2 = r2stub();
  g2.checksum = "verify";
  for (const b of plain) g2.objects.set(blobKey(await sha256hex(b)), enc.encode(b));
  const o2 = await blobBackfillStep(mirrored(db2, g2, r2), { flag: "1", mode: "hf" });
  assert.deepEqual([o2.moved, o2.existed, o2.attested, g2.gets()], [4, 4, 0, 4]);
  // echoed, but no second copy: mirror writes off, or on with the binding missing: read back, cleared, as before
  for (const [write, bound] of [[false, true], [true, false]]) {
    const db3 = await seeded(plain), g3 = gateway(), r3 = r2stub();
    g3.checksum = "verify";
    const o3 = await quiet(() => blobBackfillStep(mirrored(db3, g3, bound ? r3 : null, write), { flag: "1", mode: "hf" }));
    assert.deepEqual([o3.moved, o3.attested, g3.gets()], [4, 0, 4], `write ${write}, bound ${bound}`);
  }
  // echoed, R2 failing: the bucket holds them, but none is cleared with one copy only: kept in D1, in the retry table
  // ("mirror_failed"), not read back (nothing to clear)
  const db4 = await seeded(plain), g4 = gateway(), r4 = r2stub();
  g4.checksum = "verify"; r4.fail = true;
  const o4 = await quiet(() => blobBackfillStep(mirrored(db4, g4, r4), { flag: "1", mode: "hf" }));
  assert.deepEqual([o4.moved, o4.failed, o4.attested, g4.gets(), o4.done], [0, 4, 0, 0, false]);
  assert.deepEqual(o4.mirror, { created: 0, existed: 0, failed: 4 });
  assert.ok(blobs(db4).every((x) => x.store === "d1" && x.content !== ""));
  assert.deepEqual(db4.prepare("SELECT DISTINCT reason, tries FROM sub_blob_backfill_retry").all().map((x) => ({ ...x })), [{ reason: "mirror_failed", tries: 1 }]);
});

test("a gateway that refuses the checksum header (400): the PUT is sent again without it, and never with it again in this isolate", { skip }, async () => {
  const { plain } = await bodiesSampled(3, 0);
  const db = await seeded(plain), g = gateway(), r = r2stub();
  g.checksum = "reject";
  const out = await mirrored(db, g, r).blobBackfillStep({ concurrency: 1 });
  assert.deepEqual([out.moved, out.failed, out.attested, g.gets()], [3, 0, 0, 3]);
  const withSum = g.calls.filter((c) => c.method === "PUT" && c.headers["x-amz-checksum-sha256"]).length;
  assert.deepEqual([withSum, g.puts()], [1, 4], "one refused PUT, then three without the header");
});

test("a gateway that attests bytes it does not hold: the sampled read-back catches it (mismatch, never cleared, the run stopped)", { skip }, async () => {
  const { plain, sampled } = await bodiesSampled(2, 1);
  const db = await seeded([sampled[0], ...plain]), g = gateway(), r = r2stub();
  g.checksum = "lie";
  const run = await quiet(() => blobBackfillRun(mirrored(db, g, r), { flag: "1", mode: "hf", steps: "5" }));
  assert.equal(run.mismatch, 1);
  assert.equal(run.stopped, "failed");
  const row = blobs(db).find((x) => x.content === sampled[0]);
  assert.equal(row.store, "d1", "the mismatched row keeps its body in D1");
  // (the unsampled ones were cleared on the attestation: R2 holds their right bytes, which claims fall back to)
  for (const b of plain) assert.equal(new TextDecoder().decode(r.objects.get(blobKey(await sha256hex(b)))), b);
});
