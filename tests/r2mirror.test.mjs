// The R2 mirror of the proof bodies (lib/hfbucket.ts R2Mirror; lib/submitstore.ts BlobStoreOpts.mirror; the Worker
// variable SUBMIT_BLOB_MIRROR off | r2 and the R2 binding BLOB_MIRROR): the client against a stub of the binding, and the
// D1 store (node:sqlite) with the Hugging Face bucket on a mock S3 gateway: the door in each mode, claims and credit
// falling back to R2, and the backfill's steps. An R2 failure is counted, never fatal.
// Run: node --experimental-strip-types --no-warnings --test tests/r2mirror.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, writeFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { CONSENT_V1, MANIFEST_HEADER, NAMESPACE, acceptSubmission, gitBlobId, parseKeys, sha256hex } from "../lib/submitcore.ts";
import { blobKey, blobMirrorMode, HfBucket, MirrorError, R2Mirror, R2_MIRROR_BUCKET } from "../lib/hfbucket.ts";
import { BACKFILL_RETRY_MINUTES, BLOB_RETRY_MINUTES, blobBackfillStep, D1SubmitStore } from "../lib/submitstore.ts";

const dir = mkdtempSync(join(tmpdir(), "oma-r2mirror-"));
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
      const bytes = new Uint8Array(init.body);
      if (g.objects.has(key)) return new Response("", { status: 412 });
      g.objects.set(key, bytes);
      return new Response("", { status: 200 });
    }
    if (!g.objects.has(key)) return new Response("", { status: 404 });
    return new Response(null, { status: 302, headers: { location: `https://cas-bridge.xethub.hf.co/o?k=${encodeURIComponent(key)}&sig=x` } });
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

// --- a stub of the R2 binding (head, put with its sha256 check, get) ----------------------------------------------------
function r2stub() {
  // sums: the SHA-256 R2 keeps for an object put with one (its checksums.sha256), as hex; none for objects set directly
  const r = { objects: new Map(), sums: new Map(), calls: [], fail: false, hang: false };
  const gate = (op, k) => {
    r.calls.push({ op, k });
    if (r.hang) return new Promise(() => {});
    if (r.fail) return Promise.reject(new Error(`r2 down ${k}`));
    return Promise.resolve();
  };
  r.binding = {
    head: async (k) => {
      await gate("head", k);
      if (!r.objects.has(k)) return null;
      const h = r.sums.get(k);
      return { size: r.objects.get(k).length, checksums: h ? { sha256: Uint8Array.from(h.match(/../g), (x) => parseInt(x, 16)).buffer } : {} };
    },
    put: async (k, v, o = {}) => {
      await gate("put", k);
      const b = new Uint8Array(v);
      if (o.sha256 && o.sha256 !== await sha256hex(b)) throw new Error("digest mismatch");
      r.objects.set(k, b);
      if (o.sha256) r.sums.set(k, o.sha256); else r.sums.delete(k);
      return { key: k, size: b.length };
    },
    get: async (k) => { await gate("get", k); const b = r.objects.get(k); return b ? { arrayBuffer: async () => b.slice().buffer } : null; },
  };
  r.mirror = (ms) => new R2Mirror(r.binding, ms);
  r.text = async (s) => { const b = r.objects.get(blobKey(await sha256hex(s))); return b ? new TextDecoder().decode(b) : undefined; };
  r.ops = (op) => r.calls.filter((c) => c.op === op).length;
  return r;
}
const store = (db, mode, g, r, write = true) =>
  new D1SubmitStore(d1(db), { blobStore: { mode, bucket: g ? g.bucket() : null, mirror: { write, bucket: r ? r.mirror() : null } } });

test("the R2 client: same keys, same size and SHA-256 skipped, other size or SHA-256 rewritten, hashes checked both ways, bounded, no key in errors", async () => {
  assert.deepEqual(["r2", "R2", " r2 ", "off", "", undefined, "hf", "s3"].map(blobMirrorMode), ["r2", "r2", "r2", "off", "off", "off", "off", "off"]);
  assert.equal(R2_MIRROR_BUCKET, "lts-proof-bodies");
  const r = r2stub(), m = r.mirror(), body = "theorem t : True := trivial\n", sha = await sha256hex(body);
  assert.equal(await m.put(sha, body), "created");
  assert.deepEqual([...r.objects.keys()], [blobKey(sha)]);
  assert.equal(await m.put(sha, body), "exists");
  assert.equal(r.ops("put"), 1, "an object of the same size was written again");
  r.objects.set(blobKey(sha), enc.encode("short"));   // another size: rewritten
  assert.equal(await m.put(sha, body), "created");
  // the same size but other bytes: with no stored SHA-256, or another one, written over (with sha256: R2 checks it)
  const same = "x".repeat(enc.encode(body).length);
  for (const sum of [null, await sha256hex(same), "ab"]) {
    r.objects.set(blobKey(sha), enc.encode(same));
    if (sum) r.sums.set(blobKey(sha), sum); else r.sums.delete(blobKey(sha));
    const puts = r.ops("put");
    assert.equal(await m.put(sha, body), "created", `stored sum ${sum}`);
    assert.equal(r.ops("put"), puts + 1);
    assert.equal(await r.text(body), body);
    assert.equal(r.sums.get(blobKey(sha)), sha);
  }
  assert.equal(await m.put(sha, body), "exists");   // same size, same stored SHA-256: left as it is
  assert.equal(await m.get(sha), body);
  assert.equal(await m.get("0".repeat(64)), null);
  const calls = r.calls.length;
  await assert.rejects(m.put("1".repeat(64), body), /does not match/);
  assert.equal(r.calls.length, calls, "a body that is not its hash reached R2");
  r.objects.set(blobKey(sha), enc.encode("x".repeat(enc.encode(body).length)));
  await assert.rejects(m.get(sha), (e) => e instanceof MirrorError && /sha256 mismatch/.test(e.message));
  r.fail = true;
  await assert.rejects(m.put(await sha256hex("y"), "y"), (e) => e instanceof MirrorError && !e.message.includes("blobs/"));
  await assert.rejects(m.get(sha), (e) => e instanceof MirrorError && !e.message.includes(sha));
  r.fail = false; r.hang = true;
  const t0 = Date.now();
  await assert.rejects(r.mirror(30).put(await sha256hex("z"), "z"), /timeout/);
  await assert.rejects(r.mirror(30).get(sha), /timeout/);
  assert.ok(Date.now() - t0 < 2000);
});

test("shadow + r2: every body in D1, the bucket and R2; R2 down or unbound: the submission stands, counted", { skip }, async () => {
  const db = new sqlite.DatabaseSync(":memory:"), g = gateway(), r = r2stub();
  const s = store(db, "shadow", g, r);
  const a = await acceptSubmission(s, lookup, await body("alice", { "proofs/a.lean": "pa", "statements/a.lean": "sa" }), new Date(), { live: true });
  assert.equal(a.ok, true, JSON.stringify(a));
  assert.deepEqual([await r.text("pa"), await r.text("sa")], ["pa", "sa"]);
  assert.deepEqual([s.blobStats.put, s.mirrorStats.put, s.mirrorStats.failed], [2, 2, 0]);
  // the same body again (another path): already there, same size: not written again
  assert.equal((await acceptSubmission(s, lookup, await body("alice", { "proofs/a2.lean": "pa" }))).ok, true);
  assert.deepEqual([s.mirrorStats.exists, r.ops("put")], [1, 2]);
  // R2 down: the submission stands, in D1 and the bucket
  r.fail = true;
  const b = await quiet(async () => acceptSubmission(s, lookup, await body("alice", { "proofs/b.lean": "pb" }), new Date(), { live: true }));
  assert.equal(b.ok, true, JSON.stringify(b));
  assert.equal(s.mirrorStats.failed, 1);
  assert.ok(g.objects.has(blobKey(await sha256hex("pb"))));
  // R2 hanging: bounded (the door answers)
  r.fail = false; r.hang = true;
  const sh = new D1SubmitStore(d1(db), { blobStore: { mode: "shadow", bucket: g.bucket(), mirror: { write: true, bucket: r.mirror(30) } } });
  assert.equal((await quiet(async () => acceptSubmission(sh, lookup, await body("alice", { "proofs/h.lean": "ph" })))).ok, true);
  assert.equal(sh.mirrorStats.failed, 1);
  r.hang = false;
  // "r2" without the binding: counted as failed, nothing else
  const s2 = store(db, "shadow", g, null);
  assert.equal((await quiet(async () => acceptSubmission(s2, lookup, await body("alice", { "proofs/c.lean": "pc" })))).ok, true);
  assert.equal(s2.mirrorStats.failed, 1);
  // the bucket down in shadow: nothing was written to it, so nothing to R2 either (the body is in D1)
  g.fail = 10;
  const s3 = store(db, "shadow", g, r);
  assert.equal((await quiet(async () => acceptSubmission(s3, lookup, await body("alice", { "proofs/d.lean": "pd" })))).ok, true);
  assert.equal(await r.text("pd"), undefined);
  assert.equal(s3.mirrorStats.put + s3.mirrorStats.failed, 0);
});

test("hf + r2: R2 gets each body once the receipts stand; R2 down never refuses a submission; no bucket: 503, nothing in R2", { skip }, async () => {
  const db = new sqlite.DatabaseSync(":memory:"), g = gateway(), r = r2stub();
  const s = store(db, "hf", g, r);
  g.fail = 10;
  const b1 = await body("alice", { "proofs/h1.lean": "ph1" });
  const bad = await quiet(async () => acceptSubmission(s, lookup, b1, new Date(), { live: true }));
  assert.deepEqual([bad.ok, bad.status], [false, 503]);
  assert.equal(r.objects.size, 0, "R2 got a body with no receipt");
  g.fail = 0;
  assert.equal((await acceptSubmission(s, lookup, b1, new Date(), { live: true })).ok, true);
  assert.equal(await r.text("ph1"), "ph1");
  assert.deepEqual(blobs(db).map((x) => [x.content, x.store]), [["", "hf"]]);
  r.fail = true;
  const b2 = await quiet(async () => acceptSubmission(s, lookup, await body("alice", { "proofs/h2.lean": "ph2" }), new Date(), { live: true }));
  assert.equal(b2.ok, true, JSON.stringify(b2));
  assert.equal(s.mirrorStats.failed, 1);
});

test("off, or d1 mode: nothing written to R2", { skip }, async () => {
  const db = new sqlite.DatabaseSync(":memory:"), g = gateway(), r = r2stub();
  const off = store(db, "hf", g, r, false);
  assert.equal((await acceptSubmission(off, lookup, await body("alice", { "proofs/o.lean": "po" }))).ok, true);
  const d = store(db, "d1", g, r, true);
  assert.equal((await acceptSubmission(d, lookup, await body("alice", { "proofs/q.lean": "pq" }))).ok, true);
  assert.equal(r.calls.length, 0);
  assert.deepEqual([off.mirrorStats, d.mirrorStats].map((x) => x.put + x.exists + x.failed), [0, 0]);
});

test("claims and credit: a body the bucket cannot serve is read from R2 (hash checked); neither: back to the queue", { skip }, async () => {
  const db = new sqlite.DatabaseSync(":memory:"), g = gateway(), r = r2stub();
  const s = store(db, "hf", g, r);
  const t0 = new Date();
  const a = await acceptSubmission(s, lookup, await body("alice", { "statements/m.lean": "sm", "proofs/m.lean": "pm" }), t0, { live: true });
  const b = await acceptSubmission(s, lookup, await body("alice", { "proofs/n.lean": "pn" }), t0, { live: true });
  assert.ok(a.ok && b.ok);
  // the bucket holds other bytes for one body, and lost another: both served from R2, whole
  g.objects.set(blobKey(await sha256hex("pm")), enc.encode("tampered"));
  g.objects.delete(blobKey(await sha256hex("pn")));
  const got = await quiet(() => s.claim(10, 8e6, "claimr2aaaa", 3600, t0, FAR));
  assert.deepEqual(got.map((f) => [f.path, f.content]).sort(), [["proofs/m.lean", "pm"], ["proofs/n.lean", "pn"], ["statements/m.lean", "sm"]]);
  assert.deepEqual([s.mirrorStats.got, s.mirrorStats.getFailed, s.blobStats.getFailed], [2, 0, 2]);
  // the bucket down: credit reads R2
  g.failGet = true;
  const rc = await quiet(() => s.receiptForCredit(got.find((f) => f.path === "proofs/m.lean").seq));
  assert.equal(rc.content, "pm");
  assert.equal(rc.bodyUnavailable, undefined);
  // R2 with other bytes too (and the bucket down): never handed out; its submission goes back to the queue
  r.objects.set(blobKey(await sha256hex("pm")), enc.encode("tamper"));
  const rc2 = await quiet(() => s.receiptForCredit(got.find((f) => f.path === "proofs/m.lean").seq));
  assert.equal(rc2.bodyUnavailable, true);
  const db2 = new sqlite.DatabaseSync(":memory:"), g2 = gateway(), r2 = r2stub();
  const s2 = store(db2, "hf", g2, r2);
  const c = await acceptSubmission(s2, lookup, await body("alice", { "proofs/x.lean": "px" }), t0, { live: true });
  assert.ok(c.ok);
  g2.failGet = true; r2.fail = true;
  let unserved = 0;
  assert.deepEqual(await quiet(() => s2.claim(10, 8e6, "claimnoneaa", 3600, t0, FAR, { onUnserved: (k) => { unserved += k; } })), []);
  assert.equal(unserved, 1);
  assert.equal(s2.mirrorStats.getFailed, 1);
  const q = db2.prepare("SELECT state, retry_at FROM sub_queue").get();
  assert.deepEqual([q.state, q.retry_at], ["queued", new Date(t0.getTime() + BLOB_RETRY_MINUTES * 60_000).toISOString()]);
  // no Hugging Face keys at all (bucket null) but the R2 binding: served from R2 (writes off: reads only)
  r2.fail = false;
  const s3 = new D1SubmitStore(d1(db2), { blobStore: { mode: "d1", bucket: null, mirror: { write: false, bucket: r2.mirror() } } });
  const later = new Date(t0.getTime() + (BLOB_RETRY_MINUTES + 1) * 60_000);
  assert.deepEqual((await quiet(() => s3.claim(10, 8e6, "claimr2only", 3600, later, FAR))).map((f) => f.content), ["px"]);
});

/** A database whose bodies are all in D1 (as before SUBMIT_BLOB_STORE=hf). */
async function seeded(contents) {
  const db = new sqlite.DatabaseSync(":memory:"), sd = new D1SubmitStore(d1(db));
  for (const [i, c] of contents.entries()) {
    const r = await acceptSubmission(sd, lookup, await body("alice", { [`proofs/b${i}.lean`]: c }), new Date(), { live: true });
    assert.equal(r.ok, true, JSON.stringify(r));
  }
  return db;
}

test("backfill + r2: each row read back from the bucket is put to R2 (no head first: R2 checks the bytes); R2 down: kept in D1, retried, counted", { skip }, async () => {
  const bodies = ["theorem a : True := trivial\n", "theorem b : 1 = 1 := rfl\n", "-- c\n".repeat(300)];
  const db = await seeded(bodies), g = gateway(), r = r2stub();
  r.objects.set(blobKey(await sha256hex(bodies[1])), enc.encode(bodies[1]));   // already in R2
  const s = store(db, "hf", g, r);
  const out = await blobBackfillStep(s, { flag: "1", mode: "hf", batch: "100" });
  assert.equal(out.ran, true, JSON.stringify(out));
  assert.deepEqual([out.moved, out.failed, out.done], [3, 0, true]);
  // (the backfill puts without a head: the object already there is written again with the same bytes)
  assert.deepEqual(out.mirror, { created: 3, existed: 0, failed: 0 });
  assert.deepEqual([r.ops("head"), r.ops("put")], [0, 3]);
  for (const b of bodies) assert.equal(await r.text(b), b);
  assert.deepEqual([s.mirrorStats.put, s.mirrorStats.exists], [3, 0]);
  const st = await s.blobBackfillState();
  assert.deepEqual(st.last.mirror, { created: 3, existed: 0, failed: 0 });
  // R2 down: the bucket took the rows, but they are not cleared (a cleared row has its two copies): kept in D1, in the
  // retry table ("mirror_failed", the usual backoff), counted; moved by a later step once R2 is back
  const more = ["theorem d : 2 = 2 := rfl\n", "theorem e : 3 = 3 := rfl\n"];
  const db2 = await seeded(more), g2 = gateway(), r2 = r2stub();
  r2.fail = true;
  const s2 = store(db2, "hf", g2, r2);
  const t0 = Date.parse("2026-12-18T12:00:00Z");
  const o2 = await quiet(() => blobBackfillStep(s2, { flag: "1", mode: "hf", now: () => t0 }));
  assert.deepEqual([o2.moved, o2.failed, o2.done], [0, 2, false]);
  assert.deepEqual(o2.mirror, { created: 0, existed: 0, failed: 2 });
  assert.deepEqual(blobs(db2).map((x) => [x.content, x.store]), more.map((c) => [c, "d1"]));
  const retry = db2.prepare("SELECT tries, next_at, reason FROM sub_blob_backfill_retry ORDER BY sha256").all().map((x) => ({ ...x }));
  const due = new Date(t0 + BACKFILL_RETRY_MINUTES * 60_000).toISOString();
  assert.deepEqual(retry, [{ tries: 1, next_at: due, reason: "mirror_failed" }, { tries: 1, next_at: due, reason: "mirror_failed" }]);
  // not due yet: nothing tried; once due and R2 back: both moved, both in R2, the retry table empty
  const o2b = await quiet(() => blobBackfillStep(s2, { flag: "1", mode: "hf", now: () => t0 + 60_000 }));
  assert.equal(o2b.moved, 0);
  r2.fail = false;
  const o2c = await blobBackfillStep(s2, { flag: "1", mode: "hf", now: () => t0 + BACKFILL_RETRY_MINUTES * 60_000 + 1 });
  assert.deepEqual([o2c.moved, o2c.failed, o2c.done], [2, 0, true]);
  assert.deepEqual(o2c.mirror, { created: 2, existed: 0, failed: 0 });
  assert.ok(blobs(db2).every((x) => x.content === "" && x.store === "hf"));
  for (const b of more) assert.equal(await r2.text(b), b);
  assert.equal(db2.prepare("SELECT COUNT(*) AS n FROM sub_blob_backfill_retry").get().n, 0);
  // mirror writes on but the binding missing: cleared on the bucket's read-back, as before (counted)
  const db4 = await seeded(["theorem g : 5 = 5 := rfl\n"]);
  const s4 = new D1SubmitStore(d1(db4), { blobStore: { mode: "hf", bucket: gateway().bucket(), mirror: { write: true, bucket: null } } });
  const o4 = await quiet(() => blobBackfillStep(s4, { flag: "1", mode: "hf" }));
  assert.deepEqual([o4.moved, o4.failed, o4.done], [1, 0, true]);
  assert.deepEqual(o4.mirror, { created: 0, existed: 0, failed: 1 });
  // mirror writes off: no mirror field, no R2 call
  const db3 = await seeded(["theorem f : 4 = 4 := rfl\n"]), r3 = r2stub();
  const o3 = await blobBackfillStep(store(db3, "hf", gateway(), r3, false), { flag: "1", mode: "hf" });
  assert.deepEqual([o3.moved, "mirror" in o3, r3.calls.length], [1, false, 0]);
});
