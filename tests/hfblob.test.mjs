// Files' contents in the Hugging Face bucket (lib/hfbucket.ts; lib/submitstore.ts SUBMIT_BLOB_STORE d1 | shadow | hf):
// the SigV4 signer against AWS's documented S3 examples, the bucket client against a mock gateway (fetch stub), and the
// D1 store (node:sqlite) in each mode: the door, claims and credit reads.
// Run: node --experimental-strip-types --no-warnings --test tests/hfblob.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtempSync, readFileSync, writeFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { CONSENT_V1, MANIFEST_HEADER, NAMESPACE, acceptSubmission, gitBlobId, parseKeys, sha256hex } from "../lib/submitcore.ts";
import { BucketError, BUCKET_RETRY, backoffMs, blobKey, blobStoreMode, HfBucket, parseListPage, reconcileBlobs, redirectAllowed, retryableBucketError, shaOfBlobKey, signV4, withBucketRetry } from "../lib/hfbucket.ts";
import { BLOB_PUT_CONCURRENCY, BLOB_PUT_RETRY_WINDOW_MS, BLOB_PUT_TRY_TIMEOUT_MS, BLOB_RETRY_MINUTES, D1SubmitStore } from "../lib/submitstore.ts";
import { isShorter, normLen } from "../lib/mainindex.ts";

const dir = mkdtempSync(join(tmpdir(), "oma-hfblob-"));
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

// --- SigV4: AWS's documented examples (Amazon S3 Developer Guide, "Signature Calculations for the Authorization
// Header: Transferring Payload in a Single Chunk", Example: GET Object and Example: PUT Object) -------------------------
const AWS = { keyId: "AKIAIOSFODNN7EXAMPLE", secret: "wJalrXUtnFEMI/K7MDENG/bPxRfiCYEXAMPLEKEY", region: "us-east-1", service: "s3", amzDate: "20130524T000000Z" };
test("SigV4: AWS's GET Object example", async () => {
  const empty = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
  const s = await signV4({ ...AWS, method: "GET", path: "/test.txt", payloadHash: empty,
    headers: { Host: "examplebucket.s3.amazonaws.com", Range: "bytes=0-9", "x-amz-content-sha256": empty, "x-amz-date": AWS.amzDate } });
  assert.equal(s.canonicalRequest, `GET\n/test.txt\n\nhost:examplebucket.s3.amazonaws.com\nrange:bytes=0-9\nx-amz-content-sha256:${empty}\nx-amz-date:20130524T000000Z\n\nhost;range;x-amz-content-sha256;x-amz-date\n${empty}`);
  assert.equal(s.stringToSign.split("\n").at(-1), "7344ae5b7ee6c3e7e6b0fe0640412a37625d1fbfff95c48bbb2dc43964946972");
  assert.equal(s.signature, "f0e8bdb87c964420e857bd35b5d6ed310bd44f0170aba48dd91039c6036bdb41");
  assert.equal(s.authorization, "AWS4-HMAC-SHA256 Credential=AKIAIOSFODNN7EXAMPLE/20130524/us-east-1/s3/aws4_request,SignedHeaders=host;range;x-amz-content-sha256;x-amz-date,Signature=f0e8bdb87c964420e857bd35b5d6ed310bd44f0170aba48dd91039c6036bdb41");
});
test("SigV4: AWS's PUT Object example (a path that needs encoding)", async () => {
  const payload = await sha256hex("Welcome to Amazon S3.");
  assert.equal(payload, "44ce7dd67c959e0d3524ffac1771dfbba87d2b6b4b4e99e42034a8b803f8b072");
  const s = await signV4({ ...AWS, method: "PUT", path: "/test$file.text", payloadHash: payload,
    headers: { Host: "examplebucket.s3.amazonaws.com", Date: "Fri, 24 May 2013 00:00:00 GMT", "x-amz-date": AWS.amzDate,
      "x-amz-storage-class": "REDUCED_REDUNDANCY", "x-amz-content-sha256": payload } });
  assert.match(s.canonicalRequest, /^PUT\n\/test%24file\.text\n\n/);
  assert.equal(s.stringToSign.split("\n").at(-1), "9e0e90d9c76de8fa5b200d8c849cd5b8dc7a3be3951ddb7f6a76b4158342019d");
  assert.equal(s.signature, "98ad721746da40c64f1a55b78f14c238d841ea1380cd77a1b5971af0ece108bd");
});

// --- a mock S3 gateway ---------------------------------------------------------------------------------------------
const SECRET = "test-secret-never-sent";
function gateway() {
  const g = { objects: new Map(), calls: [], fail: 0, failGet: false };
  g.fetch = async (url, init = {}) => {
    const u = new URL(url), method = init.method ?? "GET", headers = Object.fromEntries(Object.entries(init.headers ?? {}).map(([k, v]) => [k.toLowerCase(), v]));
    g.calls.push({ url, method, headers });
    if (u.host === "cas-bridge.xethub.hf.co") {   // the signed CDN address the gateway redirects a GET to
      const k = u.searchParams.get("k");
      return g.objects.has(k) ? new Response(g.objects.get(k), { status: 200 }) : new Response("", { status: 404 });
    }
    const key = u.pathname.replace(/^\/proof-intake\//, "");
    if (g.fail > 0 || (method === "GET" && g.failGet)) { if (g.fail > 0) g.fail--; return new Response("down", { status: 503 }); }
    assert.match(headers.authorization ?? "", /^AWS4-HMAC-SHA256 Credential=KEYID\/\d{8}\/us-east-1\/s3\/aws4_request,SignedHeaders=[a-z0-9;-]+,Signature=[0-9a-f]{64}$/);
    if (method === "PUT") {
      assert.equal(headers["if-none-match"], "*");
      const bytes = new Uint8Array(init.body);
      assert.equal(headers["x-amz-content-sha256"], await sha256hex(bytes));
      if (g.objects.has(key)) return new Response("", { status: 412 });
      g.objects.set(key, bytes);
      return new Response("", { status: 200 });
    }
    if (!g.objects.has(key)) return new Response("", { status: 404 });
    return new Response(null, { status: 302, headers: { location: g.redirect ? g.redirect(key) : `https://cas-bridge.xethub.hf.co/o?k=${encodeURIComponent(key)}&sig=x` } });
  };
  g.bucket = (o = {}) => new HfBucket({ endpoint: "https://left-to-solve.s3.hf.co", bucket: "proof-intake", region: "us-east-1", keyId: "KEYID", secret: SECRET, fetch: g.fetch, ...o });
  return g;
}

test("the bucket client: keys, If-None-Match (412 = there), the 302 followed without credentials, hashes checked", async () => {
  const g = gateway(), b = g.bucket(), body = "theorem t : True := trivial\n", sha = await sha256hex(body);
  assert.equal(blobKey(sha), `blobs/${sha.slice(0, 2)}/${sha}.lean`);
  assert.throws(() => blobKey("../x"));
  assert.deepEqual(["d1", "shadow", "hf", "HF", " shadow ", "", undefined, "r2"].map(blobStoreMode), ["d1", "shadow", "hf", "hf", "shadow", "d1", "d1", "d1"]);
  assert.equal(await b.put(sha, body), "created");
  assert.equal(g.calls[0].url, `https://left-to-solve.s3.hf.co/proof-intake/blobs/${sha.slice(0, 2)}/${sha}.lean`);
  assert.equal(await b.put(sha, body), "exists");
  assert.equal(await b.get(sha), body);
  const cdn = g.calls.find((c) => c.url.startsWith("https://cas-bridge.xethub.hf.co/"));
  assert.ok(cdn && !("authorization" in cdn.headers), "the redirect target got the Authorization header");
  assert.ok(!JSON.stringify(g.calls).includes(SECRET), "the secret left the Worker");
  assert.equal(await b.get("0".repeat(64)), null);
  await assert.rejects(b.put("1".repeat(64), body), /does not match/);   // refused before any request
  g.objects.set(blobKey(sha), enc.encode("other bytes"));
  await assert.rejects(b.get(sha), /sha256 mismatch/);
  g.fail = 1;   // (one try: the retries are tested below)
  await assert.rejects(g.bucket({ retry: false }).put(await sha256hex("x"), "x"), (e) => e.status === 503 && !String(e.message).includes(SECRET));
});

test("the bucket client follows a GET's redirect only to https on Hugging Face's hosts; any other target: an error naming no URL", async () => {
  const ok = ["https://hf.co/x", "https://huggingface.co/x", "https://cas-bridge.xethub.hf.co/o?sig=1", "https://cdn-lfs.huggingface.co/a",
    "https://left-to-solve.s3.hf.co/p", "https://HF.CO./x"];
  const no = ["http://cas-bridge.xethub.hf.co/o", "https://evil.example/o", "https://hf.co.evil.example/o", "https://xhf.co/o",
    "https://evilhuggingface.co/o", "https://user:pw@hf.co/o", "https://hf.co:8443/o", "ftp://hf.co/o", "data:text/plain,x", "file:///etc/passwd"];
  for (const u of ok) assert.equal(redirectAllowed(new URL(u)), true, u);
  for (const u of no) assert.equal(redirectAllowed(new URL(u)), false, u);
  const g = gateway(), b = g.bucket(), body = "theorem r : True := trivial\n", sha = await sha256hex(body);
  assert.equal(await b.put(sha, body), "created");
  // a relative Location: resolved against the gateway (a Hugging Face host): followed
  g.redirect = (key) => `/cas?k=${encodeURIComponent(key)}`;
  const seen = g.calls.length;
  await assert.rejects(b.get(sha), (e) => e instanceof BucketError);   // (the mock serves objects only on the CDN host)
  assert.ok(g.calls.slice(seen).some((c) => c.url.startsWith("https://left-to-solve.s3.hf.co/cas?")));
  for (const to of ["https://evil.example/steal?k=", "http://cas-bridge.xethub.hf.co/o?k=", "https://hf.co.evil.example/o?k=", "javascript:alert(1)//"]) {
    g.redirect = (key) => to + encodeURIComponent(key);
    const before = g.calls.length;
    await assert.rejects(b.get(sha), (e) => e instanceof BucketError && e.op === "get" && e.status === 302
      && !/https?:|evil|blobs\/|cas-bridge/.test(e.message) && !e.message.includes(sha), to);
    assert.equal(g.calls.length, before + 1, `the client went on to ${to}`);   // the gateway's GET only, never the target
  }
  g.redirect = null;
  assert.equal(await b.get(sha), body);
});

// --- the D1 store in each mode ---------------------------------------------------------------------------------------
let sqlite = null;
try { sqlite = await import("node:sqlite"); } catch { /* older Node: skipped */ }
const dbSize = (db) => Number(db.prepare("PRAGMA page_count").get().page_count) * Number(db.prepare("PRAGMA page_size").get().page_size);
function d1(db) {
  const withMeta = (r) => ({ ...r, meta: { changes: Number(r.changes ?? 0), size_after: dbSize(db) } });
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => withMeta(db.prepare(sql).run(...args)),
    _run: () => (/^\s*SELECT/i.test(sql) ? { results: db.prepare(sql).all(...args), meta: withMeta({}).meta } : withMeta(db.prepare(sql).run(...args))),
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
const rows = (db) => db.prepare("SELECT sha256, content, store FROM sub_blobs ORDER BY content").all().map((r) => ({ ...r }));
const quiet = async (f) => { const e = console.error; console.error = () => {}; try { return await f(); } finally { console.error = e; } };
const skip = !sqlite && "node:sqlite unavailable";

test("d1 mode: as before (contents in D1, store 'd1', the bucket never called)", { skip }, async () => {
  const db = new sqlite.DatabaseSync(":memory:"), g = gateway();
  const s = new D1SubmitStore(d1(db), { blobStore: { mode: "d1", bucket: g.bucket() } });
  const r = await acceptSubmission(s, lookup, await body("alice", { "proofs/d.lean": "pd" }), new Date(), { live: true });
  assert.equal(r.ok, true, JSON.stringify(r));
  assert.deepEqual(rows(db).map((x) => [x.content, x.store]), [["pd", "d1"]]);
  assert.equal((await s.claim(10, 8e6, "claimd1aaaa", 3600, new Date(), FAR))[0].content, "pd");
  assert.equal(g.calls.length, 0);
  // a store with no blob options at all (as every caller before this change) is the same
  const db2 = new sqlite.DatabaseSync(":memory:"), s2 = new D1SubmitStore(d1(db2));
  assert.equal((await acceptSubmission(s2, lookup, await body("alice", { "proofs/d.lean": "pd" }))).ok, true);
  assert.deepEqual(rows(db2).map((x) => [x.content, x.store]), [["pd", "d1"]]);
});

test("the store column is added to a sub_blobs from before it, once (rows from before are 'd1')", { skip }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  db.exec("CREATE TABLE sub_blobs (sha256 TEXT PRIMARY KEY, git_blob TEXT NOT NULL, size INTEGER NOT NULL, content TEXT NOT NULL)");
  db.prepare("INSERT INTO sub_blobs VALUES (?, ?, 1, 'x')").run("a".repeat(64), "b".repeat(40));
  await new D1SubmitStore(d1(db)).head();
  await new D1SubmitStore(d1(db)).head();   // (another isolate: no second ALTER)
  assert.deepEqual(db.prepare("SELECT content, store FROM sub_blobs").all().map((r) => ({ ...r })), [{ content: "x", store: "d1" }]);
});

test("shadow: contents in D1 and in the bucket; a failing bucket fails no submission (counted)", { skip }, async () => {
  const db = new sqlite.DatabaseSync(":memory:"), g = gateway();
  const s = new D1SubmitStore(d1(db), { blobStore: { mode: "shadow", bucket: g.bucket() } });
  const r = await acceptSubmission(s, lookup, await body("alice", { "proofs/s1.lean": "ps1", "statements/s1.lean": "ss1" }), new Date(), { live: true });
  assert.equal(r.ok, true, JSON.stringify(r));
  assert.deepEqual(rows(db).map((x) => [x.content, x.store]), [["ps1", "d1"], ["ss1", "d1"]]);
  assert.deepEqual([...g.objects.keys()].sort(), (await Promise.all(["ps1", "ss1"].map(sha256hex))).map(blobKey).sort());
  assert.equal(s.blobStats.put, 2);
  g.fail = 10;
  const b2 = await body("alice", { "proofs/s2.lean": "ps2" });
  const r2 = await quiet(() => acceptSubmission(s, lookup, b2, new Date(), { live: true }));
  assert.equal(r2.ok, true, JSON.stringify(r2));
  assert.equal(rows(db).find((x) => x.content === "ps2")?.store, "d1");
  assert.equal(s.blobStats.putFailed, 1);
  // no bucket configured (no keys): the same
  const s3 = new D1SubmitStore(d1(db), { blobStore: { mode: "shadow", bucket: null } });
  const b3 = await body("alice", { "proofs/s3.lean": "ps3" });
  assert.equal((await quiet(() => acceptSubmission(s3, lookup, b3))).ok, true);
});

test("hf: the bucket first, a marked row without contents; a failing bucket: 503, no receipt, nothing stored", { skip }, async () => {
  const db = new sqlite.DatabaseSync(":memory:"), g = gateway();
  const s = new D1SubmitStore(d1(db), { blobStore: { mode: "hf", bucket: g.bucket() } });
  g.fail = 10;
  const b1 = await body("alice", { "proofs/h1.lean": "ph1", "statements/h1.lean": "sh1" });
  const bad = await quiet(() => acceptSubmission(s, lookup, b1, new Date(), { live: true }));
  assert.deepEqual([bad.ok, bad.status, bad.error], [false, 503, "blob_store_unavailable"]);
  for (const t of ["sub_receipts", "sub_blobs", "sub_nonces", "sub_submissions", "sub_queue"]) assert.equal(db.prepare(`SELECT COUNT(*) AS n FROM ${t}`).get().n, 0, t);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_reserve").get().n, 0, "the reservation was not given back");
  assert.equal(s.blobStats.putFailed > 0, true);
  // the bucket back: the same manifest is received (its nonce was never used)
  g.fail = 0;
  const ok = await acceptSubmission(s, lookup, b1, new Date(), { live: true });
  assert.equal(ok.ok, true, JSON.stringify(ok));
  assert.deepEqual(rows(db).map((x) => [x.content, x.store]), [["", "hf"], ["", "hf"]]);
  assert.equal(new TextDecoder().decode(g.objects.get(blobKey(await sha256hex("ph1")))), "ph1");
  // the claim hands the contents out as before, read from the bucket
  const files = await s.claim(10, 8e6, "claimhfaaaa", 3600, new Date(), FAR);
  assert.deepEqual(files.map((f) => [f.path, f.content]).sort(), [["proofs/h1.lean", "ph1"], ["statements/h1.lean", "sh1"]]);
  assert.ok(files.every((f) => !("blob_store" in f)));
  // credit reads the body too
  const rc = await s.receiptForCredit(files[0].seq);
  assert.equal(rc.content, files[0].content);
  assert.equal(rc.bodyUnavailable, undefined);
  // a body already in D1 keeps its row (and its contents) when sent again in hf mode
  const db2 = new sqlite.DatabaseSync(":memory:"), sd = new D1SubmitStore(d1(db2));
  await acceptSubmission(sd, lookup, await body("alice", { "proofs/k.lean": "pk" }));
  const sh = new D1SubmitStore(d1(db2), { blobStore: { mode: "hf", bucket: g.bucket() } });
  assert.equal((await acceptSubmission(sh, lookup, await body("alice", { "proofs/k2.lean": "pk" }))).ok, true);
  assert.deepEqual(rows(db2).map((x) => [x.content, x.store]), [["pk", "d1"]]);
});

test("hf: a body already in the bucket (412 on If-None-Match) is taken as stored", { skip }, async () => {
  const db = new sqlite.DatabaseSync(":memory:"), g = gateway();
  g.objects.set(blobKey(await sha256hex("p412")), enc.encode("p412"));
  const s = new D1SubmitStore(d1(db), { blobStore: { mode: "hf", bucket: g.bucket() } });
  const r = await acceptSubmission(s, lookup, await body("alice", { "proofs/e.lean": "p412" }));
  assert.equal(r.ok, true, JSON.stringify(r));
  assert.equal(s.blobStats.exists, 1);
  assert.equal(g.calls.filter((c) => c.method === "PUT").length, 1);
  assert.deepEqual(rows(db).map((x) => [x.content, x.store]), [["", "hf"]]);
});

test("claims: a body the bucket cannot serve (other bytes, missing, down) is never handed out; its submission goes back", { skip }, async () => {
  const db = new sqlite.DatabaseSync(":memory:"), g = gateway();
  const s = new D1SubmitStore(d1(db), { blobStore: { mode: "hf", bucket: g.bucket() } });
  const t0 = new Date();
  const a = await acceptSubmission(s, lookup, await body("alice", { "statements/m.lean": "sm", "proofs/m.lean": "pm" }), t0, { live: true });
  const b = await acceptSubmission(s, lookup, await body("alice", { "proofs/n.lean": "pn" }), t0, { live: true });
  assert.ok(a.ok && b.ok);
  // the proof's bytes in the bucket are not what its hash says: its whole submission is left out
  g.objects.set(blobKey(await sha256hex("pm")), enc.encode("tampered"));
  let unserved = 0;
  const got = await quiet(() => s.claim(10, 8e6, "claimmmmmmm", 3600, t0, FAR, { onUnserved: (k) => { unserved += k; } }));
  assert.deepEqual(got.map((f) => [f.path, f.content]), [["proofs/n.lean", "pn"]]);
  assert.equal(unserved, 2);
  const back = db.prepare("SELECT seq, state, claim, attempts, retry_at FROM sub_queue WHERE submission = ? ORDER BY seq").all(a.submission).map((r) => ({ ...r }));
  assert.deepEqual(back.map((r) => [r.state, r.claim, r.attempts]), [["queued", null, 0], ["queued", null, 0]]);
  assert.ok(back.every((r) => r.retry_at === new Date(t0.getTime() + BLOB_RETRY_MINUTES * 60_000).toISOString()));
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_claim_files WHERE claim = 'claimmmmmmm' AND seq IN (1, 2)").get().n, 0);
  // a retry of the same claim: what it holds, nothing more
  assert.deepEqual((await s.claim(10, 8e6, "claimmmmmmm", 3600, t0, FAR)).map((f) => f.path), ["proofs/n.lean"]);
  // not claimable before its retry time; afterwards, with the right bytes back, served whole
  assert.deepEqual(await s.claim(10, 8e6, "claimearlyy", 3600, new Date(t0.getTime() + 60_000), FAR), []);
  g.objects.set(blobKey(await sha256hex("pm")), enc.encode("pm"));
  const later = new Date(t0.getTime() + (BLOB_RETRY_MINUTES + 1) * 60_000);
  assert.deepEqual((await s.claim(10, 8e6, "claimlatera", 3600, later, FAR)).map((f) => [f.path, f.content]).sort(), [["proofs/m.lean", "pm"], ["statements/m.lean", "sm"]]);
  // the bucket down: credit gets no body (bodyUnavailable), never an empty one
  g.failGet = true;
  const rc = await quiet(() => s.receiptForCredit(1));
  assert.equal(rc.bodyUnavailable, true);
  // and no bucket at all (keys removed after a switch back to d1): rows marked 'hf' are not served either
  g.failGet = false;
  const s2 = new D1SubmitStore(d1(db), { blobStore: { mode: "d1", bucket: null } });
  const t2 = new Date(later.getTime() + 2 * 3600_000);   // (every lease ran out)
  assert.deepEqual(await quiet(() => s2.claim(10, 8e6, "claimnobuck", 3600, t2, FAR)), []);
});

test("the purge's offer measures a proof kept in the bucket; one it cannot read is left alone", { skip }, async () => {
  const db = new sqlite.DatabaseSync(":memory:"), g = gateway();
  const s = new D1SubmitStore(d1(db), { blobStore: { mode: "hf", bucket: g.bucket() } });
  const t0 = new Date("2026-12-04T00:00:00Z"), long = "theorem t : 1 + 1 = 2 := by\n  simp <;> simp <;> rfl\n";
  const r = await acceptSubmission(s, lookup, await body("alice", { "proofs/ns.lean": long + "-- mine\n" }), new Date(), { live: true });
  assert.equal(r.ok, true, JSON.stringify(r));
  // main holds a proof of the same length at that path (index load 7, observed now)
  db.prepare("INSERT OR REPLACE INTO main_files (path, blob, norm_len, added_at, load_gen) VALUES (?, ?, ?, ?, 7)")
    .run("proofs/ns.lean", await gitBlobId(enc.encode(long)), normLen(long), "2026-12-01T00:00:00Z");
  const now = new Date(Date.now() + 1000);
  db.prepare("INSERT OR REPLACE INTO main_sync (k, commit_sha, synced_at, observed_at, pending, pending_at, gen, load_gen) VALUES (1, ?, ?, ?, NULL, NULL, 1, 7)")
    .run("a".repeat(40), now.toISOString(), now.toISOString());
  const offer = (await s.purgeCandidates(now, { normLen, shorter: isShorter, paths: ["proofs/ns.lean"] })).candidates;
  assert.deepEqual(offer.map((c) => [c.path, c.reason, c.normLen]), [["proofs/ns.lean", "not_shorter", normLen(long + "-- mine\n")]]);
  g.failGet = true;
  assert.deepEqual((await quiet(() => s.purgeCandidates(now, { normLen, shorter: isShorter, paths: ["proofs/ns.lean"] }))).candidates, []);
});

// --- retries (Hugging Face's advice for its S3 gateway: backoff with jitter on 503 / SlowDown, Retry-After honored) ----
/** A gateway (the mock above) whose next PUTs are answered by `script` (a status, or "net" for a network error) first. */
function scripted(script, headers = {}) {
  const g = gateway(), inner = g.fetch;
  g.puts = 0;
  g.fetch = async (url, init = {}) => {
    if ((init.method ?? "GET") === "PUT") {
      g.puts++;
      const next = script.shift();
      if (next === "net") { g.calls.push({ url, method: "PUT", headers: {} }); throw new TypeError("fetch failed"); }
      if (next !== undefined) {
        g.calls.push({ url, method: "PUT", headers: {} });
        return new Response(next === 503 ? "<Error><Code>SlowDown</Code><Message>Please reduce your request rate.</Message></Error>" : "no", { status: next, headers });
      }
    }
    return inner(url, init);
  };
  return g;
}
const recorder = () => { const r = { slept: [], sleep: async (ms) => { r.slept.push(ms); } }; return r; };

test("put retries: a 503 SlowDown then success; the wait is the jittered backoff", async () => {
  const g = scripted([503]), rec = recorder(), body = "theorem r1 : True := trivial\n", sha = await sha256hex(body);
  const b = g.bucket({ retry: { sleep: rec.sleep, random: () => 0.5 } });
  assert.equal(await b.put(sha, body), "created");
  assert.equal(g.puts, 2);
  assert.deepEqual(rec.slept, [125]);   // (attempt 1: 0.5 x min(2 s, 250 ms))
  assert.equal(new TextDecoder().decode(g.objects.get(blobKey(sha))), body);
  // a network error (no answer at all) is tried again too; a 429 as well
  const g2 = scripted(["net", 429]), rec2 = recorder();
  assert.equal(await g2.bucket({ retry: { sleep: rec2.sleep, random: () => 1 } }).put(sha, body), "created");
  assert.deepEqual([g2.puts, rec2.slept], [3, [250, 500]]);
});

test("put retries: Retry-After honored (a floor, up to 5 s); a longer one is not waited for", async () => {
  const body = "theorem r2 : True := trivial\n", sha = await sha256hex(body);
  const g = scripted([503], { "retry-after": "2" }), rec = recorder();
  assert.equal(await g.bucket({ retry: { sleep: rec.sleep, random: () => 0 } }).put(sha, body), "created");
  assert.deepEqual(rec.slept, [2_000]);
  const g2 = scripted([503, 503], { "retry-after": "30" }), rec2 = recorder();
  await assert.rejects(g2.bucket({ retry: { sleep: rec2.sleep } }).put(sha, body), (e) => e instanceof BucketError && e.status === 503 && e.info.retryAfter === "30");
  assert.deepEqual([g2.puts, rec2.slept], [1, []]);
});

test("put retries: given up after 3 tries; never for a refusal (403, 400) or a body that does not match its hash", async () => {
  const body = "theorem r3 : True := trivial\n", sha = await sha256hex(body);
  const g = scripted([503, 503, 503, 503]), rec = recorder();
  await assert.rejects(g.bucket({ retry: { sleep: rec.sleep } }).put(sha, body), (e) => e instanceof BucketError && e.status === 503 && e.info.code === "SlowDown");
  assert.equal(BUCKET_RETRY.tries, 3);
  assert.deepEqual([g.puts, rec.slept.length], [3, 2]);
  assert.ok(rec.slept.every((ms, i) => ms >= 0 && ms <= 250 * 2 ** i), JSON.stringify(rec.slept));
  for (const status of [403, 400, 404]) {
    const g2 = scripted([status]), rec2 = recorder();
    await assert.rejects(g2.bucket({ retry: { sleep: rec2.sleep } }).put(sha, body), (e) => e.status === status);
    assert.deepEqual([g2.puts, rec2.slept], [1, []], String(status));
  }
  const g3 = scripted([]), rec3 = recorder();
  await assert.rejects(g3.bucket({ retry: { sleep: rec3.sleep } }).put("1".repeat(64), body), /does not match/);
  assert.deepEqual([g3.puts, rec3.slept], [0, []]);
  assert.equal(retryableBucketError(new Error("x")), false);
  assert.equal(retryableBucketError(new BucketError("put", null, "timeout")), true);
  assert.equal(retryableBucketError(new BucketError("put", null, "content does not match its sha256")), false);
  assert.equal(retryableBucketError(new BucketError("put", 400, "HTTP 400", { code: "SlowDown", retryAfter: null, rateLimit: null })), true);
});

test("put retries: the waits are bounded (jitter within its ceiling, at most 6 s in all, no try past the deadline)", async () => {
  // full jitter: [0, min(cap, base * 2^(n-1)))
  for (const [attempt, ceil] of [[1, 250], [2, 500], [3, 1_000], [4, 2_000], [9, 2_000]]) {
    assert.equal(backoffMs(attempt, () => 0), 0);
    assert.equal(backoffMs(attempt, () => 1), ceil);
    for (let i = 0; i < 200; i++) { const w = backoffMs(attempt); assert.ok(w >= 0 && w <= ceil, `${attempt}: ${w}`); }
  }
  const fail = () => { throw new BucketError("put", 503, "HTTP 503", { code: "SlowDown", retryAfter: "4", rateLimit: null }); };
  // Retry-After 4 s twice: 8 s > the 6 s of waits allowed: the second wait is not taken
  const rec = recorder();
  let n = 0;
  await assert.rejects(withBucketRetry(async () => { n++; fail(); }, { sleep: rec.sleep }), /HTTP 503/);
  assert.deepEqual([n, rec.slept], [2, [4_000]]);
  // a deadline already past: no retry at all
  const rec2 = recorder();
  n = 0;
  await assert.rejects(withBucketRetry(async () => { n++; fail(); }, { sleep: rec2.sleep, deadline: Date.now() - 1 }), /HTTP 503/);
  assert.deepEqual([n, rec2.slept], [1, []]);
});

test("hf door: a throttled PUT is retried and the submission received; a bucket that stays down: 503, the rest not sent", { skip }, async () => {
  const db = new sqlite.DatabaseSync(":memory:"), g = scripted([503, 503]);
  const s = new D1SubmitStore(d1(db), { blobStore: { mode: "hf", bucket: g.bucket({ retry: { sleep: async () => {} } }) } });
  const b1 = await body("alice", { "proofs/rt.lean": "prt" });
  const ok = await quiet(() => acceptSubmission(s, lookup, b1, new Date(), { live: true }));
  assert.equal(ok.ok, true, JSON.stringify(ok));
  assert.deepEqual([g.puts, s.blobStats.put, s.blobStats.putFailed], [3, 1, 0]);
  // down for good: BLOB_PUT_CONCURRENCY bodies tried 3 times each, the others never sent; nothing written
  assert.equal(BLOB_PUT_CONCURRENCY, 6);
  const g2 = gateway();
  g2.fail = 1e9;
  const db2 = new sqlite.DatabaseSync(":memory:");
  const s2 = new D1SubmitStore(d1(db2), { blobStore: { mode: "hf", bucket: g2.bucket({ retry: { sleep: async () => {} } }) } });
  const files = Object.fromEntries(Array.from({ length: 12 }, (_, i) => [`proofs/down${i}.lean`, `pdown${i}`]));
  const b2 = await body("alice", files);
  const bad = await quiet(() => acceptSubmission(s2, lookup, b2, new Date(), { live: true }));
  assert.deepEqual([bad.ok, bad.status, bad.error], [false, 503, "blob_store_unavailable"]);
  assert.equal(g2.calls.filter((c) => c.method === "PUT").length, BLOB_PUT_CONCURRENCY * 3);
  assert.equal(s2.blobStats.putFailed, 12);
  for (const t of ["sub_receipts", "sub_blobs", "sub_queue"]) assert.equal(db2.prepare(`SELECT COUNT(*) AS n FROM ${t}`).get().n, 0, t);
});

test("put retries: a 409 (a conflicting upload of the same key) is tried again, never taken as stored", async () => {
  const body = "theorem r409 : True := trivial\n", sha = await sha256hex(body);
  assert.equal(retryableBucketError(new BucketError("put", 409, "HTTP 409", { code: "ConditionalRequestConflict", retryAfter: null, rateLimit: null })), true);
  assert.equal(retryableBucketError(new BucketError("put", 409, "HTTP 409")), true);
  // the other upload finished meanwhile: the next try is a 412, "exists"
  const g = scripted([409]), rec = recorder();
  g.objects.set(blobKey(sha), enc.encode(body));
  assert.equal(await g.bucket({ retry: { sleep: rec.sleep, random: () => 0 } }).put(sha, body), "exists");
  assert.equal(g.puts, 2);
  // the other upload failed: the next try writes it
  const g2 = scripted([409]);
  assert.equal(await g2.bucket({ retry: { sleep: async () => {} } }).put(sha, body), "created");
  assert.deepEqual([g2.puts, new TextDecoder().decode(g2.objects.get(blobKey(sha)))], [2, body]);
  // a conflict that lasts: an error after 3 tries (never "exists" with nothing stored)
  const g3 = scripted([409, 409, 409]);
  await assert.rejects(g3.bucket({ retry: { sleep: async () => {} } }).put(sha, body), (e) => e instanceof BucketError && e.status === 409);
  assert.deepEqual([g3.puts, g3.objects.has(blobKey(sha))], [3, false]);
});

/** A gateway whose PUTs never answer (until their timeout aborts them), after the first `script` answers. */
function hanging(script = []) {
  const g = scripted(script), inner = g.fetch;
  g.fetch = async (url, init = {}) => {
    if ((init.method ?? "GET") === "PUT" && !script.length) {
      g.puts++;
      g.calls.push({ url, method: "PUT", headers: {} });
      // (an interval keeps node's event loop alive meanwhile: AbortSignal.timeout's timer does not)
      const alive = setInterval(() => {}, 1_000);
      return new Promise((_, reject) => init.signal.addEventListener("abort", () => { clearInterval(alive); reject(init.signal.reason); }));
    }
    return inner(url, init);
  };
  return g;
}

test("put timeouts: each try at most tryTimeoutMs; a try again cut to the time left before the deadline, and started only with minTryMs left", async () => {
  const body = "theorem rt : True := trivial\n", sha = await sha256hex(body);
  assert.ok(BLOB_PUT_TRY_TIMEOUT_MS < BLOB_PUT_RETRY_WINDOW_MS, "a first try that timed out leaves time for another");
  assert.equal(BUCKET_RETRY.minTryMs, 1_000);
  // tryTimeoutMs below the bucket's timeout (10 s): every try ends after it, and is tried again (a timeout is retryable)
  let g = hanging(), t0 = Date.now();
  await assert.rejects(g.bucket({ retry: { sleep: async () => {} } }).put(sha, body, { tryTimeoutMs: 40, deadline: Date.now() + 5_000 }),
    (e) => e instanceof BucketError && e.transport === "timeout");
  assert.equal(g.puts, 3);
  assert.ok(Date.now() - t0 < 3_000, `took ${Date.now() - t0} ms`);
  // a try again lasts at most the time left: the first try refused at once (503), the second hangs, aborted at the
  // deadline (not after the bucket's 10 s); no third (less than minTryMs left)
  g = hanging([503]); t0 = Date.now();
  await assert.rejects(g.bucket({ retry: { sleep: async () => {}, random: () => 0, minTryMs: 50 } }).put(sha, body, { deadline: Date.now() + 300 }),
    (e) => e instanceof BucketError && e.transport === "timeout");
  const took = Date.now() - t0;
  assert.equal(g.puts, 2);
  assert.ok(took >= 200 && took < 3_000, `took ${took} ms`);
  // withBucketRetry: f is given the try's number; no try again with less than minTryMs before the deadline
  const fail = () => { throw new BucketError("put", 503, "HTTP 503"); };
  const seen = [];
  await assert.rejects(withBucketRetry(async (a) => { seen.push(a); fail(); }, { sleep: async () => {}, random: () => 0 }), /HTTP 503/);
  assert.deepEqual(seen, [1, 2, 3]);
  let n = 0;
  await assert.rejects(withBucketRetry(async () => { n++; fail(); }, { sleep: async () => {}, random: () => 0, deadline: Date.now() + 500 }), /HTTP 503/);
  assert.equal(n, 1);
  n = 0;
  await assert.rejects(withBucketRetry(async () => { n++; fail(); }, { sleep: async () => {}, random: () => 0, deadline: Date.now() + 500, minTryMs: 0 }), /HTTP 503/);
  assert.equal(n, 3);
});

test("hf door: at most BLOB_PUT_CONCURRENCY (6, the Workers runtime's open connections) PUTs in flight", { skip }, async () => {
  assert.ok(BLOB_PUT_CONCURRENCY <= 6);
  const g = gateway(), inner = g.fetch;
  let inflight = 0, most = 0;
  g.fetch = async (url, init = {}) => {
    inflight++; most = Math.max(most, inflight);
    try { await new Promise((r) => setTimeout(r, 5)); return await inner(url, init); } finally { inflight--; }
  };
  const s = new D1SubmitStore(d1(new sqlite.DatabaseSync(":memory:")), { blobStore: { mode: "hf", bucket: g.bucket() } });
  const files = Object.fromEntries(Array.from({ length: 20 }, (_, i) => [`proofs/cc${i}.lean`, `pcc${i}`]));
  const r = await acceptSubmission(s, lookup, await body("alice", files), new Date(), { live: true });
  assert.equal(r.ok, true, JSON.stringify(r));
  assert.deepEqual([g.calls.filter((c) => c.method === "PUT").length, most], [20, BLOB_PUT_CONCURRENCY]);
});

test("hf door: a commit tried again (the chain moved) does not put again the bodies the first attempt put; the mirror gets them all", { skip }, async () => {
  const db = new sqlite.DatabaseSync(":memory:"), g = gateway(), inner = g.fetch, base = d1(db);
  // the first commit's transaction fails once, right after its PUTs (as when another submission took the next number)
  let failNext = false;
  g.fetch = async (url, init = {}) => { if ((init.method ?? "GET") === "PUT") failNext = true; return inner(url, init); };
  let failed = 0;
  const db1 = { ...base, async batch(stmts) { if (failNext) { failNext = false; failed++; throw new Error("conflict"); } return base.batch(stmts); } };
  const mirrored = [];
  const mirror = { put: async (sha) => { mirrored.push(sha); return "created"; }, get: async () => null };
  const s = new D1SubmitStore(db1, { blobStore: { mode: "hf", bucket: g.bucket(), mirror: { write: true, bucket: mirror } } });
  const files = Object.fromEntries(Array.from({ length: 9 }, (_, i) => [`proofs/again${i}.lean`, `pagain${i}`]));
  const b = await body("alice", files);
  const r = await quiet(() => acceptSubmission(s, lookup, b, new Date(), { live: true }));
  assert.equal(r.ok, true, JSON.stringify(r));
  assert.equal(failed, 1);
  assert.equal(g.calls.filter((c) => c.method === "PUT").length, 9);   // (9 x 2 before)
  assert.deepEqual([s.blobStats.put, s.blobStats.exists, s.blobStats.putFailed], [9, 0, 0]);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_blobs WHERE store = 'hf' AND content = ''").get().n, 9);
  assert.deepEqual(mirrored.sort(), (await Promise.all(Object.values(files).map(sha256hex))).sort());
});

// --- reconciliation: the bucket listed (ListObjectsV2) and compared with D1's rows marked 'hf' -------------------------
/** A gateway that also answers ListObjectsV2 (GET /proof-intake?list-type=2), pageSize keys a page at most. */
function listing(pageSize = 1000) {
  const g = gateway(), inner = g.fetch;
  g.lists = [];
  g.fetch = async (url, init = {}) => {
    const u = new URL(url);
    if (u.pathname === "/proof-intake" && u.searchParams.get("list-type") === "2") {
      const headers = Object.fromEntries(Object.entries(init.headers ?? {}).map(([k, v]) => [k.toLowerCase(), v]));
      g.calls.push({ url, method: init.method ?? "GET", headers });
      assert.match(headers.authorization ?? "", /^AWS4-HMAC-SHA256 Credential=KEYID\/\d{8}\/us-east-1\/s3\/aws4_request,SignedHeaders=host;x-amz-content-sha256;x-amz-date,Signature=[0-9a-f]{64}$/);
      g.lists.push(Object.fromEntries(u.searchParams));
      const prefix = u.searchParams.get("prefix") ?? "", max = Math.min(pageSize, Number(u.searchParams.get("max-keys") ?? 1000));
      const after = u.searchParams.get("continuation-token") ? Buffer.from(u.searchParams.get("continuation-token"), "base64url").toString() : (u.searchParams.get("start-after") ?? "");
      const keys = [...g.objects.keys()].filter((k) => k.startsWith(prefix) && k > after).sort();
      const page = keys.slice(0, max), more = keys.length > max;
      const xml = `<?xml version="1.0" encoding="UTF-8"?><ListBucketResult xmlns="http://s3.amazonaws.com/doc/2006-03-01/"><Name>proof-intake</Name><Prefix>${prefix}</Prefix><KeyCount>${page.length}</KeyCount><MaxKeys>${max}</MaxKeys><IsTruncated>${more}</IsTruncated>`
        + page.map((k) => `<Contents><Key>${k}</Key><LastModified>2026-12-18T00:00:00.000Z</LastModified><ETag>"not-an-md5"</ETag><Size>${g.objects.get(k).length}</Size><StorageClass>STANDARD</StorageClass></Contents>`).join("")
        + (more ? `<NextContinuationToken>${Buffer.from(page.at(-1)).toString("base64url")}</NextContinuationToken>` : "") + "</ListBucketResult>";
      return new Response(xml, { status: 200 });
    }
    return inner(url, init);
  };
  return g;
}

test("listing: ListObjectsV2 signed with its query, paginated by continuation token; the ETag never read", async () => {
  const g = listing(2), b = g.bucket();
  const shas = [];
  for (let i = 0; i < 5; i++) { const c = `theorem l${i} : True := trivial\n`; shas.push(await sha256hex(c)); await b.put(shas[i], c); }
  g.objects.set("blobs/readme.txt", enc.encode("x"));
  const p1 = await b.listPage({ maxKeys: 2 });
  assert.equal(p1.objects.length, 2);
  assert.ok(p1.next);
  assert.deepEqual(g.lists[0], { "list-type": "2", prefix: "blobs/", "max-keys": "2" });
  const all = [...p1.objects];
  for (let next = p1.next; next;) { const p = await b.listPage({ token: next }); all.push(...p.objects); next = p.next; }
  assert.equal(all.length, 6);
  assert.deepEqual(all.map((o) => o.key), [...g.objects.keys()].sort());
  assert.ok(all.every((o) => o.size === g.objects.get(o.key).length));
  // start-after (a pass that carries on from a key)
  const after = await b.listPage({ startAfter: all[3].key });
  assert.deepEqual(after.objects.map((o) => o.key), all.slice(4, 6).map((o) => o.key));
  assert.ok(!JSON.stringify(g.calls).includes(SECRET));
  // a page that is not a listing, or a truncated one without its token: an error
  assert.throws(() => parseListPage("<Error><Code>AccessDenied</Code></Error>"), BucketError);
  assert.throws(() => parseListPage("<ListBucketResult><IsTruncated>true</IsTruncated></ListBucketResult>"), BucketError);
  assert.deepEqual(parseListPage("<ListBucketResult><IsTruncated>false</IsTruncated><Contents><Key>a&amp;b</Key><Size>3</Size></Contents></ListBucketResult>"),
    { objects: [{ key: "a&b", size: 3 }], next: null });
  // an error answer: a BucketError (op "list") naming no key
  const g2 = listing();
  const inner = g2.fetch;
  g2.fetch = async (url, init) => (new URL(url).searchParams.get("list-type") ? new Response("<Error><Code>SlowDown</Code></Error>", { status: 503 }) : inner(url, init));
  await assert.rejects(g2.bucket().listPage(), (e) => e instanceof BucketError && e.op === "list" && e.status === 503 && e.info.code === "SlowDown");
  assert.equal(shaOfBlobKey(blobKey(shas[0])), shas[0]);
  assert.equal(shaOfBlobKey(`blobs/zz/${shas[0]}.lean`), null);
  assert.equal(shaOfBlobKey("blobs/readme.txt"), null);
});

test("reconciliation: keys and sizes against D1's rows marked 'hf', page by page; missing, other sizes, extras; resumable", { skip }, async () => {
  const db = new sqlite.DatabaseSync(":memory:"), g = listing(3), b = g.bucket();
  const s = new D1SubmitStore(d1(db), { blobStore: { mode: "hf", bucket: b } });
  const contents = Array.from({ length: 10 }, (_, i) => `theorem c${i} : True := trivial -- ${"x".repeat(i)}\n`);
  const r1 = await acceptSubmission(s, lookup, await body("alice", Object.fromEntries(contents.map((c, i) => [`proofs/c${i}.lean`, c]))), new Date(), { live: true });
  assert.equal(r1.ok, true, JSON.stringify(r1));
  const shas = (await Promise.all(contents.map(sha256hex))).sort();
  // all there: everything matched
  const rows = (lo, hi, n) => s.hfBlobRange(lo, hi, n);
  const list = (o) => b.listPage({ maxKeys: 3, ...o });
  const ok = await reconcileBlobs(list, rows);
  assert.deepEqual([ok.listed, ok.rows, ok.matched, ok.missing, ok.sizeMismatch, ok.extra, ok.foreign, ok.complete, ok.pages], [10, 10, 10, 0, 0, 0, 0, true, 4]);
  // one object gone, one of another size, one extra object (a shadow copy, no 'hf' row), one foreign key; small D1 pages
  g.objects.delete(blobKey(shas[4]));
  g.objects.set(blobKey(shas[7]), enc.encode("short"));
  const extra = await sha256hex("only in the bucket");
  g.objects.set(blobKey(extra), enc.encode("only in the bucket"));
  g.objects.set("blobs/zz/notes.txt", enc.encode("?"));
  const bad = await reconcileBlobs(list, rows, { rowsPage: 2 });
  assert.deepEqual([bad.listed, bad.rows, bad.matched, bad.missing, bad.sizeMismatch, bad.extra, bad.foreign, bad.complete],
    [11, 10, 8, 1, 1, 1, 1, true]);
  assert.deepEqual(bad.samples, { missing: [shas[4]], sizeMismatch: [shas[7]] });
  // the last hashes missing (past the last listed key) are found too
  const last = shas.at(-1);
  g.objects.delete(blobKey(last));
  const tail = await reconcileBlobs(list, rows);
  assert.ok(tail.samples.missing.includes(last));
  g.objects.set(blobKey(last), enc.encode(contents.find((c) => sha256hexSync(c) === last) ?? ""));
  // at most maxPages a pass; the next pass carries on from `through`, and the two passes add up to one whole one
  const p1 = await reconcileBlobs(list, rows, { maxPages: 2 });
  assert.equal(p1.complete, false);
  const p2 = await reconcileBlobs(list, rows, { startAfter: p1.through });
  assert.equal(p2.complete, true);
  const whole = await reconcileBlobs(list, rows);
  for (const k of ["listed", "rows", "matched", "missing", "sizeMismatch", "extra", "foreign"]) assert.equal(p1[k] + p2[k], whole[k], k);
  // read-only: no PUT, no DELETE during the passes
  const before = g.calls.length;
  await reconcileBlobs(list, rows);
  assert.ok(g.calls.slice(before).every((c) => c.method === "GET"));
  assert.ok(g.lists.length > 0);
});

test("migrations/submissions/0001_sub_blobs_hf.sql: a covering partial index the reconciliation's reads use; idempotent; the same rows", { skip }, async () => {
  const db = new sqlite.DatabaseSync(":memory:"), g = gateway();
  const s = new D1SubmitStore(d1(db), { blobStore: { mode: "hf", bucket: g.bucket() } });
  const r = await acceptSubmission(s, lookup, await body("alice", Object.fromEntries(Array.from({ length: 6 }, (_, i) => [`proofs/ix${i}.lean`, `pix${i}`]))), new Date(), { live: true });
  assert.equal(r.ok, true, JSON.stringify(r));
  db.prepare("INSERT INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, ?, ?)").run("0".repeat(63) + "1", "0".repeat(40), 3, "abc");   // (a row kept in D1)
  const plain = (xs) => xs.map((x) => x.map((y) => ({ ...y })));
  const before = plain([await s.hfBlobRange("", null, 100), await s.hfBlobRange("", "8".repeat(64), 100)]);
  const sql = readFileSync(new URL("../migrations/submissions/0001_sub_blobs_hf.sql", import.meta.url), "utf8");
  assert.match(sql, /^CREATE INDEX IF NOT EXISTS sub_blobs_hf ON sub_blobs \(sha256, size\) WHERE store = 'hf';$/m);
  assert.doesNotMatch(sql.replace(/^--.*$/gm, ""), /\b(DROP|ALTER|DELETE|UPDATE|INSERT)\b/i);
  db.exec(sql); db.exec(sql);   // (twice: idempotent)
  const plan = (q) => db.prepare(`EXPLAIN QUERY PLAN ${q}`).all().map((x) => x.detail).join(" ");
  assert.match(plan("SELECT sha256, size FROM sub_blobs WHERE sha256 > '' AND store = 'hf' ORDER BY sha256 LIMIT 10"), /COVERING INDEX sub_blobs_hf/);
  assert.match(plan("SELECT sha256, size FROM sub_blobs WHERE sha256 > '' AND sha256 <= 'f' AND store = 'hf' ORDER BY sha256 LIMIT 10"), /COVERING INDEX sub_blobs_hf/);
  const after = plain([await s.hfBlobRange("", null, 100), await s.hfBlobRange("", "8".repeat(64), 100)]);
  assert.deepEqual(after, before);
  assert.equal(after[0].length, 6);
  // the Worker never creates it (too long a build for a request): only this file does
  assert.ok(!/sub_blobs_hf/.test(readFileSync(new URL("../lib/submitstore.ts", import.meta.url), "utf8")));
});

function sha256hexSync(s) { return createHash("sha256").update(s).digest("hex"); }
