// The checking server's signed receipts (lib/hzreceipt.ts): hz1's own TEST receipts (tests/hz1_test_receipts.json, key
// hz1-test-1: TEST ONLY, never trusted for credit, refused unless test keys are allowed) and receipts signed here with a
// key made by the test. `now` is fixed (the samples expire 2026-12-19T19:51:40Z).
// Run: node --experimental-strip-types --no-warnings --test tests/hzreceipt.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { canonicalJson, parseReceiptKeys, sameClaimBatch, verifyReceipt } from "../lib/hzreceipt.ts";

const S = JSON.parse(readFileSync(new URL("./hz1_test_receipts.json", import.meta.url), "utf8"));
const NOW = new Date("2026-12-19T00:00:00Z");
const b64 = (b) => Buffer.from(b).toString("base64");
const expectOf = (rec) => ({ seq: rec.seq, path: rec.path, sha256: rec.sha256 });

/** A key of the test's own, its production-style id (the first 16 hex of sha256 of the raw key), and a signer. */
async function makeKey() {
  const kp = await crypto.subtle.generateKey({ name: "Ed25519" }, true, ["sign", "verify"]);
  const raw = new Uint8Array(await crypto.subtle.exportKey("raw", kp.publicKey));
  const id = createHash("sha256").update(raw).digest("hex").slice(0, 16);
  const sign = async (rec, { keyId = id, bytes } = {}) => {
    const record = bytes ?? canonicalJson(rec);
    const sig = b64(await crypto.subtle.sign({ name: "Ed25519" }, kp.privateKey, new TextEncoder().encode(record)));
    return { record, sig, key_id: keyId };
  };
  return { id, pub: b64(raw), sign };
}
const base = (k, o = {}) => ({
  alg: "ed25519", attempt: 1, bytes: 10, checks: ["compile", "guard", "axioms"], env_commit: "a".repeat(40), expires: Math.floor(NOW.getTime() / 1000) + 3600,
  failed_check: null, git_blob: "b".repeat(40), issued: Math.floor(NOW.getTime() / 1000) - 60, job_id: "j_1", key_id: k.id, lts_check_commit: "c".repeat(40),
  path: "proofs/x.lean", prereqs: [], seq: 7, sha256: "d".repeat(64), toolchain: "lean-4", v: 1, verdict: "accepted", ...o,
});

test("hz1's TEST receipts: their files, canonical bytes and signatures check; the test key only when allowed", async () => {
  for (const r of S.receipts) {
    const rec = JSON.parse(r.record), file = Buffer.from(r.file_b64, "base64");
    assert.equal(createHash("sha256").update(file).digest("hex"), rec.sha256);
    assert.equal(createHash("sha1").update(Buffer.concat([Buffer.from(`blob ${file.length}\0`), file])).digest("hex"), rec.git_blob);
    assert.equal(file.length, rec.bytes);
    assert.equal(canonicalJson(rec), r.record, "the samples are in canonical form");
  }
  const none = await parseReceiptKeys(JSON.stringify({ [S.key_id]: S.pub_b64 }));
  assert.equal(none.size, 0, "a test key is never in a key set unless allowed");
  const keys = await parseReceiptKeys(JSON.stringify({ [S.key_id]: S.pub_b64 }), { allowTest: true });
  assert.equal(keys.size, 1);
  for (const r of S.receipts) {
    const rec = JSON.parse(r.record), rc = { record: r.record, sig: r.sig, key_id: S.key_id };
    const ok = await verifyReceipt(rc, keys, expectOf(rec), NOW);
    assert.equal(ok.ok, true, JSON.stringify(ok));
    assert.equal(ok.record.verdict, rec.seq === 1 ? "accepted" : "rejected");   // (the verdict is judged by the accept, not here)
    assert.equal((await verifyReceipt(rc, none, expectOf(rec), NOW)).reason, "test_key");
    assert.equal((await verifyReceipt(rc, keys, expectOf(rec), new Date("2026-12-19T19:51:41Z"))).reason, "expired");
    assert.equal((await verifyReceipt(rc, keys, { ...expectOf(rec), seq: rec.seq + 1 }, NOW)).reason, "receipt_mismatch");
    // the bytes as given, never re-serialized: the same record with spaces is refused, not normalized
    assert.equal((await verifyReceipt({ ...rc, record: JSON.stringify(rec, null, 1) }, keys, expectOf(rec), NOW)).reason, "not_canonical");
    assert.equal((await verifyReceipt({ ...rc, record: rec }, keys, expectOf(rec), NOW)).reason, "malformed", "an object is never re-serialized");
    // one character changed, still canonical: the signature fails
    const tampered = r.record.replace('"attempt":1', '"attempt":2');
    assert.equal((await verifyReceipt({ ...rc, record: tampered }, keys, expectOf(rec), NOW)).reason, "bad_sig");
  }
  // the two samples' signatures swapped: neither checks
  const [a, b] = S.receipts;
  assert.equal((await verifyReceipt({ record: a.record, sig: b.sig, key_id: S.key_id }, keys, expectOf(JSON.parse(a.record)), NOW)).reason, "bad_sig");
});

test("keys: a production key's id must be the first 16 hex of its sha256; malformed entries are left out", async () => {
  const k = await makeKey();
  const keys = await parseReceiptKeys(JSON.stringify({ [k.id]: k.pub, deadbeefdeadbeef: k.pub, short: "AAAA", [S.key_id]: S.pub_b64 }));
  assert.deepEqual([...keys.keys()], [k.id]);
  assert.equal((await parseReceiptKeys("not json")).size, 0);
  assert.equal((await parseReceiptKeys("{}")).size, 0);
});

test("verify: good, bad signature, expired, wrong seq, key and form checks", async () => {
  const k = await makeKey(), other = await makeKey();
  const keys = await parseReceiptKeys({ [k.id]: k.pub, [other.id]: other.pub });
  const rec = base(k);
  const good = await k.sign(rec);
  assert.deepEqual((await verifyReceipt(good, keys, expectOf(rec), NOW)).ok, true);
  assert.equal((await verifyReceipt({ ...good, sig: (await other.sign(rec)).sig }, keys, expectOf(rec), NOW)).reason, "bad_sig");
  assert.equal((await verifyReceipt({ ...good, sig: "AAAA" }, keys, expectOf(rec), NOW)).reason, "bad_sig");
  assert.equal((await verifyReceipt(await k.sign(base(k, { expires: Math.floor(NOW.getTime() / 1000) - 1 })), keys, expectOf(rec), NOW)).reason, "expired");
  assert.equal((await verifyReceipt(good, keys, { ...expectOf(rec), seq: 8 }, NOW)).reason, "receipt_mismatch");
  assert.equal((await verifyReceipt(good, keys, { ...expectOf(rec), sha256: "e".repeat(64) }, NOW)).reason, "receipt_mismatch");
  assert.equal((await verifyReceipt(good, keys, { ...expectOf(rec), path: "proofs/y.lean" }, NOW)).reason, "receipt_mismatch");
  // the record names another key than the receipt's (both trusted)
  assert.equal((await verifyReceipt(await k.sign(base(k, { key_id: other.id })), keys, expectOf(rec), NOW)).reason, "key_mismatch");
  assert.equal((await verifyReceipt({ ...good, key_id: "0123456789abcdef" }, keys, expectOf(rec), NOW)).reason, "unknown_key");
  assert.equal((await verifyReceipt(await k.sign(base(k, { v: 2 })), keys, expectOf(rec), NOW)).reason, "bad_version");
  assert.equal((await verifyReceipt(await k.sign(base(k, { alg: "rsa" })), keys, expectOf(rec), NOW)).reason, "bad_alg");
  assert.equal((await verifyReceipt(await k.sign(base(k, { bytes: 1.5 })), keys, expectOf(rec), NOW)).reason, "not_canonical", "integers only");
  // unknown fields are kept and ignored (the field set may still change)
  assert.equal((await verifyReceipt(await k.sign(base(k, { zz_new: { a: [1, null] } })), keys, expectOf(rec), NOW)).ok, true);
  assert.equal((await verifyReceipt(undefined, keys, expectOf(rec), NOW)).reason, "unsigned");
  assert.equal((await verifyReceipt(null, keys, expectOf(rec), NOW)).reason, "unsigned");
  assert.equal((await verifyReceipt("x", keys, expectOf(rec), NOW)).reason, "malformed");
  assert.equal((await verifyReceipt({ ...good, record: "[1]" }, keys, expectOf(rec), NOW)).reason, "malformed");
});

test("hz1's PRODUCTION key and a real receipt it signed: verified with OMA_HZ1_RECEIPT_KEYS set to it, refused with the default {}", async () => {
  const P = JSON.parse(readFileSync(new URL("./hz1_prod_receipt.json", import.meta.url), "utf8"));
  const rec = JSON.parse(P.record), now = new Date((rec.issued + 60) * 1000);
  const raw = Buffer.from(P.pub_b64, "base64");
  assert.equal(raw.length, 32);
  assert.equal(createHash("sha256").update(raw).digest("hex").slice(0, 16), P.key_id, "key_id = sha256(raw pub)[:16]");
  assert.equal(canonicalJson(rec), P.record, "canonical bytes");
  assert.equal(rec.expires - rec.issued, 90 * 86400, "90 days");
  const env = JSON.stringify({ "748a0fabf475b93f": "QoWIuWenDf9qNkxUM2XnDKtuJqvvPGZEjDzvmbzJ6J8=" });   // (the production value, docs)
  const keys = await parseReceiptKeys(env);
  assert.equal(keys.size, 1, "a production key, no test switch needed");
  const rc = { record: P.record, sig: P.sig, key_id: P.key_id };
  const ok = await verifyReceipt(rc, keys, expectOf(rec), now);
  assert.equal(ok.ok, true, JSON.stringify(ok));
  assert.deepEqual([ok.record.verdict, ok.record.seq, ok.record.path], ["accepted", 10, "proofs/mo-508253.lean"]);
  assert.equal((await verifyReceipt(rc, await parseReceiptKeys("{}"), expectOf(rec), now)).reason, "unknown_key", "the default {} trusts nothing");
  assert.equal((await verifyReceipt({ ...rc, record: P.record.replace('"attempt":1', '"attempt":2') }, keys, expectOf(rec), now)).reason, "bad_sig");
  assert.equal((await verifyReceipt(rc, keys, expectOf(rec), new Date((rec.expires + 1) * 1000))).reason, "expired");
});

// Prod 19 Dec 2026 (claim c20261219161352381816038, 55 rows of sub_accept): every receipt refused receipt_mismatch. hz1's
// record carries hz1's OWN result counter as "seq" (1712..1719) while the site's receipts were 88023..95018: the record's
// seq equals the site's only by chance. Taken now only when the record was made for the very claim making the call
// (client_batch_id <claim>-r<round>-p<part>, or the accept lane's <claim>-p<part>), with the same path, sha256 and blob.
test("hz1's own seq: the real production receipt is taken for the site's receipt number only through its own claim's batch", async () => {
  const P = JSON.parse(readFileSync(new URL("./hz1_prod_receipt.json", import.meta.url), "utf8"));
  const rec = JSON.parse(P.record), now = new Date((rec.issued + 60) * 1000);
  const keys = await parseReceiptKeys(JSON.stringify({ [P.key_id]: P.pub_b64 }));
  const rc = { record: P.record, sig: P.sig, key_id: P.key_id };
  const claim = "c20261218205120273811953";   // (its client_batch_id: c20261218205120273811953-r1-p1)
  assert.equal(rec.client_batch_id, `${claim}-r1-p1`);
  const site = { seq: 88023, path: rec.path, sha256: rec.sha256 };
  // before: the site's receipt number against hz1's counter, always a mismatch (and still so without the claim)
  assert.equal((await verifyReceipt(rc, keys, site, now)).reason, "receipt_mismatch");
  assert.equal((await verifyReceipt(rc, keys, { ...site, claim: null }, now)).reason, "receipt_mismatch");
  // the claim that made the batch: taken, with or without the blob, and the record is hz1's own (seq 10 kept)
  const ok = await verifyReceipt(rc, keys, { ...site, claim }, now);
  assert.equal(ok.ok, true, JSON.stringify(ok));
  assert.equal(ok.record.seq, 10);
  assert.equal((await verifyReceipt(rc, keys, { ...site, claim, gitBlob: rec.git_blob }, now)).ok, true);
  // another claim (an earlier or later one, a prefix of it, one with more digits): refused
  for (const c of ["c20261218205120273811954", "c2026121820512027381195", "c202612182051202738119530", "c20261218205120273811953-r1"]) {
    assert.equal((await verifyReceipt(rc, keys, { ...site, claim: c }, now)).reason, "receipt_mismatch", c);
  }
  // the same claim but another path, other bytes or another blob: refused
  assert.equal((await verifyReceipt(rc, keys, { ...site, claim, path: "proofs/mo-508254.lean" }, now)).reason, "receipt_mismatch");
  assert.equal((await verifyReceipt(rc, keys, { ...site, claim, sha256: "e".repeat(64) }, now)).reason, "receipt_mismatch");
  assert.equal((await verifyReceipt(rc, keys, { ...site, claim, gitBlob: "f".repeat(40) }, now)).reason, "receipt_mismatch");
  // every other check still comes first: signature, key, expiry
  assert.equal((await verifyReceipt({ ...rc, record: P.record.replace('"attempt":1', '"attempt":2') }, keys, { ...site, claim }, now)).reason, "bad_sig");
  assert.equal((await verifyReceipt(rc, await parseReceiptKeys("{}"), { ...site, claim }, now)).reason, "unknown_key");
  assert.equal((await verifyReceipt(rc, keys, { ...site, claim }, new Date((rec.expires + 1) * 1000))).reason, "expired");
});

test("hz1's own seq: signed here, the client_batch_id forms, a missing or odd one, a non-integer seq", async () => {
  const k = await makeKey();
  const keys = await parseReceiptKeys({ [k.id]: k.pub });
  const claim = "c20261219161352381816038";
  const exp = { seq: 95018, path: "proofs/x.lean", sha256: "d".repeat(64), claim, gitBlob: "b".repeat(40) };
  const v = async (o) => verifyReceipt(await k.sign(base(k, { seq: 1719, ...o })), keys, exp, NOW);
  assert.equal((await v({ client_batch_id: `${claim}-r1-p1` })).ok, true);
  assert.equal((await v({ client_batch_id: `${claim}-r12-p3` })).ok, true);
  assert.equal((await v({ client_batch_id: `${claim}-p1` })).ok, true, "the accept lane's form");
  assert.equal((await verifyReceipt(await k.sign(base(k, { seq: 1719 })), keys, exp, NOW)).reason, "receipt_mismatch", "no client_batch_id");
  for (const cb of [null, 5, "", claim, `${claim}-`, `${claim}-r1`, `${claim}-r1-p`, `${claim}-r1-p1-x`, `${claim}-x1-p1`, `${claim}x-r1-p1`, `x${claim}-r1-p1`]) {
    assert.equal((await v({ client_batch_id: cb })).reason, "receipt_mismatch", String(cb));
  }
  assert.equal((await v({ client_batch_id: `${claim}-r1-p1`, seq: "1719" })).reason, "receipt_mismatch", "a seq that is not an integer");
  assert.equal((await v({ client_batch_id: `${claim}-r1-p1`, seq: null })).reason, "receipt_mismatch", "no seq: refused");
  assert.equal((await v({ client_batch_id: `${claim}-r1-p1`, git_blob: "c".repeat(40) })).reason, "receipt_mismatch", "another blob");
  assert.equal((await v({ client_batch_id: `${claim}-r1-p1`, git_blob: null })).reason, "receipt_mismatch", "no blob while one is expected");
  // the same seq as the site's: taken as before, whatever its batch
  assert.equal((await verifyReceipt(await k.sign(base(k, { seq: 95018 })), keys, exp, NOW)).ok, true);
  // claims that cannot bind: a "-" (ambiguous prefix), too short, not a string
  assert.equal(sameClaimBatch("c2026-12", "c2026-12-r1-p1"), false);
  assert.equal(sameClaimBatch("c2026", "c2026-r1-p1"), false);
  assert.equal(sameClaimBatch(undefined, "undefined-r1-p1"), false);
  assert.equal(sameClaimBatch(claim, `${claim}-r1-p1`), true);
});

// Several checking boxes (docs/checking-boxes.md): each signs with its own key, under its own id; the Worker pins a set.
test("several checking boxes: a receipt is taken only under the key its own id names, from the pinned set", async () => {
  const A = await makeKey(), B = await makeKey(), C = await makeKey();
  const onlyA = await parseReceiptKeys(JSON.stringify({ [A.id]: A.pub }));
  const both = await parseReceiptKeys(JSON.stringify({ [A.id]: A.pub, [B.id]: B.pub }));
  const recA = base(A), recB = base(B), rcA = await A.sign(recA), rcB = await B.sign(recB);
  assert.equal((await verifyReceipt(rcA, onlyA, expectOf(recA), NOW)).ok, true, "A's receipt with {A}");
  assert.equal((await verifyReceipt(rcB, onlyA, expectOf(recB), NOW)).reason, "unknown_key", "B's receipt with {A}");
  assert.equal((await verifyReceipt(rcA, both, expectOf(recA), NOW)).ok, true, "A's receipt with {A, B}");
  assert.equal((await verifyReceipt(rcB, both, expectOf(recB), NOW)).ok, true, "B's receipt with {A, B}");
  assert.equal((await verifyReceipt(await C.sign(base(C)), both, expectOf(recA), NOW)).reason, "unknown_key", "C's receipt with {A, B}");
  // B's key signing a record that names A, under A's id: a wrong signature under a known key id
  assert.equal((await verifyReceipt(await B.sign(recA, { keyId: A.id }), both, expectOf(recA), NOW)).reason, "bad_sig");
  // B's receipt relabelled A's (its record still names B): refused before the signature
  assert.equal((await verifyReceipt({ ...rcB, key_id: A.id }, both, expectOf(recB), NOW)).reason, "key_mismatch");
  // exact ids only
  for (const kid of [A.id.slice(0, 15), A.id.toUpperCase(), `${A.id} `]) {
    assert.equal((await verifyReceipt({ ...rcA, key_id: kid }, both, expectOf(recA), NOW)).ok, false, kid);
  }
  // B's id pinned to A's key (or the reverse): left out, so B's receipt is unknown_key
  const swapped = await parseReceiptKeys(JSON.stringify({ [A.id]: A.pub, [B.id]: A.pub }));
  assert.deepEqual([...swapped.keys()], [A.id]);
  assert.equal((await verifyReceipt(rcB, swapped, expectOf(recB), NOW)).reason, "unknown_key");
});

test("the Worker's OMA_HZ1_RECEIPT_KEYS (cloudflare.config.ts) is the committed list tools/receipt_keys.json, hz1's key in it", async () => {
  const list = JSON.parse(readFileSync(new URL("../tools/receipt_keys.json", import.meta.url), "utf8"));
  const cfg = readFileSync(new URL("../cloudflare.config.ts", import.meta.url), "utf8");
  const m = cfg.match(/OMA_HZ1_RECEIPT_KEYS: bindings\.text\('([^']*)'\)/);
  assert.ok(m, "OMA_HZ1_RECEIPT_KEYS declared in cloudflare.config.ts");
  assert.deepEqual(JSON.parse(m[1]), list, "the Worker pins exactly the committed list (add or remove a box's key in both)");
  const keys = await parseReceiptKeys(JSON.stringify(list));
  assert.deepEqual([...keys.keys()].sort(), Object.keys(list).sort(), "every listed key is a usable production key");
  const P = JSON.parse(readFileSync(new URL("./hz1_prod_receipt.json", import.meta.url), "utf8"));
  const rec = JSON.parse(P.record);
  const ok = await verifyReceipt({ record: P.record, sig: P.sig, key_id: P.key_id }, keys, expectOf(rec), new Date((rec.issued + 60) * 1000));
  assert.equal(ok.ok, true, JSON.stringify(ok));
});
