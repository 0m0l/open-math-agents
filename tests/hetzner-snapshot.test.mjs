import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { gunzipSync } from "node:zlib";
import { receiptLine } from "../lib/submitcore.ts";
import { digest, open, set } from "../tools/hetzner/store.mjs";
import { publishSnapshot } from "../tools/hetzner/snapshot.mjs";

const secret = "PRIVATE-NOT-PUBLIC", path = "proofs/a.lean";
const text = "\uFEFFtheorem π := \"∀\n\"\r\n";
async function fixture(t) {
  const parent = mkdtempSync(join(tmpdir(), "oma-archive-"));
  const file = join(parent, "private.sqlite"), target = join(parent, "snapshots");
  const { db } = await open(file, true);
  t.after(() => { db.close(); rmSync(parent, { recursive: true, force: true }); });
  const dir = join(target, "public");
  set(db, "base", "a".repeat(40));
  set(db, "activated", "1");
  set(db, "private", secret);
  const add = db.prepare("INSERT OR IGNORE INTO sub_blobs(sha256,git_blob,size,content,store) VALUES(?,?,?,?,'d1')");
  const receipt = db.prepare("INSERT INTO sub_receipts VALUES(?,?,?,?,?,?,?,?,?,?)");
  const queue = db.prepare("INSERT INTO sub_queue(seq,submission,state,updated_at,reason) VALUES(?,?,?,?,?)");
  const catalogue = db.prepare("INSERT INTO hz_catalogue(path,generation,seq,sha256) VALUES(?,?,?,?)");
  let generation = 0, seq = 0, head = "0".repeat(64);
  function insert(content, state, name = path) {
    const size = Buffer.byteLength(content), sha256 = digest(content);
    const gitBlob = createHash("sha1").update("blob " + size + "\0").update(content).digest("hex");
    add.run(sha256, gitBlob, size, content);
    if (!state) return catalogue.run(name, 0, null, sha256);
    const receivedAt = "2026-01-01T00:00:00.000Z", submission = "d".repeat(24), sigDigest = digest(secret);
    const r = { seq: ++seq, receivedAt, handle: "sam", path: name, gitBlob, sha256, submission, sigDigest, prevHash: head };
    head = digest(receiptLine(r));
    receipt.run(seq, receivedAt, "sam", name, gitBlob, sha256, submission, sigDigest, r.prevHash, head);
    queue.run(seq, submission, state, receivedAt, secret);
    if (state === "accepted") catalogue.run(name, ++generation, seq, sha256);
  }
  function object({ sha256, bytes }, ext) {
    const data = readFileSync(join(dir, sha256 + ext));
    assert.equal(digest(data), sha256);
    assert.equal(data.length, bytes);
    return data;
  }
  const lines = info => gunzipSync(object(info, ".ndjson.gz")).toString().trimEnd().split("\n").map(JSON.parse);
  const latest = () => JSON.parse(readFileSync(join(dir, "latest.json")));
  const manifest = pointer => JSON.parse(object(pointer, ".json"));
  return { db, dir, file, insert, lines, latest, manifest, publish: () => publishSnapshot(file, target) };
}

test("immutable, hash-verified pages include public receipt lines but only catalogue file bodies", async t => {
  const { db, dir, insert, lines, latest, manifest, publish } = await fixture(t);
  insert(text);
  insert(secret, "claimed");
  insert(secret, "rejected");
  insert("shorter", "accepted");
  const first = publish();
  assert.deepEqual(latest(), first);
  const m = manifest(first);
  assert.equal(first.generation, 1);
  assert.equal(m.head.seq, 3);
  assert.deepEqual(m.head, first.head);
  const entries = lines(m.catalogue[0].entries), files = lines(m.catalogue[0].files);
  assert.deepEqual(entries.map(row => [row.path, row.generation, row.seq]), [[path, 0, null], [path, 1, 3]]);
  assert.deepEqual(files, [{ id: 1, content: text }, { id: 2, content: "shorter" }]);
  assert.deepEqual(entries.map(row => row.sha256), files.map(f => digest(f.content)));
  let prev = "0".repeat(64);
  for (const r of lines(m.receipts[0])) {
    assert.deepEqual(Object.keys(r).sort(), ["entryHash", "line", "seq"]);
    assert.equal(r.line.split(" ").at(-1), prev);
    prev = digest(r.line);
    assert.equal(prev, r.entryHash);
  }
  assert.equal(prev, m.head.hash);
  for (const name of readdirSync(dir)) {
    assert.match(name, /^(latest\.json|[a-f0-9]{64}\.(json|ndjson\.gz))$/);
    const bytes = readFileSync(join(dir, name));
    assert.equal((name.endsWith(".gz") ? gunzipSync(bytes) : bytes).includes(secret), false);
  }
  assert.deepEqual(publish(), first);
  // A concurrent writer and its incomplete transaction cannot affect the cut.
  db.exec("BEGIN IMMEDIATE");
  insert("new version", "accepted");
  assert.deepEqual(publish(), first);
  db.exec("COMMIT");
  const next = publish();
  assert.equal(next.generation, 2);
  assert.equal(next.head.seq, 4);
  assert.deepEqual(manifest(first), m);
  assert.deepEqual(lines(m.catalogue[0].files), files);
});

test("bounded pages resume by key and reuse immutable full shards", async t => {
  const { db, insert, lines, manifest, publish } = await fixture(t);
  db.exec("BEGIN");
  for (let i=0; i<1025; i++) {
    insert(text, null, "proofs/" + i + ".lean");
    insert(secret, "rejected");
  }
  db.exec("COMMIT");
  const first = manifest(publish());
  for (const kind of ["receipts","catalogue"]) {
    assert.deepEqual(first[kind].map(p => [p.first,p.last]), [[1,1024],[1025,1025]]);
    const key = kind === "receipts" ? "seq" : "id";
    const ids = first[kind].flatMap(p => lines(p.entries ?? p).map(r => r[key]));
    assert.deepEqual(ids, Array.from({ length: 1025 }, (_, i) => i+1));
  }
  insert(text, "accepted");
  const next = manifest(publish());
  assert.deepEqual(next.catalogue[0], first.catalogue[0]);
  assert.deepEqual(next.receipts[0], first.receipts[0]);
});

test("large Lean files split by byte budget before the metadata row limit", async t => {
  const { insert, lines, manifest, publish } = await fixture(t);
  const content = "π".repeat(900_000);
  for (let i=0; i<5; i++) insert(content, null, "proofs/" + i + ".lean");
  const { catalogue } = manifest(publish());
  assert.deepEqual(catalogue.map(p => [p.first,p.last]), [[1,4],[5,5]]);
  assert.equal(lines(catalogue[1].files)[0].content, content);
});

test("an empty chain works, an incomplete migration or bad source cannot replace the last archive", async t => {
  const { db, insert, latest, publish } = await fixture(t);
  insert(text);
  set(db, "loading", "busy");
  assert.throws(publish, /snapshot_not_ready/);
  db.exec("DELETE FROM hz_settings WHERE k='loading'");
  const zero = publish();
  assert.equal(zero.head.seq, 0);
  insert("body", "accepted");
  db.exec("UPDATE sub_queue SET state='claimed'");
  assert.throws(publish, /invalid_catalogue/);
  db.exec("UPDATE sub_queue SET state='accepted'; UPDATE sub_receipts SET prev_hash='bad'");
  assert.throws(publish, /invalid_chain/);
  db.prepare("UPDATE sub_receipts SET prev_hash=?").run("0".repeat(64));
  db.exec("UPDATE sub_blobs SET content='oops' WHERE content='body'");
  assert.throws(publish, /invalid_body/);
  assert.deepEqual(latest(), zero);
});

test("refuse a stale database and never overwrite a damaged immutable object", async t => {
  const { db, dir, insert, latest, manifest, publish } = await fixture(t);
  insert(text);
  insert(secret, "rejected");
  const first = publish(), old = manifest(first).catalogue[0].files;
  writeFileSync(join(dir, old.sha256 + ".ndjson.gz"), "corrupt");
  assert.throws(publish, /corrupt_snapshot_object/);
  db.exec("DELETE FROM sub_receipts");
  assert.throws(publish, /snapshot_would_fork/);
  assert.deepEqual(latest(), first);
});
