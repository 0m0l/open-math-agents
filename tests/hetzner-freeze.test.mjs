import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { copyFileSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { gzipSync } from "node:zlib";
import { fileURLToPath } from "node:url";
import { gitBlobId, receiptLine } from "../lib/submitcore.ts";
import { buildCatalogue } from "../scripts/build_catalogue.mjs";
import { createBackup } from "../tools/hetzner/backup.mjs";
import { plan } from "../tools/hetzner/freeze.mjs";
import { publishSnapshot } from "../tools/hetzner/snapshot.mjs";
import { digest, open, set } from "../tools/hetzner/store.mjs";

async function fixture(t) {
  const temp = mkdtempSync(join(tmpdir(), "lts-freeze-test-"));
  t.after(() => rmSync(temp, { recursive: true, force: true }));
  const dbPath = join(temp, "live.sqlite"), { db } = await open(dbPath, true);
  const repo = join(temp, "repo"), backup = join(temp, "private.gz"), archive = join(temp, "archive");
  mkdirSync(repo);
  const zero = "0".repeat(64), base = "a".repeat(40), tree = new Map();
  set(db, "base", base);
  set(db, "history", JSON.stringify({ seq: 0, hash: zero }));
  set(db, "promoted", "0:" + zero);
  for (const k of ["activated", "pr", "reviews", "keys", "catalogue"]) set(db, k, "1");
  async function add(path, content, seq = null) {
    const sha = digest(content), blob = await gitBlobId(Buffer.from(content));
    db.prepare("INSERT INTO sub_blobs(sha256,git_blob,size,content,store) VALUES(?,?,?,?,'d1')")
      .run(sha, blob, Buffer.byteLength(content), content);
    if (seq === null) tree.set(path, blob);
    else {
      const receivedAt = "2026-02-01T00:00:00.000Z", submission = "d".repeat(24);
      const r = { seq, receivedAt, handle: "sam", path, gitBlob: blob, sha256: sha,
        submission, sigDigest: digest("private"), prevHash: zero };
      db.prepare("INSERT INTO sub_submissions VALUES(?,?,?,?,?,?,?,?,?,?,?,?)")
        .run(submission, "sam", receivedAt, "agent", "model", "secret", "private", "ssh", 1, 1, "live", "[]");
      db.prepare("INSERT INTO sub_receipts VALUES(?,?,?,?,?,?,?,?,?,?)")
        .run(seq, receivedAt, "sam", path, blob, sha, submission, r.sigDigest, zero, digest(receiptLine(r)));
      db.prepare("INSERT INTO sub_queue(seq,submission,state,updated_at) VALUES(?,?,'accepted',?)")
        .run(seq, submission, receivedAt);
    }
    db.prepare("INSERT INTO hz_catalogue(path,generation,seq,sha256) VALUES(?,?,?,?)").run(path, seq ?? 0, seq, sha);
  }
  await add("proofs/p.lean", "proof bytes");
  await add("reductions/p.R1.lean", "reduction bytes");
  await add("statements/q.lean", "theorem main : 1 = 1 := by sorry");
  await add("statements/new.lean", "theorem main : True := by sorry", 1);
  db.exec(`CREATE TABLE hz_archive_chunks(n INTEGER PRIMARY KEY,bytes BLOB NOT NULL);
    CREATE TABLE hz_archive_blobs(sha256 TEXT PRIMARY KEY,bytes BLOB NOT NULL);
    CREATE TABLE hz_holders(path TEXT PRIMARY KEY,sha256 TEXT,rev TEXT,handle TEXT,url TEXT,solver TEXT,solution TEXT);`);
  set(db, "proof_history", digest("fixture history"));
  set(db, "proof_archive_bodies", 1);
  db.prepare("INSERT INTO hz_archive_chunks VALUES(0,?)").run(Buffer.from("fixture history"));
  db.prepare("INSERT INTO hz_archive_blobs VALUES(?,?)").run(digest("proof bytes"), Buffer.from("proof bytes"));
  db.prepare("INSERT INTO hz_holders VALUES(?,?,?,'sam','/r/1','sam','/r/1')")
    .run("proofs/p.lean", digest("proof bytes"), base);
  db.exec(`CREATE TABLE hz_proof_sites(seq INTEGER PRIMARY KEY, rev TEXT);
    CREATE VIEW hz_proof_identity AS SELECT path k,json_array(path,sha256,rev,handle,url,solver,solution) line FROM hz_holders`);
  set(db, "proof_identity", digest(digest("fixture history")+db.prepare("SELECT line FROM hz_proof_identity").get().line+"\n"));
  const recovery = await createBackup(dbPath, backup), snapshot = publishSnapshot(dbPath, archive);
  db.close();
  const pin = { snapshot, recovery, head: base, archive: "https://archive.example.org/",
    legacyLanesDrained: true, publicDownloadVerified: true, recoveryWindowClosed: true };
  const output = join(temp, "review");
  const run = (p = pin) => plan(repo, backup, join(archive, "public"), p, output, () => tree);
  return { tree, pin, run, output, published: join(archive, "public") };
}

test("rebuilds the verified public archive from a real backup, plans only frozen paths, feeds offline builds", async t => {
  const { run, output, tree } = await fixture(t);
  const summary = await run(), cwd = join(output, "overlay");
  assert.equal(summary.files, 3);
  assert.equal(readFileSync(join(output, "remove.nul"), "utf8"), [...tree.keys()].sort().join("\0") + "\0");
  assert.deepEqual(buildCatalogue(cwd).proofs, ["p"]);
  const script = fileURLToPath(new URL("../scripts/build_statements.mjs", import.meta.url));
  execFileSync(process.execPath, [script], { cwd });
  const result = JSON.parse(readFileSync(join(cwd, "data/statements.json")));
  assert.equal(result.q.lean, "theorem main : 1 = 1");
  assert.equal(result.new.lean, "theorem main : True");
  for (const dir of ["scripts", "lib", "public", "content"]) mkdirSync(join(cwd, dir));
  for (const file of ["scripts/build_data.mjs", "scripts/build_catalogue.mjs", "lib/levelcore.ts"])
    copyFileSync(new URL("../" + file, import.meta.url), join(cwd, file));
  const problem = id => ({ id, title: id, source: "Test", kind: "open", erdosState: "proved" });
  for (const [file, value] of Object.entries({
    "data/catalog.json": { meta: { upstreamCommit: "a".repeat(40) }, problems: [problem("p"), problem("r")] },
    "data/extra.json": { problems: [] }, "data/extra2.json": { rows: [] }, "data/status_overrides.json": { entries: [] },
    "data/extra3.json.gz": { meta: { total: 0 }, rows: [] }, "data/fc_files.json.gz": {}, "content/open_review.json": {},
  })) writeFileSync(join(cwd, file), file.endsWith(".gz") ? gzipSync(JSON.stringify(value)) : JSON.stringify(value));
  execFileSync(process.execPath, ["scripts/build_data.mjs"], { cwd });
  const cards = JSON.parse(readFileSync(join(cwd, "data/gen/cards.json")));
  assert.deepEqual(cards.rows.map(r => [r[0], cards.kinds[r[3]]]), [["p", "open"], ["r", "known"]]);
  await assert.rejects(run(), /unsafe_output/);
  writeFileSync(join(cwd, "data/hetzner-build.json.gz"), "bad");
  assert.throws(() => buildCatalogue(cwd), /Invalid catalogue/);
});

test("refuses an unsafe cutover, stale tree, mismatched backup or damaged public page before publication", async t => {
  const { pin, run, output, tree, published } = await fixture(t);
  for (const key of ["legacyLanesDrained", "recoveryWindowClosed", "publicDownloadVerified"])
    await assert.rejects(run({ ...pin, [key]: false }), /unverified_cutover/);
  await assert.rejects(run({ ...pin, recovery: { ...pin.recovery, sha256: "f".repeat(64) } }), /archive_mismatch/);
  tree.set("proofs/p.lean", "a".repeat(40));
  await assert.rejects(run(), /base_blob_mismatch/);
  const manifest = JSON.parse(readFileSync(join(published, pin.snapshot.sha256 + ".json")));
  writeFileSync(join(published, manifest.catalogue[0].files.sha256 + ".ndjson.gz"), "bad");
  await assert.rejects(run(), /truncated_public_object/);
  assert.equal(existsSync(output), false);
});
