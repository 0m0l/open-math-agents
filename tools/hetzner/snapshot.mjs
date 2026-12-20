/** Daily public export. Run as a separate read-only process. See docs/hetzner-snapshot.md. */
import { createHash } from "node:crypto";
import { closeSync, fsyncSync, linkSync, lstatSync, mkdirSync, mkdtempSync, openSync, readFileSync,
  realpathSync, renameSync, rmSync, unlinkSync, writeFileSync } from "node:fs";
import { join, sep } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { pathToFileURL } from "node:url";
import { gzipSync } from "node:zlib";
import { LIMITS, PATH_RE, receiptLine } from "../../lib/submitcore.ts";
import { toReceipt } from "../../lib/submitstore.ts";
import { digest, generation, requireThat, setting } from "./store.mjs";

const FORMAT = "lts-snapshot-v1", ZERO = "0".repeat(64), ROWS = 1024;
const json = value => JSON.stringify(value) + "\n";

// The catalogue, receipt chain and accepted bytes are append-only after activation.
// Capture both bounds together. A long SQLite read transaction during compression
// would prevent checkpointing the coordinator's WAL.
function cut(db) {
  db.exec("BEGIN");
  try {
    const base = setting(db, "base");
    requireThat(setting(db, "activated") === "1" && !setting(db, "loading") && !setting(db, "handoff")
      && /^[a-f0-9]{40}$/.test(base), "snapshot_not_ready");
    const head = db.prepare("SELECT seq,entry_hash AS hash FROM sub_receipts ORDER BY seq DESC LIMIT 1").get()
      ?? { seq: 0, hash: ZERO };
    const last = db.prepare("SELECT max(id) AS id FROM hz_catalogue").get().id;
    requireThat(last > 0, "missing_catalogue");
    return { base, head: { ...head }, last, generation: generation(db) };
  } finally { db.exec("ROLLBACK"); }
}

function receipts(db, head, pack) {
  const page = db.prepare(`SELECT seq,received_at,handle,path,git_blob,sha256,submission,sig_digest,prev_hash,entry_hash
    FROM sub_receipts WHERE seq>? AND seq<=? ORDER BY seq LIMIT ?`);
  let seq = 0, hash = ZERO;
  const pages = [];
  while (seq < head.seq) {
    const first = seq + 1, lines = [];
    for (const row of page.all(seq, head.seq, ROWS)) {
      const r = toReceipt(row), line = receiptLine(r);
      requireThat(r.seq === seq + 1 && r.prevHash === hash && digest(line) === r.entryHash, "invalid_chain");
      seq = r.seq;
      hash = r.entryHash;
      lines.push(json({ seq, entryHash: hash, line }));
    }
    requireThat(lines.length, "missing_receipts");
    pages.push({ first, last: seq, ...pack(lines) });
  }
  requireThat(seq === head.seq && hash === head.hash, "head_changed");
  return pages;
}

function catalogue(db, bound, pack) {
  // Fetch only metadata in pages. Fetch one verified body at a time by its
  // primary key. Never scan sub_blobs to enumerate publishable files.
  const page = db.prepare(`SELECT c.id,c.path,c.generation,c.seq,c.sha256,r.git_blob AS expected,q.state
    FROM hz_catalogue c LEFT JOIN sub_receipts r ON r.seq=c.seq AND r.path=c.path AND r.sha256=c.sha256
    LEFT JOIN sub_queue q ON q.seq=c.seq WHERE c.id>? AND c.id<=? ORDER BY c.id LIMIT ?`);
  const body = db.prepare(`SELECT CAST(content AS BLOB) AS bytes,git_blob AS gitBlob,size FROM sub_blobs
    WHERE sha256=? AND store='d1' AND size BETWEEN 0 AND ?`);
  const decoder = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
  const pages = [];
  let cursor = 0, gen = 0, entries = [], files = [], size = 0;
  function flush() {
    pages.push({ first: cursor - entries.length + 1, last: cursor, entries: pack(entries), files: pack(files) });
    entries = []; files = []; size = 0;
  }
  while (cursor < bound.last) {
    const rows = page.all(cursor, bound.last, ROWS);
    requireThat(rows.length, "missing_catalogue");
    for (const { id, path, generation, seq, sha256, expected, state } of rows) {
      requireThat(id === cursor + 1 && PATH_RE.test(path) && (generation === 0
        ? gen === 0 && seq === null
        : generation === gen + 1 && seq > 0 && seq <= bound.head.seq && state === "accepted" && expected),
        "invalid_catalogue");
      const b = body.get(sha256, LIMITS.fileBytes);
      requireThat(b && b.bytes.length === b.size && digest(b.bytes) === sha256 &&
        (seq === null || b.gitBlob === expected) &&
        createHash("sha1").update("blob " + b.size + "\0").update(b.bytes).digest("hex") === b.gitBlob, "invalid_body");
      const file = json({ id, content: decoder.decode(b.bytes) });
      const length = Buffer.byteLength(file);
      if (entries.length && (entries.length >= ROWS || size + length > 8 * 1024 * 1024)) flush();
      entries.push(json({ id, path, generation, seq, sha256, gitBlob: b.gitBlob, size: b.size }));
      files.push(file);
      size += length;
      cursor = id;
      gen = generation;
    }
  }
  if (entries.length) flush();
  requireThat(gen === bound.generation, "generation_changed");
  return pages;
}

function syncDirectory(path) {
  const fd = openSync(path, "r");
  try { fsyncSync(fd); } finally { closeSync(fd); }
}

export function publishSnapshot(database, directory) {
  const root = join(directory, "public"), latest = join(root, "latest.json");
  mkdirSync(root, { recursive: true });
  requireThat(lstatSync(root).isDirectory() && !realpathSync(database).startsWith(realpathSync(root) + sep),
    "unsafe_snapshot_directory");
  const db = new DatabaseSync(database, { readOnly: true });
  let staging;
  try {
    db.exec("PRAGMA busy_timeout=5000; PRAGMA query_only=ON; PRAGMA trusted_schema=OFF");
    const bound = cut(db);
    if (lstatSync(latest, { throwIfNoEntry: false })) {
      const old = JSON.parse(readFileSync(latest, "utf8"));
      requireThat(old.format === FORMAT && old.base === bound.base && old.generation <= bound.generation &&
        old.head.seq <= bound.head.seq && old.head.hash === (old.head.seq === 0 ? ZERO :
          db.prepare("SELECT entry_hash FROM sub_receipts WHERE seq=?").get(old.head.seq)?.entry_hash), "snapshot_would_fork");
    }
    staging = mkdtempSync(join(directory, ".snapshot-"));
    const tmp = join(staging, "object");
    const write = data => writeFileSync(tmp, data, { flag: "wx", mode: 0o644, flush: true });
    function immutable(data, extension) {
      const sha256 = digest(data), target = join(root, sha256 + extension);
      const old = lstatSync(target, { throwIfNoEntry: false });
      if (old) {
        requireThat(old.isFile() && old.size === data.length && digest(readFileSync(target)) === sha256,
          "corrupt_snapshot_object");
      } else {
        write(data);
        linkSync(tmp, target);
        unlinkSync(tmp);
      }
      return { sha256, bytes: data.length };
    }
    const pack = lines => immutable(gzipSync(lines.join("")), ".ndjson.gz");
    const { base, generation, head } = bound;
    const label = { format: FORMAT, base, generation, head };
    const manifest = { ...label, receipts: receipts(db, head, pack), catalogue: catalogue(db, bound, pack) };
    const pointer = { ...label, ...immutable(Buffer.from(json(manifest)), ".json") };
    // Persist all immutable objects before the only mutable name changes.
    syncDirectory(root);
    write(json(pointer));
    renameSync(tmp, latest);
    syncDirectory(root);
    return pointer;
  } finally {
    db.close();
    if (staging) rmSync(staging, { recursive: true, force: true });
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  requireThat(process.argv.length === 4, "usage: snapshot.mjs DATABASE DIRECTORY");
  console.log(JSON.stringify(publishSnapshot(process.argv[2], process.argv[3])));
}
