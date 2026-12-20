// Private recovery copies. A live WAL database must be copied through SQLite.
// Only a fresh path may receive a restore. See docs/hetzner-backup.md.
import { createHash } from "node:crypto";
import { closeSync, createReadStream, createWriteStream, fsyncSync, linkSync, lstatSync,
  mkdtempSync, openSync, rmSync } from "node:fs";
import { dirname, join } from "node:path";
import { backup, DatabaseSync } from "node:sqlite";
import { pipeline } from "node:stream/promises";
import { pathToFileURL } from "node:url";
import { createGunzip, createGzip } from "node:zlib";
import { inspectArchive } from "./provenance.mjs";
import { checkChain, checkedBody } from "./history.mjs";
import { transaction } from "./sqlite.mjs";
import { audit, importingPRs, requireThat, set, setting } from "./store.mjs";

async function sha256(path) {
  const hash = createHash("sha256");
  for await (const chunk of createReadStream(path)) hash.update(chunk);
  return hash.digest("hex");
}

function sync(path) {
  const fd = openSync(path, "r");
  try { fsyncSync(fd); } finally { closeSync(fd); }
}

async function publish(output, build) {
  const check = () => {
    for (const suffix of ["", "-wal", "-shm", "-journal"]) {
      requireThat(!lstatSync(output + suffix, { throwIfNoEntry: false }), "destination_in_use");
    }
  };
  check();
  const dir = dirname(output), stage = mkdtempSync(join(dir, ".hz-backup-"));
  try {
    const { file, record } = await build(stage);
    sync(file);
    check();
    linkSync(file, output);
    sync(dir);
    return record;
  } finally { rmSync(stage, { recursive: true, force: true }); }
}

function inspect(file) {
  const db = new DatabaseSync(file, { readOnly: true });
  try {
    db.exec("PRAGMA trusted_schema=OFF; PRAGMA query_only=ON; BEGIN");
    requireThat(db.prepare("PRAGMA main.integrity_check").get().integrity_check === "ok" &&
      !db.prepare("PRAGMA main.foreign_key_check").get(), "invalid_database");
    const head = checkChain(db);
    inspectArchive(db);
    for (const row of db.prepare("SELECT sha256,size,git_blob,store,CAST(content AS BLOB) AS bytes FROM sub_blobs").iterate()) {
      requireThat(row.store === "d1", "external_body");
      checkedBody(row);
    }
    requireThat(!db.prepare(`SELECT 1 FROM main.sub_receipts r LEFT JOIN main.sub_blobs b USING(sha256)
      LEFT JOIN main.sub_submissions s ON s.id=r.submission
      WHERE s.id IS NULL OR b.git_blob IS NOT r.git_blob LIMIT 1`).get(), "incomplete_receipt");
    requireThat(setting(db, "intake") === "paused" && setting(db, "pool") === "paused" &&
      !db.prepare("SELECT 1 FROM hz_attempts WHERE result IS NULL").get(), "unsafe_restore");
    const pending = importingPRs(db)
      ? { resumePR: { sha256: setting(db, "loading"), rows: Number(setting(db, "loading_rows")) } } : {};
    return { head, migration: JSON.parse(setting(db, "history")), pending };
  } finally { db.close(); }
}

function suspend(file) {
  const db = new DatabaseSync(file);
  try {
    // All committed changes, including the pause, must reside in the one file.
    db.exec("PRAGMA trusted_schema=OFF; PRAGMA synchronous=FULL");
    requireThat(db.prepare("PRAGMA journal_mode=DELETE").get().journal_mode === "delete", "journal_in_use");
    transaction(db, () => {
      requireThat(setting(db, "promoted") && !setting(db, "handoff") &&
        (!setting(db, "loading") || importingPRs(db)), "handoff_incomplete");
      set(db, "intake", "paused");
      set(db, "pool", "paused");
      // A late answer from a pre-failure worker cannot settle restored work.
      db.exec(`UPDATE hz_attempts SET result='expired' WHERE result IS NULL;
        UPDATE hz_pending SET ready=0 WHERE seq IN (SELECT seq FROM sub_queue WHERE state='claimed');
        UPDATE sub_queue SET state='queued',claim=NULL,claim_until=NULL WHERE state='claimed';
        DELETE FROM sub_reserve WHERE state='held';
        DELETE FROM sub_reserve_hours;
        INSERT INTO sub_reserve_hours(hour,bytes)
          SELECT substr(at,1,13),sum(bytes) FROM sub_reserve GROUP BY 1;`);
      audit(db, "backup_paused", {});
    });
  } finally { db.close(); }
}

export function createBackup(source, output) {
  return publish(output, async dir => {
    const copy = join(dir, "snapshot.sqlite"), file = join(dir, "archive");
    const db = new DatabaseSync(source, { readOnly: true });
    try {
      db.exec("PRAGMA busy_timeout=5000; PRAGMA query_only=ON; BEGIN");
      // Pin the read snapshot so concurrent commits don't restart a large copy.
      requireThat(setting(db, "promoted"), "handoff_incomplete");
      await backup(db, copy, { rate: 256 });
    } finally { db.close(); }
    suspend(copy);
    const { head, pending } = inspect(copy);
    const gzip = createGzip({ level: 1 }), hash = createHash("sha256");
    gzip.on("data", chunk => hash.update(chunk));
    await pipeline(createReadStream(copy), gzip, createWriteStream(file, { flags: "wx", mode: 0o600 }));
    return { file, record: { sha256: hash.digest("hex"), ...head, ...pending } };
  });
}

export function restoreBackup(source, output, checksum, seq, hash) {
  return publish(output, async dir => {
    requireThat(lstatSync(source).isFile() && /^[a-f0-9]{64}$/.test(checksum) &&
      await sha256(source) === checksum, "archive_mismatch");
    const file = join(dir, "restore.sqlite"), actual = createHash("sha256");
    const stream = createReadStream(source);
    stream.on("data", chunk => actual.update(chunk));
    await pipeline(stream, createGunzip(), createWriteStream(file, { flags: "wx", mode: 0o600 }));
    requireThat(actual.digest("hex") === checksum, "archive_changed");
    const { head, migration, pending } = inspect(file);
    requireThat(head.seq === seq && head.hash === hash, "checkpoint_mismatch");
    return { file, record: { ...head, intake: "paused", pool: "paused", migration, ...pending } };
  });
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  process.umask(0o077);
  const [action, source, output, ...args] = process.argv.slice(2);
  if (action === "create" && output && !args.length) console.log(JSON.stringify(await createBackup(source, output)));
  else if (action === "restore" && args.length === 3 && /^\d+$/.test(args[1]))
    console.log(JSON.stringify(await restoreBackup(source, output, args[0], Number(args[1]), args[2])));
  else throw Error("usage: backup.mjs create DB ARCHIVE | restore ARCHIVE NEW_DB SHA256 SEQ HASH");
}
