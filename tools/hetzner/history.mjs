// Offline cutover only. Keep the staging database private and the old writer
// authoritative until the final checkpoint has been independently confirmed.
import { createHash } from "node:crypto";
import { closeSync, constants, fstatSync, openSync, readFileSync, realpathSync, statSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { LIMITS, RESERVE_STALE_MS, keyType, parseManifest, parseSshSig, receiptLine, verifySshSig } from "../../lib/submitcore.ts";
import { toReceipt } from "../../lib/receiptstore.ts";
import { audit, digest, requireThat, set, setting } from "./store.mjs";
import { transaction } from "./sqlite.mjs";

const EMPTY = { seq: 0, hash: "0".repeat(64) };

// Only these immutable columns cross both the full and incremental import boundaries.
export const immutableFields = Object.freeze({
  sub_receipts: "seq,received_at,handle,path,git_blob,sha256,submission,sig_digest,prev_hash,entry_hash",
  sub_submissions: "id,handle,received_at,agent,model,manifest,signature,key_type,files,accepted,state,rejected",
  sub_nonces: "handle,nonce",
});

function externalBody(directory, hash, size) {
  const fd = openSync(join(directory, hash), constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  try {
    const stat = fstatSync(fd);
    requireThat(stat.isFile() && stat.size === size, "bad_external_body");
    return readFileSync(fd);
  } finally { closeSync(fd); }
}

export function attachLegacy(db, sourcePath) {
  const local = db.prepare("SELECT file FROM pragma_database_list WHERE name='main'").get().file;
  const path = realpathSync(sourcePath);
  const a = statSync(path), b = local && statSync(local);
  requireThat(a.isFile() && (!b || a.dev !== b.dev || a.ino !== b.ino), "invalid_history_source");
  const url = pathToFileURL(path);
  url.searchParams.set("mode", "ro");
  db.prepare("ATTACH DATABASE ? AS legacy").run(url.href);
}

// Hash the exact bytes, including any UTF-8 BOM. The Git object and the
// receipt digest must identify the same file at every trust boundary.
export function validBody(bytes, size, sha256, gitBlob) {
  return size <= LIMITS.fileBytes && bytes.length === size && digest(bytes) === sha256 &&
    createHash("sha1").update(`blob ${size}\0`).update(bytes).digest("hex") === gitBlob;
}

export function checkedBody({ sha256, git_blob, size, store, bytes: inlineBytes }, directory, inline) {
  requireThat(/^[a-f0-9]{64}$/.test(sha256) && ["hf", "d1"].includes(store) &&
    Number.isInteger(size) && size >= 0 && size <= LIMITS.fileBytes, "bad_body_metadata");
  const bytes = store === "d1" ? Buffer.from(inlineBytes ?? inline.get(sha256).bytes) : externalBody(directory, sha256, size);
  const text = bytes.toString("utf8");
  requireThat(!text.includes("\0") && bytes.equals(Buffer.from(text)) && validBody(bytes, size, sha256, git_blob), "bad_body");
  return text;
}

// Commit bounded groups of immutable objects. A failed transfer can be resumed
// without exposing any receipts or moving the chain checkpoint.
function hydrate(db, directory) {
  const page = db.prepare(`SELECT b.sha256,b.git_blob,b.size,b.store FROM legacy.sub_blobs b
    WHERE b.sha256>? AND NOT EXISTS (SELECT 1 FROM main.sub_blobs t WHERE t.sha256=b.sha256)
    ORDER BY b.sha256 LIMIT 128`);
  const inline = db.prepare("SELECT CAST(content AS BLOB) AS bytes FROM legacy.sub_blobs WHERE sha256=?");
  const save = db.prepare("INSERT INTO main.sub_blobs(sha256,git_blob,size,content,store) VALUES(?,?,?,?,'d1')");
  let cursor = "";
  for (;;) {
    const rows = page.all(cursor);
    if (!rows.length) break;
    transaction(db, () => {
      for (const row of rows) {
        save.run(row.sha256, row.git_blob, row.size, checkedBody(row, directory, inline));
        cursor = row.sha256;
      }
    });
  }
}

function ensureEmpty(db, sql, why) {
  requireThat(!db.prepare(sql + " LIMIT 1").get(), why);
}

function checkSource(db, final) {
  ensureEmpty(db, `SELECT 1 FROM legacy.sub_submissions s LEFT JOIN main.hz_accounts a ON a.handle=s.handle
    WHERE a.user_id IS NULL`, "unresolved_accounts");
  ensureEmpty(db, `SELECT 1 FROM legacy.sub_queue q LEFT JOIN legacy.sub_receipts r USING(seq)
    WHERE q.submission IS NOT r.submission OR q.state NOT IN ('queued','claimed','rejected','quarantined','accepted','landed')`,
    "invalid_legacy_queue");
  ensureEmpty(db, `SELECT 1 FROM legacy.sub_receipts r LEFT JOIN legacy.sub_submissions s ON s.id=r.submission
    LEFT JOIN legacy.sub_queue q ON q.seq=r.seq WHERE s.id IS NULL OR (s.state='live')!=(q.seq IS NOT NULL)`,
    "incomplete_legacy_queue");
  ensureEmpty(db, `SELECT 1 FROM legacy.sub_submissions s WHERE
      s.accepted != (SELECT count(*) FROM legacy.sub_receipts r WHERE r.submission=s.id)`,
    "receipt_count_changed");
  requireThat(db.prepare(`SELECT (SELECT count(*) FROM legacy.sub_nonces)=(SELECT count(*) FROM legacy.sub_submissions) AS ok`).get().ok,
    "nonce_count_changed");
  if (!final) return;
  ensureEmpty(db, "SELECT 1 FROM legacy.sub_meta WHERE k='accept_kill'", "legacy_kill_switch");
  const stale = new Date(Date.now() - RESERVE_STALE_MS).toISOString();
  requireThat(!db.prepare("SELECT 1 FROM legacy.sub_reserve WHERE state='held' AND at>=? LIMIT 1").get(stale),
    "legacy_submission_in_flight");
  ensureEmpty(db, "SELECT 1 FROM legacy.sub_queue WHERE state='claimed'", "legacy_claim");
  // ReceiptStore treats refused as permanent. Preserve the refusal on the
  // original receipt without inventing an award or queuing another delivery.
  ensureEmpty(db, "SELECT 1 FROM legacy.sub_queue WHERE state IN ('accepted','landed') AND credit IS NOT 'ok' AND credit IS NOT 'refused'",
    "legacy_credit_unpaid");
  if (db.prepare("SELECT 1 FROM legacy.sub_queue WHERE state='accepted' LIMIT 1").get()) {
    ensureEmpty(db, `SELECT 1 FROM legacy.sub_queue q LEFT JOIN legacy.sub_accept a ON a.seq=q.seq
      WHERE q.state='accepted' AND a.mirror_state IS NOT 'done'`, "legacy_unmirrored");
  }
}

export function submissionVerifier(db) {
  const files = db.prepare("SELECT * FROM legacy.sub_receipts WHERE submission=?");
  const nonce = db.prepare("SELECT 1 FROM legacy.sub_nonces WHERE handle=? AND nonce=?");
  return async s => {
    const manifest = parseManifest(s.manifest), signature = parseSshSig(s.signature);
    const rejected = JSON.parse(s.rejected);
    requireThat(["shadow", "live"].includes(s.state) && manifest.handle === s.handle &&
      manifest.agent === s.agent && manifest.model === s.model && manifest.files.length === s.files &&
      digest(`${s.handle} ${manifest.nonce}`).slice(0, 24) === s.id && nonce.get(s.handle, manifest.nonce) &&
      Array.isArray(rejected) && s.accepted + rejected.length === s.files &&
      s.key_type === keyType(signature.publicKey) &&
      await verifySshSig(signature, Buffer.from(s.manifest)), "bad_submission");
    const remaining = new Map(manifest.files.map(f => [f.path, f]));
    for (const r of rejected) requireThat(remaining.delete(r.path), "bad_rejection");
    const sigDigest = digest(signature.raw);
    for (const r of files.all(s.id)) {
      const file = remaining.get(r.path);
      requireThat(file && remaining.delete(r.path) && file.gitBlob === r.git_blob && file.sha256 === r.sha256 &&
        s.received_at === r.received_at && s.handle === r.handle && sigDigest === r.sig_digest, "bad_manifest_binding");
    }
    requireThat(!remaining.size, "missing_receipt");
    return manifest.nonce;
  };
}

export function checkChain(db, { head = EMPTY, received = "", legacy = false } = {}) {
  const table = legacy ? "legacy.sub_receipts" : "main.sub_receipts";
  const rows = db.prepare(`SELECT ${immutableFields.sub_receipts} FROM ${table} ${head.seq ? "WHERE seq>?" : ""} ORDER BY seq`);
  for (const row of rows.iterate(...(head.seq ? [head.seq] : []))) {
    const r = toReceipt(row);
    requireThat(r.seq === head.seq + 1 && r.prevHash === head.hash && digest(receiptLine(r)) === r.entryHash &&
      new Date(r.receivedAt).toISOString() === r.receivedAt && received <= r.receivedAt, "invalid_receipt_chain");
    head = { seq: r.seq, hash: r.entryHash };
    received = r.receivedAt;
  }
  return head;
}

function reconcile(db, final) {
  // The earlier snapshot must be an exact prefix. Never overwrite an immutable
  // row, including a zero-receipt submission or a used nonce.
  for (const [table, columns] of Object.entries(immutableFields)) {
    ensureEmpty(db, `SELECT ${columns} FROM main.${table} EXCEPT SELECT ${columns} FROM legacy.${table}`,
      "history_diverged");
    db.exec(`INSERT OR IGNORE INTO main.${table}(${columns}) SELECT ${columns} FROM legacy.${table}`);
  }
  ensureEmpty(db, `SELECT 1 FROM main.sub_receipts r LEFT JOIN main.sub_blobs b USING(sha256)
    WHERE b.store IS NOT 'd1' OR b.git_blob IS NOT r.git_blob`, "missing_body");

  if (final) {
    // Includes objects already present from the catalogue or an earlier stage.
    for (const b of db.prepare(`SELECT b.sha256,b.size,b.content FROM main.sub_blobs b
        WHERE EXISTS (SELECT 1 FROM main.sub_receipts r WHERE r.sha256=b.sha256)`).iterate()) {
      requireThat(Buffer.byteLength(b.content) === b.size && digest(b.content) === b.sha256, "bad_staged_body");
    }
  }

  // A quarantine releases the bytes. A later filing can hold the claim
  // even after the first rejoins the queue. Prefer a permanent receipt,
  // then the source's matching claim, then the earliest receipt number.
  // Some projected snapshots omit this derived index.
  const claims = db.prepare("SELECT 1 FROM legacy.sqlite_schema WHERE type='table' AND name='sub_taken'").get();
  // A decision may change without advancing the head. Rebuild only the
  // mutable projection. hz_enqueue binds each queued filing to its account.
  db.exec(`
    DELETE FROM main.hz_pending;
    DELETE FROM main.sub_queue;
    DELETE FROM main.sub_taken;
    INSERT INTO main.sub_queue(seq,submission,state,claim,claim_until,attempts,reason,landed_sha,landed_at,
      credit,credit_due,retry_at,updated_at)
      SELECT seq,submission,state,claim,claim_until,attempts,reason,landed_sha,landed_at,
      credit,credit_due,retry_at,updated_at FROM legacy.sub_queue;
    INSERT INTO main.hz_pending(seq,path,filed_at,user_id,ready)
      SELECT r.seq,r.path,r.received_at,a.user_id,9007199254740991
      FROM main.sub_receipts r JOIN main.sub_queue q USING(seq) JOIN main.hz_accounts a ON a.handle=r.handle
      WHERE q.state='quarantined';
    INSERT INTO main.sub_taken(sha256,path,seq,handle)
      SELECT r.sha256,r.path,r.seq,r.handle FROM main.sub_receipts r JOIN main.sub_queue q USING(seq)
      ${claims ? "LEFT JOIN legacy.sub_taken t ON t.sha256=r.sha256 AND t.path=r.path AND t.seq=r.seq AND t.handle=r.handle" : ""}
      WHERE q.state IN ('queued','claimed','landed','accepted')
      ORDER BY q.state IN ('landed','accepted') DESC, ${claims ? "t.seq IS NOT NULL DESC," : ""} r.seq
      ON CONFLICT(sha256,path) DO NOTHING;
    DELETE FROM main.sub_reserve;
    DELETE FROM main.sub_reserve_hours;
    INSERT INTO main.sub_reserve(key,token,handle,at,bytes,state)
      SELECT key,token,handle,at,bytes,state FROM legacy.sub_reserve WHERE state='done';
    INSERT INTO main.sub_reserve_hours(hour,bytes)
      SELECT substr(at,1,13),sum(bytes) FROM main.sub_reserve GROUP BY 1;
  `);
}

/** On an exclusive staging connection. Never attach a live, changing export. */
export async function syncHistory(db, sourcePath, bodyDir, final = false) {
  requireThat(!final || !setting(db, "fingerprints"), "rehearsal_only");
  requireThat(typeof final === "boolean" && !setting(db, "history") && setting(db, "pool") !== "live" &&
    !setting(db, "intake") && !setting(db, "loading") && !setting(db, "activated"),
    "history_closed");
  ensureEmpty(db, "SELECT 1 FROM hz_imports UNION ALL SELECT 1 FROM hz_attempts UNION ALL SELECT 1 FROM hz_credit",
    "history_closed");
  const prior = JSON.parse(setting(db, "history_stage") ?? JSON.stringify(EMPTY));
  const local = db.prepare("SELECT seq,entry_hash AS hash FROM sub_receipts ORDER BY seq DESC LIMIT 1").get() ?? EMPTY;
  requireThat(local.seq === prior.seq && local.hash === prior.hash, "history_diverged");

  attachLegacy(db, sourcePath);
  try {
    checkSource(db, final);
    hydrate(db, bodyDir);
    // Exclusive staging connection, no HTTP server and no worker on this DB.
    // Pin one read snapshot across signature verification and final copy.
    db.exec("BEGIN IMMEDIATE");
    try {
      checkSource(db, final);
      const head = checkChain(db, { legacy: true });
      const verify = submissionVerifier(db);
      for (const s of db.prepare(`SELECT * FROM legacy.sub_submissions s
            WHERE NOT EXISTS (SELECT 1 FROM main.sub_submissions t WHERE t.id=s.id)`).iterate()) await verify(s);
      reconcile(db, final);
      if (final) {
        db.exec("DELETE FROM hz_settings WHERE k='history_stage'");
        set(db, "history_count", db.prepare("SELECT count(*) n FROM main.sub_submissions").get().n);
        if (db.prepare("SELECT 1 FROM legacy.sqlite_schema WHERE type='table' AND name='hz_tail'").get()) {
          const revision = db.prepare("SELECT v FROM legacy.sub_meta WHERE k='hz_queue_revision'").get()?.v;
          requireThat(/^(0|[1-9]\d*)$/.test(revision) && Number.isSafeInteger(Number(revision)), "missing_queue_revision");
          set(db, "history_queue_revision", revision);
          set(db, "history_tail", db.prepare("SELECT coalesce(max(n),0) n FROM legacy.hz_tail").get().n);
        }
      }
      set(db, final ? "history" : "history_stage", JSON.stringify(head));
      audit(db, final ? "history_final" : "history_stage", head);
      db.exec("COMMIT");
      return head;
    } catch (error) {
      if (db.isTransaction) db.exec("ROLLBACK");
      throw error;
    }
  } finally { db.exec("DETACH DATABASE legacy"); }
}
