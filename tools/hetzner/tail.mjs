// Append only arrivals after the verified snapshot. The legacy site is still
// taking submissions. No local writer or legacy checker may run during replay.
import { readFileSync } from "node:fs";
import { DatabaseSync } from "node:sqlite";
import { pathToFileURL } from "node:url";
import { attachLegacy, checkedBody, checkChain, immutableFields, submissionVerifier } from "./history.mjs";
import { audit, requireThat, set, setting } from "./store.mjs";

function checkpoint(db) {
  const prior = JSON.parse(setting(db, "history") ?? "null");
  const tail = Number(setting(db, "history_tail")), count = Number(setting(db, "history_count"));
  requireThat(prior && Number.isSafeInteger(tail) && tail >= 0 && Number.isSafeInteger(count) &&
    setting(db, "intake") !== "live" && setting(db, "pool") !== "live" && !setting(db, "pr") &&
    !setting(db, "loading") && !setting(db, "activated"), "tail_closed");
  const last = db.prepare("SELECT seq,entry_hash,received_at FROM main.sub_receipts ORDER BY seq DESC LIMIT 1").get();
  requireThat((last?.seq ?? 0) === prior.seq && (last?.entry_hash ?? "0".repeat(64)) === prior.hash &&
    count === db.prepare("SELECT count(*) n FROM main.sub_submissions").get().n &&
    !db.prepare(`SELECT 1 FROM hz_imports UNION ALL SELECT 1 FROM hz_attempts UNION ALL SELECT 1 FROM hz_credit
      UNION ALL SELECT 1 FROM main.sub_reserve WHERE state='held' LIMIT 1`).get(), "local_writes");
  return { prior, tail, count, received: last?.received_at ?? "" };
}

function copyBodies(db, bodyDir, after) {
  const local = db.prepare("SELECT sha256,git_blob,size,store FROM main.sub_blobs WHERE sha256=?");
  const staged = db.prepare("SELECT CAST(content AS BLOB) AS bytes FROM main.sub_blobs WHERE sha256=?");
  const inline = db.prepare("SELECT CAST(content AS BLOB) AS bytes FROM legacy.sub_blobs WHERE sha256=?");
  const insert = db.prepare("INSERT INTO main.sub_blobs(sha256,git_blob,size,content,store) VALUES(?,?,?,?,'d1')");
  for (const row of db.prepare(`SELECT r.sha256,r.git_blob AS expected,b.git_blob,b.size,b.store
      FROM legacy.sub_receipts r LEFT JOIN legacy.sub_blobs b USING(sha256) WHERE r.seq>?`).iterate(after)) {
    const held = local.get(row.sha256);
    if (held) {
      requireThat(held.store === "d1" && held.git_blob === row.expected, "bad_staged_body");
      checkedBody(held, null, staged);
    } else {
      requireThat(row.git_blob === row.expected, "missing_body");
      insert.run(row.sha256, row.git_blob, row.size, checkedBody(row, bodyDir, inline));
    }
  }
}

// A released filing can outlive the rejection of the duplicate that held
// its claim. The snapshot repairs that gap, but D1 may still take another
// copy. Require evidence for both claims before resolving a collision.
function appendClaims(db, after) {
  const insert = db.prepare(`INSERT INTO main.sub_taken(sha256,path,seq,handle) VALUES(?,?,?,?)
    ON CONFLICT(sha256,path) DO NOTHING`);
  for (const r of db.prepare(`SELECT r.sha256,r.path,r.seq,r.handle FROM main.sub_receipts r
      JOIN main.sub_queue q USING(seq) WHERE r.seq>? ORDER BY r.seq`).iterate(after)) {
    if (insert.run(r.sha256,r.path,r.seq,r.handle).changes) continue;
    const old = db.prepare(`SELECT q.state FROM main.sub_taken t
      JOIN main.sub_receipts p USING(seq,sha256,path,handle) JOIN main.sub_queue q USING(seq)
      WHERE t.sha256=? AND t.path=? AND t.seq<=?`).get(r.sha256,r.path,after);
    const claims = db.prepare("SELECT seq,handle FROM legacy.sub_taken WHERE sha256=? AND path=? LIMIT 2")
      .all(r.sha256, r.path);
    requireThat(old && ["queued","landed","accepted"].includes(old.state) && claims.length === 1 &&
      claims[0].seq === r.seq && claims[0].handle === r.handle, "unverified_tail_claim");
    if (old.state === "queued") db.prepare("UPDATE main.sub_taken SET seq=?,handle=? WHERE sha256=? AND path=?")
      .run(r.seq,r.handle,r.sha256,r.path);
  }
}

async function append(db, bodyDir) {
  const { prior, tail, count, received } = checkpoint(db);
  requireThat(!db.prepare("SELECT 1 FROM legacy.sub_queue WHERE state='claimed' LIMIT 1").get(), "legacy_claim");
  requireThat(!db.prepare("SELECT 1 FROM legacy.sub_meta WHERE k IN ('accept_kill','hz_fence')").get(), "legacy_closed");
  const revision = db.prepare("SELECT v FROM legacy.sub_meta WHERE k='hz_queue_revision'").get()?.v;
  requireThat(revision && revision === setting(db, "history_queue_revision"), "legacy_queue_changed");
  // Accept a complete export or a projection of just the logged submissions.
  // Never infer a log cursor from the sequence: duplicates consume no receipts.
  requireThat(!db.prepare(`SELECT 1 FROM legacy.sub_submissions s WHERE
      NOT EXISTS(SELECT 1 FROM main.sub_submissions m WHERE m.id=s.id)
      AND NOT EXISTS(SELECT 1 FROM legacy.hz_tail t WHERE t.id=s.id AND t.n>?) LIMIT 1`).get(tail), "unlogged_submission");
  const head = checkChain(db, { legacy: true, head: prior, received });
  const verify = submissionVerifier(db);
  const nonce = db.prepare("INSERT INTO main.sub_nonces(handle,nonce) VALUES(?,?)");
  const reserve = db.prepare(`INSERT INTO main.sub_reserve(key,token,handle,at,bytes,state)
    SELECT key,token,handle,at,bytes,state FROM legacy.sub_reserve WHERE key=? AND handle=? AND state='done' AND bytes>0`);
  let through = tail, receipts = 0;
  for (const s of db.prepare(`SELECT t.n,s.*,a.user_id FROM legacy.hz_tail t
       LEFT JOIN legacy.sub_submissions s ON s.id=t.id LEFT JOIN main.hz_accounts a ON a.handle=s.handle
       WHERE t.n>? ORDER BY t.n`).iterate(tail)) {
    requireThat(s.id && s.n === through + 1, "tail_gap");
    through = s.n;
    requireThat(s.user_id, "unresolved_accounts");
    const verifiedNonce = await verify(s);
    nonce.run(s.handle, verifiedNonce);
    requireThat(reserve.run(s.id, s.handle).changes === 1, "missing_reservation");
    receipts += s.accepted;
  }
  requireThat(head.seq - prior.seq === receipts, "tail_count_changed");
  requireThat(!db.prepare(`SELECT 1 FROM legacy.sub_receipts r
      LEFT JOIN legacy.sub_submissions s ON s.id=r.submission LEFT JOIN legacy.sub_queue q USING(seq)
      LEFT JOIN legacy.hz_tail t ON t.id=r.submission
      WHERE r.seq>? AND (t.n IS NULL OR t.n<=? OR (s.state='live')!=(q.seq IS NOT NULL)
        OR (q.seq IS NOT NULL AND (q.submission IS NOT r.submission OR q.state IS NOT 'queued'
          OR q.claim IS NOT NULL OR q.claim_until IS NOT NULL OR q.credit IS NOT NULL OR q.landed_sha IS NOT NULL)))
      LIMIT 1`).get(prior.seq, tail), "invalid_tail_queue");
  copyBodies(db, bodyDir, prior.seq);
  db.prepare(`INSERT INTO main.sub_submissions(${fields.sub_submissions})
    SELECT ${fields.sub_submissions} FROM legacy.hz_tail t JOIN legacy.sub_submissions s USING(id)
    WHERE t.n>?`).run(tail);
  db.prepare(`INSERT INTO main.sub_receipts(${fields.sub_receipts})
    SELECT ${fields.sub_receipts} FROM legacy.sub_receipts WHERE seq>? ORDER BY seq`).run(prior.seq);
  db.prepare(`INSERT INTO main.sub_queue(seq,submission,state,updated_at)
    SELECT q.seq,q.submission,'queued',q.updated_at FROM legacy.sub_queue q
    JOIN legacy.sub_receipts r USING(seq) WHERE q.seq>?`).run(prior.seq);
  appendClaims(db, prior.seq);
  db.prepare(`INSERT INTO main.sub_reserve_hours(hour,bytes)
    SELECT substr(v.at,1,13),sum(v.bytes) FROM legacy.hz_tail t JOIN main.sub_reserve v ON v.key=t.id
    WHERE t.n>? GROUP BY 1 ON CONFLICT(hour) DO UPDATE SET bytes=bytes+excluded.bytes`).run(tail);
  set(db, "history", JSON.stringify(head));
  set(db, "history_tail", through);
  set(db, "history_count", count + through - tail);
  const result = { ...head, tail: through, submissions: count + through - tail };
  audit(db, "history_tail", result);
  return result;
}

export async function syncTail(db, sourcePath, bodyDir) {
  const compact = sourcePath.endsWith(".json");
  if (compact) db.exec("ATTACH DATABASE ':memory:' AS legacy");
  else attachLegacy(db, sourcePath);
  try {
    db.exec("BEGIN IMMEDIATE");
    if (compact) loadPage(db, sourcePath);
    const result = await append(db, bodyDir);
    db.exec("COMMIT");
    return result;
  } catch (error) {
    if (db.isTransaction) db.exec("ROLLBACK");
    throw error;
  } finally { db.exec("DETACH DATABASE legacy"); }
}

// A small, read-only D1 query for the last few seconds of intake. One SELECT
// pins the snapshot. The results are data only, never SQL to execute locally.
const fields = {
  hz_tail: "n,id",
  sub_meta: "k,v",
  ...immutableFields,
  sub_reserve: "key,token,handle,at,bytes,state",
  sub_queue: "seq,submission,state,claim,claim_until,credit,landed_sha,updated_at",
  sub_taken: "sha256,path,seq,handle",
  sub_blobs: "sha256,git_blob,size,store",
};
export function tailQuery(db, limit = 2) {
  const { tail } = checkpoint(db);
  requireThat(Number.isInteger(limit) && limit >= 1 && limit <= 8);
  const from = {
    hz_tail: "delta r",
    sub_meta: "(SELECT k,v FROM sub_meta WHERE k='hz_queue_revision') r",
    sub_submissions: "delta d JOIN sub_submissions r USING(id)",
    sub_nonces: `delta d JOIN sub_submissions s USING(id) JOIN sub_nonces r
      ON r.handle=s.handle AND r.nonce=substr(s.manifest,instr(s.manifest,char(10)||'nonce ')+7,32)`,
    sub_reserve: "delta d JOIN sub_reserve r ON r.key=d.id",
    sub_receipts: "files r",
    sub_queue: "files f JOIN sub_queue r USING(seq)",
    sub_taken: "files f JOIN sub_taken r USING(seq)",
    sub_blobs: "(SELECT DISTINCT sha256 FROM files) f JOIN sub_blobs r USING(sha256)",
  };
  return `WITH delta AS (SELECT n,id FROM hz_tail WHERE n>${tail} ORDER BY n LIMIT ${limit}),
    files AS (SELECT r.* FROM delta d JOIN sub_receipts r ON r.submission=d.id)
    SELECT 'page' AS kind,json_array(${tail},(SELECT count(*) FROM delta),
      EXISTS(SELECT 1 FROM sub_queue WHERE state='claimed') OR
      EXISTS(SELECT 1 FROM sub_meta WHERE k IN ('accept_kill','hz_fence'))) AS cells,NULL AS content
    ${Object.entries(fields).map(([name, cols]) => `UNION ALL SELECT '${name}',
      json_array(${cols.split(",").map(key => "r." + key).join(",")}),${name === "sub_blobs" ? "r.content" : "NULL"}
      FROM ${from[name]}`).join("\n    ")};`;
}

function loadPage(db, path) {
  const data = JSON.parse(readFileSync(path, "utf8"));
  const rows = Array.isArray(data) && data.length === 1 && Array.isArray(data[0].results) ? data[0].results : data;
  requireThat(Array.isArray(rows) && rows[0]?.kind === "page", "invalid_tail_export");
  const [offset, size, blocked] = JSON.parse(rows[0].cells);
  requireThat(!blocked && Number.isSafeInteger(offset) && Number.isInteger(size) && size >= 0 && size <= 8 &&
    [offset, offset + size].includes(Number(setting(db,"history_tail"))), "wrong_tail_page");
  const inserts = new Map();
  for (const [table, columns] of Object.entries(fields)) {
    const cols = columns + (table === "sub_blobs" ? ",content" : "");
    db.exec(table === "hz_tail" ? "CREATE TABLE legacy.hz_tail(n INTEGER PRIMARY KEY,id TEXT UNIQUE NOT NULL)"
      : `CREATE TABLE legacy.${table} AS SELECT ${cols} FROM main.${table} WHERE 0`);
    inserts.set(table, db.prepare(`INSERT INTO legacy.${table} VALUES(${cols.split(",").map(() => "?").join(",")})`));
  }
  for (const { kind, cells, content } of rows.slice(1)) {
    const values = JSON.parse(cells);
    requireThat(inserts.has(kind) && Array.isArray(values), "invalid_tail_row");
    if (kind === "sub_blobs") values.push(content);
    requireThat(values.length === fields[kind].split(",").length + Number(kind === "sub_blobs"), "invalid_tail_row");
    inserts.get(kind).run(...values);
  }
  requireThat(db.prepare("SELECT count(*) n FROM legacy.hz_tail WHERE n>? AND n<=?").get(offset, offset + size).n === size &&
    db.prepare("SELECT count(*) n FROM legacy.hz_tail").get().n === size, "tail_gap");
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const db = new DatabaseSync(process.argv[2], { readOnly: true });
  try { console.log(tailQuery(db, Number(process.argv[3] ?? 2))); }
  finally { db.close(); }
}
