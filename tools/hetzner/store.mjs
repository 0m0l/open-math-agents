import { createHash, randomBytes } from "node:crypto";
import { DatabaseSync } from "node:sqlite";
import { ReceiptStore } from "../../lib/receiptstore.ts";
import { HANDLE_RE, parseKeys } from "../../lib/submitcore.ts";
import { d1, transaction } from "./sqlite.mjs";

export const MAX_IN_FLIGHT = 32;
export const digest = value => createHash("sha256").update(value).digest("hex");
export const random = (bytes = 16) => randomBytes(bytes).toString("hex");
export class Refusal extends Error {
  constructor(status, code) { super(code); this.status = status; }
}
export function requireThat(ok, code = "bad_request", status = 400) {
  if (!ok) throw new Refusal(status, code);
}
export function setting(db, name) {
  return db.prepare("SELECT v FROM hz_settings WHERE k=?").get(name)?.v;
}
// Only a promoted, paused pool can have a resumable partial PR import.
export function importingPRs(db) {
  const count = Number(setting(db, "loading_rows"));
  return !!setting(db, "promoted") && !setting(db, "handoff") && !setting(db, "activated") &&
    setting(db, "pool") !== "live" && setting(db, "loading_kind") === "pr" &&
    /^[a-f0-9]{64}$/.test(setting(db,"loading") ?? "") && Number.isSafeInteger(count) && count > 0;
}
export function set(db, name, value) {
  db.prepare("INSERT OR REPLACE INTO hz_settings VALUES (?,?)").run(name, String(value));
}
export function audit(db, action, detail) {
  db.prepare("INSERT INTO hz_audit(at,action,detail) VALUES (?,?,?)")
    .run(new Date().toISOString(), action, JSON.stringify(detail));
}

// The ledger allows three direct reductions of each target. Serialize their
// filings together, without blocking a reduction of one of their child steps.
// Mirrors REDUCTION_FILE_RE. All other paths compete only with themselves.
const filingGroup = `filing_group TEXT GENERATED ALWAYS AS (CASE
  WHEN path GLOB 'reductions/?*.R[0-9].lean' THEN substr(path,1,length(path)-8)
  WHEN path GLOB 'reductions/?*.R[0-9][0-9].lean' THEN substr(path,1,length(path)-9)
  ELSE path END) VIRTUAL`;

function coordinatorReceipts(db) {
  const store = new ReceiptStore(d1(db));
  // Match the HTTP concurrency bound. Only the chain append is serialized:
  // uploads, authentication, file hashing and reservations stay concurrent.
  let tail = Promise.resolve(), writers = 0;
  store.withReceiptWriter = async append => {
    requireThat(writers < MAX_IN_FLIGHT, "busy", 503);
    writers++;
    const previous = tail;
    const { promise, resolve } = Promise.withResolvers();
    tail = promise;
    try { await previous; return await append(); }
    finally { writers--; resolve(); }
  };
  return store;
}

export async function open(path, initialize = false) {
  const db = new DatabaseSync(path, { enableDoubleQuotedStringLiterals: false });
  db.exec("PRAGMA busy_timeout=5000; PRAGMA journal_mode=WAL; PRAGMA synchronous=FULL; PRAGMA foreign_keys=ON");
  if (!initialize) requireThat(db.prepare("SELECT 1 FROM sqlite_schema WHERE name='hz_settings'").get(), "initialize_first");
  const store = coordinatorReceipts(db);
  await store.init();
  if (initialize) transaction(db, () => db.exec(`
    CREATE TABLE IF NOT EXISTS hz_settings(k TEXT PRIMARY KEY, v TEXT NOT NULL);
    CREATE TABLE IF NOT EXISTS hz_audit(id INTEGER PRIMARY KEY, at TEXT NOT NULL, action TEXT NOT NULL, detail TEXT NOT NULL);
    CREATE TABLE IF NOT EXISTS hz_accounts(user_id INTEGER PRIMARY KEY, handle TEXT NOT NULL COLLATE NOCASE UNIQUE);
    CREATE TABLE IF NOT EXISTS hz_keys(
      id TEXT PRIMARY KEY, user_id INTEGER NOT NULL REFERENCES hz_accounts, type TEXT NOT NULL,
      credential TEXT NOT NULL UNIQUE, created_at TEXT NOT NULL, revoked_at TEXT);
    CREATE INDEX IF NOT EXISTS hz_keys_user ON hz_keys(user_id,type);
    CREATE TABLE IF NOT EXISTS hz_workers(
      worker TEXT PRIMARY KEY, token_hash TEXT UNIQUE NOT NULL, public_key TEXT UNIQUE NOT NULL,
      image TEXT NOT NULL, slots INTEGER NOT NULL, revoked_at TEXT);
    CREATE TABLE IF NOT EXISTS hz_catalogue(
      id INTEGER PRIMARY KEY, path TEXT NOT NULL, sha256 TEXT NOT NULL REFERENCES sub_blobs,
      generation INTEGER NOT NULL, seq INTEGER UNIQUE REFERENCES sub_receipts,
      ${filingGroup}, UNIQUE(path,generation));
    CREATE INDEX IF NOT EXISTS hz_generation ON hz_catalogue(generation);
    CREATE INDEX IF NOT EXISTS hz_content ON hz_catalogue(sha256);
    CREATE INDEX IF NOT EXISTS hz_reductions ON hz_catalogue(filing_group) WHERE path GLOB 'reductions/*';
    CREATE TABLE IF NOT EXISTS hz_flagged(path TEXT PRIMARY KEY);
    CREATE TABLE IF NOT EXISTS hz_imports(
      seq INTEGER PRIMARY KEY REFERENCES sub_receipts, pr INTEGER NOT NULL, head TEXT NOT NULL,
      path TEXT NOT NULL, filed_at TEXT NOT NULL, UNIQUE(pr,path));
    -- A small index of unresolved filings. The receipt number stays immutable even when
    -- an older PR joins the queue. An unresolved earlier filing blocks only its group.
    CREATE TABLE IF NOT EXISTS hz_pending(
      seq INTEGER PRIMARY KEY REFERENCES sub_receipts, path TEXT NOT NULL, filed_at TEXT NOT NULL,
      user_id INTEGER NOT NULL REFERENCES hz_accounts, ready INTEGER NOT NULL DEFAULT 0,
      waiting TEXT, second TEXT, pinned INTEGER, ${filingGroup});
    CREATE INDEX IF NOT EXISTS hz_handle ON sub_receipts(handle COLLATE NOCASE,seq);
    CREATE INDEX IF NOT EXISTS hz_waiting ON hz_pending(waiting) WHERE waiting IS NOT NULL;
    CREATE TABLE IF NOT EXISTS hz_attempts(
      lease TEXT PRIMARY KEY, seq INTEGER NOT NULL REFERENCES sub_receipts, worker TEXT NOT NULL REFERENCES hz_workers,
      generation INTEGER NOT NULL, image TEXT NOT NULL, started INTEGER NOT NULL, until INTEGER NOT NULL,
      result TEXT, reason TEXT, signature TEXT);
    CREATE INDEX IF NOT EXISTS hz_expiry ON hz_attempts(until) WHERE result IS NULL;
    CREATE UNIQUE INDEX IF NOT EXISTS hz_active ON hz_attempts(seq) WHERE result IS NULL;
    CREATE INDEX IF NOT EXISTS hz_slots ON hz_attempts(worker) WHERE result IS NULL;
    CREATE INDEX IF NOT EXISTS hz_history ON hz_attempts(seq);
    CREATE TABLE IF NOT EXISTS hz_credit(
      seq INTEGER PRIMARY KEY REFERENCES sub_receipts, user_id INTEGER NOT NULL REFERENCES hz_accounts,
      status TEXT NOT NULL CHECK(status IN ('added','modified')), filed_at TEXT NOT NULL, created_at TEXT NOT NULL,
      delivered_at TEXT, attempts INTEGER NOT NULL DEFAULT 0, due INTEGER NOT NULL DEFAULT 0);
    CREATE INDEX IF NOT EXISTS hz_credit_pending ON hz_credit(due,seq) WHERE delivered_at IS NULL;
    CREATE TRIGGER IF NOT EXISTS hz_enqueue AFTER INSERT ON sub_queue WHEN NEW.state='queued' BEGIN
      INSERT INTO hz_pending(seq,path,filed_at,user_id)
        SELECT seq,path,received_at,(SELECT user_id FROM hz_accounts a WHERE a.handle=r.handle)
        FROM sub_receipts r WHERE r.seq=NEW.seq;
    END;
  `));
  install(db, "hz_ssh_freshness", () => db.exec(`
    CREATE TABLE hz_ssh_freshness(user_id INTEGER PRIMARY KEY REFERENCES hz_accounts, observed_at INTEGER NOT NULL);
  `));
  indexFilingHeads(db);
  indexQueueTotals(db);
  return { db, store };
}

// A schema change and its backfill must be visible together to all connections.
function install(db, name, migrate) {
  const present = () => db.prepare("SELECT 1 FROM sqlite_schema WHERE name=?").get(name);
  if (!present()) transaction(db, () => { if (!present()) migrate(); });
}

// The public status endpoint must do bounded work even when years of receipts
// remain in sub_queue. Count changes in the transaction which made them.
function indexQueueTotals(db) {
  install(db, "hz_queue_counts", () => db.exec(`
    CREATE INDEX hz_oldest ON hz_pending(filed_at);
    CREATE TABLE hz_queue_counts(state TEXT PRIMARY KEY, n INTEGER NOT NULL CHECK(n>=0)) WITHOUT ROWID;
    INSERT INTO hz_queue_counts SELECT state,count(*) FROM sub_queue GROUP BY state;
    CREATE TRIGGER hz_queue_insert AFTER INSERT ON sub_queue BEGIN
      INSERT INTO hz_queue_counts VALUES(NEW.state,1) ON CONFLICT(state) DO UPDATE SET n=n+1;
    END;
    CREATE TRIGGER hz_queue_delete AFTER DELETE ON sub_queue BEGIN
      UPDATE hz_queue_counts SET n=n-1 WHERE state=OLD.state;
    END;
    CREATE TRIGGER hz_queue_change AFTER UPDATE OF state ON sub_queue WHEN OLD.state<>NEW.state BEGIN
      UPDATE hz_queue_counts SET n=n-1 WHERE state=OLD.state;
      INSERT INTO hz_queue_counts VALUES(NEW.state,1) ON CONFLICT(state) DO UPDATE SET n=n+1;
    END;
    CREATE TABLE hz_credit_count(n INTEGER NOT NULL CHECK(n>=0));
    INSERT INTO hz_credit_count SELECT count(*) FROM hz_credit WHERE delivered_at IS NULL;
    CREATE TRIGGER hz_credit_insert AFTER INSERT ON hz_credit WHEN NEW.delivered_at IS NULL BEGIN
      UPDATE hz_credit_count SET n=n+1;
    END;
    CREATE TRIGGER hz_credit_delete AFTER DELETE ON hz_credit WHEN OLD.delivered_at IS NULL BEGIN
      UPDATE hz_credit_count SET n=n-1;
    END;
    CREATE TRIGGER hz_credit_delivery AFTER UPDATE OF delivered_at ON hz_credit BEGIN
      UPDATE hz_credit_count SET n=n+(NEW.delivered_at IS NULL)-(OLD.delivered_at IS NULL);
    END;
  `));
}

// A waiting first filing blocks all later filings for that group. Keep the
// followers out of the hot index even if they would otherwise be ready. A PR
// import can move a newly inserted receipt ahead of older receipt numbers.
function indexFilingHeads(db) {
  // Legacy PR holds win a timestamp tie (docs/pr-ledger-put.md). Keep
  // filing times and the immutable receipt chain untouched. Zero means PR.
  install(db, "hz_filing_priority", () => {
    const refresh = group => `
      UPDATE hz_pending SET is_head=0 WHERE is_head=1 AND filing_group=${group};
      UPDATE hz_pending SET is_head=1 WHERE seq=(
        SELECT seq FROM hz_pending WHERE filing_group=${group} ORDER BY filed_at,site_rank,seq LIMIT 1);`;
    const upgrading = db.prepare("SELECT 1 FROM pragma_table_info('hz_pending') WHERE name='is_head'").get();
    if (upgrading) {
      db.exec(`
        DROP TRIGGER hz_insert_head;
        DROP TRIGGER hz_reorder_head;
        DROP TRIGGER hz_remove_head;
        DROP INDEX hz_one_head;
        DROP INDEX hz_ready_heads;
      `);
    } else db.exec("ALTER TABLE hz_pending ADD COLUMN is_head INTEGER NOT NULL DEFAULT 0");
    db.exec(`
      DROP INDEX IF EXISTS hz_order_group;
      DROP INDEX IF EXISTS hz_path;
      ALTER TABLE hz_pending ADD COLUMN site_rank INTEGER NOT NULL DEFAULT 1 CHECK(site_rank IN (0,1));
      UPDATE hz_pending SET site_rank=0 WHERE seq IN (SELECT seq FROM hz_imports);
      CREATE INDEX hz_path ON hz_pending(path,filed_at,site_rank,seq);
      CREATE INDEX hz_filing_priority ON hz_pending(filing_group,filed_at,site_rank,seq);
      UPDATE hz_pending AS p SET is_head=(p.seq=(
        SELECT seq FROM hz_pending WHERE filing_group=p.filing_group ORDER BY filed_at,site_rank,seq LIMIT 1));
      CREATE UNIQUE INDEX hz_one_head ON hz_pending(filing_group) WHERE is_head=1;
      CREATE INDEX hz_ready_heads ON hz_pending(filed_at,site_rank,seq) WHERE is_head=1 AND ready<9007199254740991;
      CREATE TRIGGER hz_insert_head AFTER INSERT ON hz_pending
        WHEN NEW.seq=(SELECT seq FROM hz_pending WHERE filing_group=NEW.filing_group ORDER BY filed_at,site_rank,seq LIMIT 1)
        BEGIN ${refresh("NEW.filing_group")} END;
      CREATE TRIGGER hz_reorder_head AFTER UPDATE OF filed_at,site_rank ON hz_pending
        BEGIN ${refresh("NEW.filing_group")} END;
      CREATE TRIGGER hz_remove_head AFTER DELETE ON hz_pending WHEN OLD.is_head=1
        BEGIN ${refresh("OLD.filing_group")} END;
    `);
    // An outstanding verdict or human review could publish a displaced
    // head. Abort the whole upgrade until that work has been reconciled.
    requireThat(!db.prepare(`SELECT 1 FROM hz_pending p JOIN sub_queue q USING(seq)
      WHERE p.is_head=0 AND (q.state IN ('claimed','review') OR p.second IS NOT NULL) LIMIT 1`).get(),
      "filing_upgrade_in_flight");
    claimImports(db);
  });
}

// Keep the duplicate-response pointer consistent with the earlier PR.
// A permanent holder has no pending row and must never be displaced.
export function claimImports(db, seq) {
  db.prepare(`INSERT INTO sub_taken(sha256,path,seq,handle)
    SELECT r.sha256,r.path,p.seq,r.handle FROM hz_pending p JOIN sub_receipts r USING(seq)
    WHERE p.site_rank=0 AND p.seq BETWEEN ? AND ?
    ON CONFLICT(sha256,path) DO UPDATE SET seq=excluded.seq,handle=excluded.handle
    WHERE (SELECT filed_at,site_rank,seq FROM hz_pending WHERE seq=excluded.seq)
        < (SELECT filed_at,site_rank,seq FROM hz_pending WHERE seq=sub_taken.seq)`)
    .run(seq ?? 1, seq ?? Number.MAX_SAFE_INTEGER);
}

// A verified handle can never be silently rebound, including on an import retry.
export function account(db, handle, userId) {
  requireThat(typeof handle === "string" && HANDLE_RE.test(handle) && Number.isSafeInteger(userId) && userId > 0);
  db.prepare("INSERT OR IGNORE INTO hz_accounts VALUES (?,?)").run(userId, handle);
  requireThat(db.prepare("SELECT 1 FROM hz_accounts WHERE user_id=? AND handle=?").get(userId, handle),
    "identity_conflict", 409);
}

export function importKeys(db, { handle, userId, keys, observedAt = Date.now() }, refresh) {
  account(db, handle, userId);
  requireThat(Array.isArray(keys) && keys.every(k => typeof k === "string" && !k.includes("\n")));
  const parsed = parseKeys(keys.join("\n"));
  requireThat(parsed.length === keys.length, "invalid_ssh_keys");
  const approved = new Set(parsed.map(k => Buffer.from(k).toString("base64")));
  requireThat(approved.size === keys.length, "duplicate_key");
  db.prepare("INSERT OR REPLACE INTO hz_ssh_freshness VALUES (?,?)").run(userId, observedAt);
  const at = new Date().toISOString();
  for (const credential of approved) {
    const held = refresh?.holds.size && refresh.holds.get(digest(credential));
    if (held) held.credential = credential;
    const old = db.prepare("SELECT user_id,type FROM hz_keys WHERE credential=?").get(credential);
    if (!old) {
      db.prepare("INSERT INTO hz_keys VALUES (?,?,'ssh',?,?,NULL)").run(random(), userId, credential, at);
      refresh?.added.add(credential);
    } else if (old.user_id !== userId) {
      requireThat(refresh, "identity_conflict", 409);
      if (!refresh.conflicts.has(credential)) refresh.conflicts.set(credential, new Set([old.user_id]));
      refresh.conflicts.get(credential).add(userId);
    } else if (old.type === "ssh-held") {
      db.prepare("UPDATE hz_keys SET type='ssh' WHERE credential=?").run(credential);
    }
  }
  for (const key of db.prepare("SELECT * FROM hz_keys WHERE user_id=? AND type='ssh' AND revoked_at IS NULL").all(userId)) {
    // Reserve the binding across withdrawals. Only this owner can regain
    // the key, and a local revocation is never cleared.
    if (!approved.has(key.credential)) db.prepare("UPDATE hz_keys SET type='ssh-held' WHERE id=?").run(key.id);
  }
}

export function manageKeys(db, { action, userId, handle, id }) {
  return transaction(db, () => {
    account(db, handle, userId);
    const list = () => db.prepare(`SELECT id, type, created_at AS createdAt, credential FROM hz_keys
      WHERE user_id=? AND type IN ('ssh','site') AND revoked_at IS NULL ORDER BY created_at`).all(userId)
      .map(({credential, ...k}) => k.type === "site" ? k : { ...k,
        fingerprint: "SHA256:" + createHash("sha256").update(Buffer.from(credential, "base64")).digest("base64").replace(/=+$/, "") });
    const at = new Date().toISOString();
    if (action === "list") return { keys: list() };
    if (action === "create") {
      requireThat(list().filter(k => k.type === "site").length < 10, "key_limit", 429);
      const token = "lts_" + random(32), key = random();
      db.prepare("INSERT INTO hz_keys VALUES (?,?,'site',?,?,NULL)").run(key, userId, digest(token), at);
      audit(db, "create", { userId, key });
      return { keys: list(), token };
    }
    requireThat(action === "revoke" && typeof id === "string");
    requireThat(db.prepare("UPDATE hz_keys SET revoked_at=? WHERE id=? AND user_id=? AND revoked_at IS NULL")
      .run(at, id, userId).changes, "not_found", 404);
    db.exec("DELETE FROM hz_settings WHERE k='continuity'");
    audit(db, "revoke", { userId, id });
    return { keys: list() };
  });
}
export function siteKey(db, authorization) {
  const token = /^Bearer (lts_[a-f0-9]{64})$/.exec(authorization ?? "")?.[1];
  const key = token && db.prepare(`SELECT k.id,a.handle FROM hz_keys k JOIN hz_accounts a USING(user_id)
    WHERE k.type='site' AND k.credential=? AND k.revoked_at IS NULL`).get(digest(token));
  requireThat(key, "invalid_site_key", 401);
  return key;
}
// A failed directory lookup may only reuse that account's last successful
// observation, for the same maximum outage window as the original service.
export function keysCurrent(db, handle) {
  const row = db.prepare(`SELECT observed_at FROM hz_ssh_freshness JOIN hz_accounts USING(user_id)
    WHERE handle=?`).get(handle);
  const age = Date.now() - row?.observed_at;
  return age >= 0 && age < 48 * 3600_000;
}
export function sshKeys(db, handle) {
  if (!keysCurrent(db, handle)) {
    return db.prepare(`SELECT 1 FROM hz_accounts JOIN hz_keys USING(user_id)
      WHERE handle=? AND type='ssh' AND revoked_at IS NULL`).get(handle) ? null : [];
  }
  return db.prepare(`SELECT credential FROM hz_keys JOIN hz_accounts USING(user_id)
    WHERE type='ssh' AND handle=? AND revoked_at IS NULL`).all(handle).map(k => Buffer.from(k.credential, "base64"));
}
export function generation(db) {
  return db.prepare("SELECT coalesce(max(generation),0) AS g FROM hz_catalogue").get().g;
}
export function entry(db, path, gen = generation(db)) {
  return db.prepare(`SELECT c.path,c.sha256,c.generation,b.git_blob AS gitBlob,c.seq
    FROM hz_catalogue c JOIN sub_blobs b USING(sha256)
    WHERE c.path=? AND c.generation<=? ORDER BY c.generation DESC LIMIT 1`).get(path, gen);
}
