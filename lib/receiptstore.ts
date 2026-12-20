/** Shared receipt chain, reservations and transactional intake for SQL stores.
 * Queue scheduling, object storage and delivery belong to their respective writers.
 */
import type { Blob, CommitLimits, Hold, Receipt, ReserveLimits, ReserveResult, SubmissionRow, SubmitStore } from "@/lib/submitcore";

/** The part of the D1 API this store uses. */
export interface D1Like {
  prepare(sql: string): D1Stmt;
  batch(stmts: D1Stmt[]): Promise<unknown[]>;
}
export interface D1Stmt {
  bind(...args: unknown[]): D1Stmt;
  first<T = Record<string, unknown>>(): Promise<T | null>;
  all<T = Record<string, unknown>>(): Promise<{ results: T[] }>;
  run(): Promise<unknown>;
}

export const RECEIPT_SCHEMA = [
  `CREATE TABLE IF NOT EXISTS sub_receipts (seq INTEGER PRIMARY KEY, received_at TEXT NOT NULL, handle TEXT NOT NULL, path TEXT NOT NULL,
     git_blob TEXT NOT NULL, sha256 TEXT NOT NULL, submission TEXT NOT NULL, sig_digest TEXT NOT NULL, prev_hash TEXT NOT NULL,
     entry_hash TEXT NOT NULL)`,
  `CREATE INDEX IF NOT EXISTS sub_receipts_sha ON sub_receipts (sha256, seq)`,
  `CREATE INDEX IF NOT EXISTS sub_receipts_submission ON sub_receipts (submission)`,
  `CREATE TABLE IF NOT EXISTS sub_blobs (sha256 TEXT PRIMARY KEY, git_blob TEXT NOT NULL, size INTEGER NOT NULL, content TEXT NOT NULL, store TEXT NOT NULL DEFAULT 'd1')`,
  `CREATE TABLE IF NOT EXISTS sub_submissions (id TEXT PRIMARY KEY, handle TEXT NOT NULL, received_at TEXT NOT NULL, agent TEXT NOT NULL,
     model TEXT NOT NULL, manifest TEXT NOT NULL, signature TEXT NOT NULL, key_type TEXT NOT NULL, files INTEGER NOT NULL,
     accepted INTEGER NOT NULL, state TEXT NOT NULL, rejected TEXT NOT NULL)`,
  `CREATE INDEX IF NOT EXISTS sub_submissions_handle ON sub_submissions (handle COLLATE NOCASE, received_at)`,
  `CREATE TABLE IF NOT EXISTS sub_nonces (handle TEXT NOT NULL COLLATE NOCASE, nonce TEXT NOT NULL, PRIMARY KEY (handle, nonce)) WITHOUT ROWID`,
  // what each submission may add to the store, reserved before anything of it is written (reserve): one row per
  // submission id (handle and nonce), held by one request (token) until it commits ('done', counted for a day) or gives
  // it back (deleted). Rows older than a day are deleted by the next reservation.
  `CREATE TABLE IF NOT EXISTS sub_reserve (key TEXT PRIMARY KEY, token TEXT NOT NULL, handle TEXT NOT NULL COLLATE NOCASE,
     at TEXT NOT NULL, bytes INTEGER NOT NULL, state TEXT NOT NULL) WITHOUT ROWID`,
  `CREATE INDEX IF NOT EXISTS sub_reserve_handle ON sub_reserve (handle, at, state, bytes)`,
  `CREATE INDEX IF NOT EXISTS sub_reserve_at ON sub_reserve (at)`,
  `CREATE INDEX IF NOT EXISTS sub_reserve_state ON sub_reserve (state, bytes)`,
  // the bytes reserved per hour ("YYYY-MM-DDTHH", UTC), all handles together: the site's daily budget reads at most 25
  // of these instead of every reservation of the day. Kept with the reservations, in the same transactions
  `CREATE TABLE IF NOT EXISTS sub_reserve_hours (hour TEXT PRIMARY KEY, bytes INTEGER NOT NULL) WITHOUT ROWID`,
  // a table whose CHECK fails the commit's transaction when the handle's limits are reached (row 1) or the request no
  // longer holds its reservation (row 2)
  `CREATE TABLE IF NOT EXISTS sub_guard (id INTEGER PRIMARY KEY, ok INTEGER NOT NULL CHECK (ok = 1))`,
  // The common queue columns preserve receipt status through the writer handoff.
  `CREATE TABLE IF NOT EXISTS sub_queue (seq INTEGER PRIMARY KEY, submission TEXT NOT NULL, state TEXT NOT NULL,
     claim TEXT, claim_until TEXT, attempts INTEGER NOT NULL DEFAULT 0, reason TEXT, landed_sha TEXT, landed_at TEXT,
     credit TEXT, credit_due TEXT, retry_at TEXT, updated_at TEXT NOT NULL)`,
  `CREATE INDEX IF NOT EXISTS sub_queue_state ON sub_queue (state, seq)`,
  // Public counts group by both columns. Avoid visiting each receipt row and sorting a temporary tree.
  `CREATE INDEX IF NOT EXISTS sub_queue_state_credit ON sub_queue (state, credit)`,
  `CREATE INDEX IF NOT EXISTS sub_queue_submission ON sub_queue (submission)`,
  `CREATE INDEX IF NOT EXISTS sub_receipts_path ON sub_receipts (path, seq)`,
  `CREATE TABLE IF NOT EXISTS sub_meta (k TEXT PRIMARY KEY, v TEXT NOT NULL) WITHOUT ROWID`,
  // A live filing reserves its bytes at its path until rejection.
  `CREATE TABLE IF NOT EXISTS sub_taken (sha256 TEXT NOT NULL, path TEXT NOT NULL, seq INTEGER NOT NULL, handle TEXT NOT NULL,
     PRIMARY KEY (sha256, path)) WITHOUT ROWID`,
  `CREATE INDEX IF NOT EXISTS sub_taken_seq ON sub_taken (seq)`,
];

export const changes = (out: unknown) => {
  const o = out as { meta?: { changes?: number }; changes?: number | bigint } | null;
  return Number(o?.meta?.changes ?? o?.changes ?? 0);
};
const ZERO = "0".repeat(64);
const takenKey = (sha256: string, path: string) => `${sha256} ${path}`;
export type ReceiptRow = {
  seq: number; received_at: string; handle: string; path: string; git_blob: string; sha256: string; submission: string;
  sig_digest: string; prev_hash: string; entry_hash: string;
};
export const toReceipt = (r: ReceiptRow): Receipt => ({
  seq: r.seq, receivedAt: r.received_at, handle: r.handle, path: r.path, gitBlob: r.git_blob, sha256: r.sha256,
  submission: r.submission, sigDigest: r.sig_digest, prevHash: r.prev_hash, entryHash: r.entry_hash,
});

export class ReceiptStore implements SubmitStore {
  protected readonly db: D1Like;
  constructor(db: D1Like) {
    this.db = db;
  }

  private initialized?: Promise<void>;
  init(): Promise<void> {
    return this.initialized ??= this.db.batch(RECEIPT_SCHEMA.map(sql => this.db.prepare(sql))).then(
      () => undefined, error => { this.initialized = undefined; throw error; },
    );
  }

  async head() {
    await this.init();
    const r = await this.db.prepare("SELECT seq, entry_hash, received_at FROM sub_receipts ORDER BY seq DESC LIMIT 1")
      .first<{ seq: number; entry_hash: string; received_at: string }>();
    return r ? { seq: Number(r.seq), hash: r.entry_hash, receivedAt: r.received_at } : { seq: 0, hash: ZERO };
  }
  async receiptHash(seq: number) {
    await this.init();
    const r = await this.db.prepare("SELECT entry_hash FROM sub_receipts WHERE seq = ?").bind(seq).first<{ entry_hash: string }>();
    return r ? r.entry_hash : null;
  }
  async firstReceipts(files: { sha256: string; path: string }[], by: { handle: string; live: boolean }) {
    await this.init();
    const out = new Map<string, { seq: number; handle: string; landed: boolean }>();
    // only the (hash, path) pairs asked about, joined to a VALUES list: a hash sent at many paths (its claims and
    // receipts at all of them) is never read whole. sub_taken is keyed by (sha256, path); the receipts are looked up by
    // path (sub_receipts_path: a path has few receipts), not by hash (one hash may have thousands). 45 pairs a statement
    // (2 parameters each, under D1's 100).
    const pairs = [...new Map(files.map((f) => [takenKey(f.sha256, f.path), f])).values()];
    for (let i = 0; i < pairs.length; i += 45) {
      const chunk = pairs.slice(i, i + 45), vals = chunk.map(() => "(?, ?)").join(","), args = chunk.flatMap((f) => [f.sha256, f.path]);
      const r = await this.db.prepare(
        `SELECT t.sha256, t.path, t.seq, t.handle, q.state FROM (VALUES ${vals}) AS v
         JOIN sub_taken t ON t.sha256 = v.column1 AND t.path = v.column2 LEFT JOIN sub_queue q ON q.seq = t.seq`,
      ).bind(...args).all<{ sha256: string; path: string; seq: number; handle: string; state: string | null }>();
      for (const row of r.results) out.set(takenKey(row.sha256, row.path), { seq: Number(row.seq), handle: row.handle, landed: row.state === "landed" || row.state === "accepted" });
      if (by.live) continue;
      // shadow: the sender's own earlier receipt of the same file is "already received" (a resend adds nothing); it
      // claims nothing, so no one else's file is kept out by it
      const own = await this.db.prepare(
        `SELECT r.sha256, r.path, MIN(r.seq) AS seq, r.handle FROM (VALUES ${vals}) AS v
         JOIN sub_receipts r INDEXED BY sub_receipts_path ON r.path = v.column2 AND r.sha256 = v.column1
         WHERE r.handle = ? COLLATE NOCASE GROUP BY r.sha256, r.path`,
      ).bind(...args, by.handle).all<{ sha256: string; path: string; seq: number; handle: string }>();
      for (const row of own.results) {
        const k = takenKey(row.sha256, row.path);
        if (!out.has(k)) out.set(k, { seq: Number(row.seq), handle: row.handle, landed: false });
      }
    }
    return out;
  }
  async recent(handle: string, sinceIso: string) {
    await this.init();
    const r = await this.db.prepare(
      "SELECT COUNT(*) AS n, COALESCE(SUM(files), 0) AS f FROM sub_submissions WHERE handle = ? COLLATE NOCASE AND received_at >= ?",
    ).bind(handle, sinceIso).first<{ n: number; f: number }>();
    return { submissions: Number(r?.n ?? 0), files: Number(r?.f ?? 0) };
  }
  async hasNonce(handle: string, nonce: string) {
    await this.init();
    return Boolean(await this.db.prepare("SELECT 1 AS x FROM sub_nonces WHERE handle = ? AND nonce = ?").bind(handle, nonce).first());
  }
  async reserve(handle: string, hold: Hold, bytes: number, now: Date, l: ReserveLimits): Promise<ReserveResult> {
    await this.init();
    const nowIso = now.toISOString(), stale = "key = ?1 AND state = 'held' AND at < ?2";
    // ONE batch (a transaction; D1 runs a database's writes one at a time) that decides and writes: the handle's
    // submissions this hour (committed, plus reservations still held: requests in flight), its bytes today, and the
    // site's bytes today from the hourly totals (sub_reserve_hours: at most 25 rows read, however many reservations).
    // A key held by a request that never finished (stale) is given back first, so the same manifest can take it.
    const out = await this.db.batch([
      this.db.prepare("DELETE FROM sub_reserve WHERE at < ?").bind(l.sinceDay),
      this.db.prepare("DELETE FROM sub_reserve_hours WHERE hour < substr(?, 1, 13)").bind(l.sinceDay),
      this.db.prepare(
        `UPDATE sub_reserve_hours SET bytes = bytes - (SELECT bytes FROM sub_reserve WHERE ${stale})
         WHERE hour = (SELECT substr(at, 1, 13) FROM sub_reserve WHERE ${stale})`,
      ).bind(hold.key, l.staleBefore),
      this.db.prepare(`DELETE FROM sub_reserve WHERE ${stale}`).bind(hold.key, l.staleBefore),
      this.db.prepare(
        `INSERT OR IGNORE INTO sub_reserve (key, token, handle, at, bytes, state) SELECT ?1, ?2, ?3, ?4, ?5, 'held'
         WHERE (SELECT COUNT(*) FROM sub_submissions WHERE handle = ?3 COLLATE NOCASE AND received_at >= ?6)
             + (SELECT COUNT(*) FROM sub_reserve WHERE handle = ?3 AND at >= ?6 AND state = 'held') < ?8
           AND (SELECT COALESCE(SUM(bytes), 0) FROM sub_reserve WHERE handle = ?3 AND at >= ?7) + ?5 <= ?9
           AND (SELECT COALESCE(SUM(bytes), 0) FROM sub_reserve_hours WHERE hour >= substr(?7, 1, 13)) + ?5 <= ?10`,
      ).bind(hold.key, hold.token, handle, nowIso, bytes, l.sinceHour, l.sinceDay, l.perHour, l.bytesPerDay, l.siteBytesPerDay),
      this.db.prepare(
        `INSERT INTO sub_reserve_hours (hour, bytes) SELECT substr(?1, 1, 13), ?2
         WHERE EXISTS (SELECT 1 FROM sub_reserve WHERE key = ?3 AND token = ?4)
         ON CONFLICT (hour) DO UPDATE SET bytes = bytes + excluded.bytes`,
      ).bind(nowIso, bytes, hold.key, hold.token),
      // what every request in flight may still write (this one included): their files are not in the database yet
      this.db.prepare("SELECT COALESCE(SUM(bytes), 0) AS held FROM sub_reserve WHERE state = 'held'"),
    ]);
    if (changes(out[4]) > 0) {
      // the hard cap: the database's size as D1 reports it after this batch (meta.size_after), plus what the
      // reservations held now (this one's and those of requests in flight, counted in the same transaction) may still
      // add. Past it nothing more is received, whatever the daily budgets allow. Of two requests near the cap, the later
      // batch sees the earlier one held or committed, so together they never pass it (both may be refused).
      // Fail closed: no size from D1 (no statement's meta.size_after a number) or no total of what is held, and the
      // cap cannot be checked, so nothing is received. The size is the largest any statement of the batch reports.
      // (numbers only: Number(null) would be 0, a size that skips the cap)
      const num = (v: unknown) => (typeof v === "number" && Number.isFinite(v) ? v : NaN);
      const sizes = (out as { meta?: { size_after?: unknown } }[]).map((r) => num(r?.meta?.size_after)).filter(Number.isFinite);
      const size = sizes.length ? Math.max(...sizes) : NaN;
      const held = num((out[6] as { results?: { held?: unknown }[] } | null)?.results?.[0]?.held);
      const refuse = !Number.isFinite(size) || !Number.isFinite(held) ? "size_unknown" : size + held > l.dbMaxBytes ? "db_full" : null;
      if (refuse) {
        // given back; if that fails too, the row lapses (counted, never stored) and the refusal stands
        try { await this.unreserve(hold); } catch { /* the refusal stands */ }
        return refuse;
      }
      return "ok";
    }
    // refused: say why (reads only; the decision above stands)
    const cur = await this.db.prepare("SELECT state FROM sub_reserve WHERE key = ?").bind(hold.key).first<{ state: string }>();
    if (cur?.state === "done") return "replay";
    if (cur) return "in_progress";   // (a stale one was given back above)
    const n = await this.db.prepare(
      `SELECT (SELECT COUNT(*) FROM sub_submissions WHERE handle = ?1 COLLATE NOCASE AND received_at >= ?2)
            + (SELECT COUNT(*) FROM sub_reserve WHERE handle = ?1 AND at >= ?2 AND state = 'held') AS hour,
         (SELECT COALESCE(SUM(bytes), 0) FROM sub_reserve WHERE handle = ?1 AND at >= ?3) AS mine`,
    ).bind(handle, l.sinceHour, l.sinceDay).first<{ hour: number; mine: number }>();
    if (Number(n?.hour ?? 0) >= l.perHour) return "hour";
    if (Number(n?.mine ?? 0) + bytes > l.bytesPerDay) return "handle_bytes";
    return "site_bytes";
  }
  /** Gives back a reservation this request (its token) still holds, and its bytes in the hourly totals. */
  async unreserve(hold: Hold) {
    await this.init();
    const mine = "key = ?1 AND token = ?2 AND state = 'held'";
    await this.db.batch([
      this.db.prepare(
        `UPDATE sub_reserve_hours SET bytes = bytes - (SELECT bytes FROM sub_reserve WHERE ${mine})
         WHERE hour = (SELECT substr(at, 1, 13) FROM sub_reserve WHERE ${mine})`,
      ).bind(hold.key, hold.token),
      this.db.prepare(`DELETE FROM sub_reserve WHERE ${mine}`).bind(hold.key, hold.token),
    ]);
  }

  protected insertBlob(b: Blob) {
    return this.db.prepare("INSERT OR IGNORE INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, ?, ?)")
      .bind(b.sha256, b.gitBlob, b.size, b.content);
  }

  async commit(sub: SubmissionRow, nonce: string, receipts: Receipt[], limits: CommitLimits, blobs: Blob[], hold: Hold): Promise<"ok" | "conflict" | "replay" | "quota" | "lost" | "blob_store"> {
    await this.init();
    const stmts = [
      // first, this request's reservation (its token, still held): else the transaction fails and nothing is written
      this.db.prepare(
        "INSERT OR REPLACE INTO sub_guard (id, ok) VALUES (2, (SELECT COUNT(*) FROM sub_reserve WHERE key = ? AND token = ? AND state = 'held'))",
      ).bind(hold.key, hold.token),
      this.db.prepare("UPDATE sub_reserve SET state = 'done' WHERE key = ? AND token = ?").bind(hold.key, hold.token),
      // the new files, in the same transaction as the receipts that name them: a refused commit (the limits, a replay, a
      // moved chain) leaves none behind. One statement per file, each value under D1's 2 MB (LIMITS.fileBytes)
      ...blobs.map(b => this.insertBlob(b)),
      this.db.prepare("INSERT INTO sub_nonces (handle, nonce) VALUES (?, ?)").bind(sub.handle, nonce),
      this.db.prepare(
        `INSERT INTO sub_submissions (id, handle, received_at, agent, model, manifest, signature, key_type, files, accepted, state, rejected)
         VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)`,
      ).bind(sub.id, sub.handle, sub.receivedAt, sub.agent, sub.model, sub.manifest, sub.signature, sub.keyType, sub.files, sub.accepted, sub.state, JSON.stringify(sub.rejected)),
      // seq is the primary key: if another submission took the next numbers since head() was read, this whole batch
      // fails and the caller re-reads the head and seals its receipts again; so every receipt names the hash before it
      ...receipts.map((r) => this.db.prepare(
        `INSERT INTO sub_receipts (seq, received_at, handle, path, git_blob, sha256, submission, sig_digest, prev_hash, entry_hash)
         VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)`,
      ).bind(r.seq, r.receivedAt, r.handle, r.path, r.gitBlob, r.sha256, r.submission, r.sigDigest, r.prevHash, r.entryHash)),
      // live: the claims (a file another submission receipted meanwhile fails the whole transaction, decided again by
      // the caller); a shadow receipt claims nothing
      ...(sub.state === "live" ? receipts.map((r) => this.db.prepare(
        "INSERT INTO sub_taken (sha256, path, seq, handle) VALUES (?, ?, ?, ?)",
      ).bind(r.sha256, r.path, r.seq, r.handle)) : []),
      // Each live receipt must enter the queue in this transaction.
      ...(sub.state === "live" ? receipts.map((r) => this.db.prepare(
        "INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (?, ?, 'queued', ?)",
      ).bind(r.seq, r.submission, sub.receivedAt)) : []),
      // the limits, counted inside the transaction (this submission included)
      this.db.prepare(
        `INSERT OR REPLACE INTO sub_guard (id, ok) VALUES (1,
           (SELECT COUNT(*) FROM sub_submissions WHERE handle = ? COLLATE NOCASE AND received_at >= ?) <= ?
           AND (SELECT COALESCE(SUM(files), 0) FROM sub_submissions WHERE handle = ? COLLATE NOCASE AND received_at >= ?) <= ?)`,
      ).bind(sub.handle, limits.sinceHour, limits.perHour, sub.handle, limits.sinceDay, limits.perDay),
    ];
    try {
      await this.db.batch(stmts);
    } catch {
      // the same manifest committed meanwhile (its nonce is there now), the limits, or the chain moved: try again
      if (await this.hasNonce(sub.handle, nonce)) return "replay";
      const held = await this.db.prepare("SELECT 1 AS x FROM sub_reserve WHERE key = ? AND token = ? AND state = 'held'").bind(hold.key, hold.token).first();
      if (!held) return "lost";
      const h = await this.recent(sub.handle, limits.sinceHour), d = await this.recent(sub.handle, limits.sinceDay);
      if (h.submissions + 1 > limits.perHour || d.files + sub.files > limits.perDay) return "quota";
      return "conflict";
    }
    return "ok";
  }

  async receiptsAfter(after: number, limit: number): Promise<Receipt[]> {
    await this.init();
    const r = await this.db.prepare("SELECT * FROM sub_receipts WHERE seq > ? ORDER BY seq LIMIT ?").bind(after, limit).all<ReceiptRow>();
    return r.results.map(toReceipt);
  }

  protected async submissionHeader(id: string) {
    await this.init();
    return this.db.prepare(
      // the signed manifest and its signature are public: anyone can check the receipts' signer (lib/submitcore.ts)
      "SELECT id, handle, received_at, agent, model, key_type, files, accepted, state, rejected, manifest, signature FROM sub_submissions WHERE id = ?",
    ).bind(id).first<Record<string, unknown>>();
  }

  async submission(id: string) {
    const header = await this.submissionHeader(id);
    if (!header) return null;
    const rows = await this.db.prepare(
      `SELECT r.*, q.state, q.reason, q.landed_sha FROM sub_receipts r LEFT JOIN sub_queue q USING(seq)
       WHERE r.submission = ? ORDER BY r.seq`,
    ).bind(id).all<ReceiptRow & {state: string | null; reason: string | null; landed_sha: string | null}>();
    return {
      ...header, rejected: JSON.parse(String(header.rejected ?? "[]")),
      receipts: rows.results.map(r => ({
        ...toReceipt(r),
        ...(r.state && { state: r.state === "claimed" ? "queued" : r.state }),
        ...(r.landed_sha && { landed: r.landed_sha }),
        ...((r.state === "rejected" || r.state === "quarantined") && { reason: r.reason ?? "" }),
      })),
    };
  }
}
