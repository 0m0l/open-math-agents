/**
 * "Credit at hz1 acceptance", SHADOW ONLY: the queue's 'accept' action (app/api/queue, from tools/site_batch.sh after
 * the checking server accepted a claim's files and before they land) records, per file, what the live path WOULD decide
 * if a file accepted by the checking server were credited then, without changing anything else: it writes the table
 * sub_accept (and its outcome cursor, sub_accept_fill) and nothing more. No sub_queue state, no credit, no receipt, no claim order, no points is read for writing
 * or changed; nothing reads sub_accept but people comparing it with what landed.
 *
 * On only while the Worker variable OMA_ACCEPT_SHADOW is "1" (default "0": the action answers 404 accept_shadow_disabled).
 * LIVE (OMA_ACCEPT_CREDIT "1", default "0", only with the owner's and Julian's go): the same evaluation, and a file it
 * would credit (a production-key receipt, never hz1-test*) is made final in the same batch (AcceptDeps.live: lib/
 * submitstore.ts acceptCreditStmts); everything above holds for the shadow, and for any file the live path leaves alone.
 *
 * Per file, in ONE D1 transaction (one INSERT ... SELECT per file, all in one batch, the answer read in the same batch),
 * the refuse reasons (would_credit = 1 when there is none; refuse_reason: ALL of them, comma-joined, never just the first;
 * would_credit_sans_ledger = 1 when there is none but the PR ledger's, earlier_pr, pr_merged_unsynced and pr_ledger_unknown (ACCEPT_LEDGER_REASONS):
 * what would happen with the ledger check excluded, the shadow's useful number while the ledger cannot be read):
 *   unsigned, malformed, not_canonical, test_key, unknown_key, key_mismatch, bad_sig, bad_version, bad_alg, expired,
 *   receipt_mismatch    (lib/hzreceipt.ts: the receipt; a missing one is 'unsigned' and the file is still evaluated on
 *                       the lane's fields; a refused receipt's fields are never used, the lane's are)
 *   not_accepted        the verdict (the receipt's, else the lane's) is not "accepted"
 *   not_held            the claim does not hold the receipt now (sub_queue: state 'claimed', this claim, lease not over)
 *   path_mismatch, sha_mismatch, blob_mismatch   the file is not the receipt's (sub_receipts)
 *   index_stale         the site's index of main cannot be used now (lib/submitstore.ts mainUsable's rules)
 *   env_commit_unknown  env_commit (the receipt's: the main hz1 checked against) is not shown to be an ancestor of (or
 *                       equal to) the commit of main the site's index describes (main_sync.commit_sha, what the queue's
 *                       main_state answers): equal to it, or the lane's attestation envOnMain {env, main} (git merge-base
 *                       --is-ancestor env main, run by the lane) naming exactly this env_commit and that commit. Julian's
 *                       rule (18 Dec 2026): never equality with snapshot_commit (hz1 reuses a snapshot whose trees match)
 *   prereq_changed      a prerequisite's blob (when given) is not the index's blob of that path now (main_files)
 *   prereq_unverifiable prerequisites given, but the index has no commit loaded (nothing to read the blobs from)
 *   prereq_unreadable   the prerequisites given cannot be read as {path: blob}
 *   prereqs_unknown     no prerequisites given (null or absent: lts-check could not resolve the imports with
 *                       certainty), which is never taken as "none"; [] (truly none) is fine
 *   checker_unknown     an accepted receipt whose checker_sha256 is null (a receipt rejected before the checker ran
 *                       carries null engine, parity and checker_sha256: fine there, never for an accept)
 *   path_landed         another receipt of the same path is landed or accepted (the live path would not credit this one as new)
 *   earlier_outstanding a lower receipt of the same path is still queued or claimed (the live path would defer)
 *   earlier_pr          the PR intake ledger (merger_handoff.pr_ingest_pending, filing_at: the writer Postgres; its D1 copy,
 *                       pr_ledger_g) has an open pull request on the path filed at or before this receipt was received
 *                       (filing order across lanes). The owner's decision (18 Dec 2026, final; the only behaviour, no
 *                       switch): the EARLIER filing wins, so such a file is never credited at acceptance and stays on the
 *                       normal landing path
 *   pr_merged_unsynced  a pull request on the path merged (the ledger's merged_at) and the site's index of main has not
 *                       passed that merge yet (main_sync's own commit observed more than a minute after it): main_sync can
 *                       lag up to 30 min, and a merged path is a barrier until the index shows it (review P1-2)
 *   pr_ledger_unknown   that ledger cannot be read as complete for this receipt: no seed of it finished (a generation:
 *                       sub_meta 'pr_ledger_gen'), its through_at more than 60 min behind now, or BEFORE the receipt was
 *                       received (freshness is not coverage: a pull request filed after through_at is not in it; review
 *                       P1-1); never credited without it
 * The ledger is read in the same D1 transaction as the row, after the receipt's signature was checked (review P1-1).
 *   not_admitted        the lane did not say its own landing rules admit the file now (admit "ok": a replacement keeps
 *                       main's -- Credit: and -- Source: lines, the proof admission rules are unchanged, a new proof's
 *                       statement is not flagged in review, no land audit stop: tools/site_batch.sh accept_admit, the rules
 *                       plan() applies before a landing; review P1-4)
 *   prereqs_too_many    more than ACCEPT_MAX_PREREQS prerequisites (never cut: review P1-7)
 * snapshot_commit is stored only (hz1 reuses a snapshot whose tools/, data/, statements/ and reductions/ trees match
 * env_commit's; it is never compared with main): env_commit is judged as above, and every prerequisite's blob against
 * main_files. lts_check_commit is stored as given (its real value only at go-live).
 *
 * The shadow comparison: each row's real outcome (the receipt landed at a sha, or rejected) is recorded in outcome* by the
 * next accept calls (ACCEPT_OUTCOME_FILL: at most ACCEPT_FILL_WINDOW open rows a call, from a cursor) and, live, read by the view sub_accept_vs_outcome; acceptSummary counts the
 * disagreements by reason (the queue's 'accept_summary' action) and the mirror's lag.
 *
 * Kill switch (OMA_ACCEPT_KILL "1", or the D1 row sub_meta 'accept_kill' a runner re-check mismatch writes:
 * acceptRecheckStmts): no accept write at all, the mirror's actions refused; rows already credited stay credited.
 * No imports of values (types only), so node --test runs it against node:sqlite.
 */
import type { D1Like, D1Stmt } from "@/lib/submitstore";
import type { ReceiptCheck } from "@/lib/hzreceipt";

/** The table (also migrations/submissions/0002_sub_accept.sql; created here on first use only while the flag is on). */
export const ACCEPT_SCHEMA = [
  `CREATE TABLE IF NOT EXISTS sub_accept (seq INTEGER PRIMARY KEY, claim TEXT, path TEXT NOT NULL, sha256 TEXT NOT NULL,
     git_blob TEXT, env_commit TEXT, lts_check_commit TEXT, toolchain TEXT, prereqs TEXT NOT NULL DEFAULT '[]',
     bytes INTEGER, job_id TEXT, attempt INTEGER, failed_check TEXT,
     record TEXT, verdict_sig TEXT, key_id TEXT, sig_ok INTEGER NOT NULL DEFAULT 0, accepted_at TEXT NOT NULL,
     updated_at TEXT NOT NULL, seen INTEGER NOT NULL DEFAULT 1, would_credit INTEGER NOT NULL, would_credit_sans_ledger INTEGER NOT NULL, refuse_reason TEXT,
     mirror_sha TEXT, mirror_state TEXT, mirror_at TEXT, checker_sha256 TEXT, snapshot_commit TEXT,
     outcome TEXT, outcome_sha TEXT, outcome_reason TEXT, outcome_at TEXT, recheck TEXT, recheck_at TEXT)`,
  `CREATE INDEX IF NOT EXISTS sub_accept_at ON sub_accept (accepted_at)`,
  `CREATE INDEX IF NOT EXISTS sub_accept_open ON sub_accept (seq) WHERE outcome IS NULL`,
  // (the mirror's work list and the holds: the rows credited at acceptance whose mirror is not done; also migration 0005)
  `CREATE INDEX IF NOT EXISTS sub_accept_mirror_pending ON sub_accept (seq) WHERE mirror_state = 'pending'`,
  // (ACCEPT_OUTCOME_FILL's cursor: the last seq of the previous window, 0 to start a pass; also migration 0005)
  `CREATE TABLE IF NOT EXISTS sub_accept_fill (k INTEGER PRIMARY KEY CHECK (k = 1), after INTEGER NOT NULL)`,
  // the shadow's decision next to what really happened (landed at a sha, or rejected); agree (and agree_sans_ledger, the
  // same for would_credit_sans_ledger) NULL while undecided or credited at acceptance (no other outcome to compare with)
  `CREATE VIEW IF NOT EXISTS sub_accept_vs_outcome AS
     SELECT a.seq, a.path, a.would_credit, a.would_credit_sans_ledger, a.refuse_reason, a.accepted_at,
       COALESCE(a.outcome, CASE WHEN q.state IN ('landed', 'rejected') THEN q.state END) AS outcome,
       COALESCE(a.outcome_sha, CASE WHEN q.state = 'landed' THEN q.landed_sha END) AS outcome_sha,
       CASE COALESCE(a.outcome, CASE WHEN q.state IN ('landed', 'rejected') THEN q.state END)
         WHEN 'landed' THEN a.would_credit = 1 WHEN 'rejected' THEN a.would_credit = 0 END AS agree,
       CASE COALESCE(a.outcome, CASE WHEN q.state IN ('landed', 'rejected') THEN q.state END)
         WHEN 'landed' THEN a.would_credit_sans_ledger = 1 WHEN 'rejected' THEN a.would_credit_sans_ledger = 0 END AS agree_sans_ledger
     FROM sub_accept a LEFT JOIN sub_queue q ON q.seq = a.seq`,
];
/**
 * The real outcome of rows not decided yet, run in every accept batch: never changes anything but sub_accept (and its
 * cursor, the one row of sub_accept_fill). Bounded (Julian's review S1: it scanned every open row on each call): at most
 * ACCEPT_FILL_WINDOW open rows past the cursor (the partial index sub_accept_open), then the cursor moves to the last of
 * the next ACCEPT_FILL_WINDOW rows past it (or back to 0 when fewer remain: a full pass ends), so rows that stay open
 * for long (still queued, or credited at acceptance) never keep the others from being filled. ?1 now.
 */
export const ACCEPT_FILL_WINDOW = 200;
const FILL_CUR = `COALESCE((SELECT after FROM sub_accept_fill WHERE k = 1), 0)`;
export const ACCEPT_OUTCOME_FILL = `UPDATE sub_accept SET outcome = q.state, outcome_sha = q.landed_sha, outcome_reason = substr(q.reason, 1, 300),
     outcome_at = ?1 FROM sub_queue q WHERE q.seq = sub_accept.seq AND sub_accept.outcome IS NULL AND q.state IN ('landed', 'rejected')
     AND sub_accept.seq IN (SELECT seq FROM sub_accept WHERE outcome IS NULL AND seq > ${FILL_CUR} ORDER BY seq LIMIT ${ACCEPT_FILL_WINDOW})`;
export const ACCEPT_FILL_ADVANCE = `INSERT INTO sub_accept_fill (k, after) SELECT 1,
     CASE WHEN COUNT(*) < ${ACCEPT_FILL_WINDOW} THEN 0 ELSE MAX(seq) END
     FROM (SELECT seq FROM sub_accept WHERE seq > ${FILL_CUR} ORDER BY seq LIMIT ${ACCEPT_FILL_WINDOW}) WHERE true
   ON CONFLICT (k) DO UPDATE SET after = excluded.after`;
/** The kill switch's D1 row (sub_meta k): written by a runner re-check mismatch, removed by an operator only. */
export const ACCEPT_KILL_KEY = "accept_kill";
export const ACCEPT_MAX_FILES = 200;
const HEX40 = /^[0-9a-f]{40}$/, HEX64 = /^[0-9a-f]{64}$/;
const PATH_RE = /^(proofs|reductions|statements)\/[A-Za-z0-9_.'-]+\.lean$/;   // (lib/submitcore.ts PATH_SHAPE_RE)
// a prerequisite's path (a module of main may sit in a folder; never "..")
const PRE_RE = /^(proofs|reductions|statements)\/(?:[A-Za-z0-9_'-][A-Za-z0-9_.'-]*\/){0,8}[A-Za-z0-9_.'-]+\.lean$/;

export type AcceptFile = {
  seq: number; path: string; sha256: string; gitBlob: string | null; envCommit: string | null; ltsCheckCommit: string | null;
  toolchain: string | null; prereqs: unknown; verdict: string | null; receipt: unknown; snapshotCommit: string | null;
  bytes: number | null; jobId: string | null; attempt: number | null; failedCheck: string | null;
  /** the lane's attestation that env commit `env` is an ancestor of (or equal to) main commit `main` (null: none) */
  envOnMain: { env: string; main: string } | null;
  /** the lane's own landing rules on the file now: "ok", else why not (null: not said: refused 'not_admitted') */
  admit: string | null;
};
export type AcceptResult = { seq: number; wouldCredit: boolean; wouldCreditSansLedger: boolean; refuse: string[]; sigOk: boolean; credited: boolean };
/** The PR intake ledger's reasons: left out of would_credit_sans_ledger (and of acceptSummary's sansLedger). */
export const ACCEPT_LEDGER_REASONS = ["earlier_pr", "pr_merged_unsynced", "pr_ledger_unknown"] as const;
/** At most this many prerequisites a file (more: prereqs_too_many, never cut). */
export const ACCEPT_MAX_PREREQS = 100;

export function acceptShadowOn(v: unknown): boolean { return String(v ?? "").trim() === "1"; }
/** OMA_ACCEPT_CREDIT, the LIVE switch (default off; the owner's and Julian's go): "1" only. */
export const acceptCreditOn = acceptShadowOn;

const str = (v: unknown, max = 200) => (typeof v === "string" && v.length <= max ? v : null);
/** The action's files: null when the list is not one (400); each file needs seq, path and sha256 of the right shapes. */
export function parseAcceptFiles(v: unknown): AcceptFile[] | null {
  if (!Array.isArray(v) || !v.length || v.length > ACCEPT_MAX_FILES) return null;
  const out: AcceptFile[] = [], seen = new Set<number>();
  for (const x of v) {
    if (!x || typeof x !== "object" || Array.isArray(x)) return null;
    const f = x as Record<string, unknown>;
    if (!Number.isSafeInteger(f.seq) || (f.seq as number) <= 0 || seen.has(f.seq as number)) return null;
    if (typeof f.path !== "string" || !PATH_RE.test(f.path) || typeof f.sha256 !== "string" || !HEX64.test(f.sha256)) return null;
    seen.add(f.seq as number);
    const tc = typeof f.toolchain === "string" ? f.toolchain : f.toolchain && typeof f.toolchain === "object" ? JSON.stringify(f.toolchain) : null;
    out.push({
      seq: f.seq as number, path: f.path, sha256: f.sha256,
      gitBlob: typeof f.gitBlob === "string" && HEX40.test(f.gitBlob) ? f.gitBlob : null,
      envCommit: typeof f.envCommit === "string" && HEX40.test(f.envCommit) ? f.envCommit : null,
      snapshotCommit: typeof f.snapshotCommit === "string" && HEX40.test(f.snapshotCommit) ? f.snapshotCommit : null,
      ltsCheckCommit: str(f.ltsCheckCommit, 64), toolchain: tc && tc.length <= 500 ? tc : null,
      prereqs: f.prereqs ?? null, verdict: str(f.verdict, 40), receipt: f.receipt ?? null,
      bytes: Number.isSafeInteger(f.bytes) ? (f.bytes as number) : null, jobId: str(f.jobId, 100),
      attempt: Number.isSafeInteger(f.attempt) ? (f.attempt as number) : null, failedCheck: str(f.failedCheck, 100),
      envOnMain: envOnMainOf(f.envOnMain), admit: str(f.admit, 200),
    });
  }
  return out;
}

function envOnMainOf(v: unknown): { env: string; main: string } | null {
  if (!v || typeof v !== "object" || Array.isArray(v)) return null;
  const o = v as Record<string, unknown>;
  return typeof o.env === "string" && HEX40.test(o.env) && typeof o.main === "string" && HEX40.test(o.main) ? { env: o.env, main: o.main } : null;
}

/** Prerequisites as [{path, blob}] from {path: blob} or [{path, blob}]; null when they cannot be read so. */
export function normPrereqs(v: unknown): { path: string; blob: string }[] | null {
  if (v === null || v === undefined) return null;   // (unknown: the caller says so first, prereqs_unknown)
  const list: [unknown, unknown][] = Array.isArray(v)
    ? v.map((e) => (e && typeof e === "object" ? [(e as Record<string, unknown>).path, (e as Record<string, unknown>).blob] : [null, null]))
    : typeof v === "object" ? Object.entries(v as Record<string, unknown>) : [[null, null]];
  const out: { path: string; blob: string }[] = [];
  for (const [p, b] of list) {
    if (typeof p !== "string" || !PRE_RE.test(p) || p.includes("..") || typeof b !== "string" || !HEX40.test(b)) return null;
    out.push({ path: p, blob: b });
  }
  // (never cut: more than ACCEPT_MAX_PREREQS is refused by the caller, prereqs_too_many; review P1-7)
  return out.sort((a, b) => (a.path < b.path ? -1 : a.path > b.path ? 1 : 0));
}

// One file's row, its reasons computed in SQL from the live tables (read only) and the JS ones (?15), in one statement.
// ?1 seq ?2 claim ?3 path ?4 sha256 ?5 git_blob ?6 env_commit ?7 lts_check_commit ?8 toolchain ?9 prereqs JSON ?10 record
// ?11 sig ?12 key_id ?13 sig_ok ?14 now ?15 JS reasons ("a,b,") ?16 the oldest observation of main still usable
// ?17 bytes ?18 job_id ?19 attempt ?20 failed_check ?21 snapshot_commit ?22 checker_sha256 ?23 the oldest through_at of
// the PR ledger still fresh (now less PR_LEDGER_MAX_LAG_MS) ?24 the main commit the lane attests env_commit (?6)
// is an ancestor of (NULL: none, or an attestation of another env_commit)
const reason = (cond: string, name: string) => `CASE WHEN ${cond} THEN '${name},' ELSE '' END`;
// the PR ledger (pr_ledger_g, below): its complete generation and the time it is complete through
const LEDGER_GEN = `(SELECT v FROM sub_meta WHERE k = 'pr_ledger_gen')`;
const LEDGER_THROUGH = `(SELECT v FROM sub_meta WHERE k = 'pr_ledger_through')`;
/** SQL: the site's index of main has passed a merge at `m` (an ISO time): its own commit (obs_commit = commit_sha,
 *  published, no sync pending) observed on main more than 60 s after it. Anything else: not passed (a barrier). */
export const mergePassed = (m: string) => `EXISTS (SELECT 1 FROM main_sync ms WHERE ms.k = 1 AND ms.commit_sha != '' AND ms.pending IS NULL
  AND ms.obs_commit = ms.commit_sha AND ms.observed_at IS NOT NULL AND julianday(ms.observed_at) > julianday(${m}) + 60.0 / 86400)`;
// (x.r, the reasons comma-joined, without the ledger's: empty when nothing else refuses)
const sansLedger = ACCEPT_LEDGER_REASONS.reduce((e, n) => `replace(${e}, ',${n},', ',')`, "(',' || x.r || ',')");
export const ACCEPT_UPSERT = `INSERT INTO sub_accept (seq, claim, path, sha256, git_blob, env_commit, lts_check_commit, toolchain,
     prereqs, bytes, job_id, attempt, failed_check, record, verdict_sig, key_id, sig_ok, accepted_at, updated_at, seen, would_credit, refuse_reason,
     snapshot_commit, checker_sha256, would_credit_sans_ledger)
   SELECT ?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?17, ?18, ?19, ?20, ?10, ?11, ?12, ?13, ?14, ?14, 1, CASE WHEN x.r = '' THEN 1 ELSE 0 END, NULLIF(x.r, ''), ?21, ?22,
     CASE WHEN trim(${sansLedger}, ',') = '' THEN 1 ELSE 0 END
   FROM (SELECT rtrim(?15 ||
     ${reason("NOT EXISTS (SELECT 1 FROM sub_queue WHERE seq = ?1 AND claim = ?2 AND state = 'claimed' AND claim_until >= ?14)", "not_held")} ||
     ${reason("(SELECT path FROM sub_receipts WHERE seq = ?1) IS NOT ?3", "path_mismatch")} ||
     ${reason("(SELECT sha256 FROM sub_receipts WHERE seq = ?1) IS NOT ?4", "sha_mismatch")} ||
     ${reason("?5 IS NOT NULL AND (SELECT git_blob FROM sub_receipts WHERE seq = ?1) IS NOT ?5", "blob_mismatch")} ||
     ${reason(`NOT EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND commit_sha != '' AND pending IS NULL AND observed_at IS NOT NULL
        AND julianday(observed_at) >= julianday(?16) AND julianday(observed_at) <= julianday(?14) + 60.0 / 86400)`, "index_stale")} ||
     ${reason("?6 IS NULL OR NOT EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND commit_sha != '' AND (commit_sha = ?6 OR commit_sha = ?24))", "env_commit_unknown")} ||
     ${reason(`EXISTS (SELECT 1 FROM json_each(?9) p LEFT JOIN main_files f ON f.path = json_extract(p.value, '$.path')
        AND f.load_gen = (SELECT load_gen FROM main_sync WHERE k = 1) WHERE f.blob IS NOT json_extract(p.value, '$.blob'))`, "prereq_changed")} ||
     ${reason("json_array_length(COALESCE(?9, '[]')) > 0 AND NOT EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND commit_sha != '')", "prereq_unverifiable")} ||
     ${reason("EXISTS (SELECT 1 FROM sub_receipts r JOIN sub_queue q ON q.seq = r.seq WHERE r.path = ?3 AND r.seq != ?1 AND q.state IN ('landed', 'accepted'))", "path_landed")} ||
     ${reason("EXISTS (SELECT 1 FROM sub_receipts r JOIN sub_queue q ON q.seq = r.seq WHERE r.path = ?3 AND r.seq < ?1 AND q.state IN ('queued', 'claimed'))", "earlier_outstanding")} ||
     ${reason(`EXISTS (SELECT 1 FROM pr_ledger_g l WHERE l.gen = ${LEDGER_GEN} AND l.path = ?3 AND l.filing_at IS NOT NULL
        AND julianday(l.filing_at) <= julianday((SELECT received_at FROM sub_receipts WHERE seq = ?1)))`, "earlier_pr")} ||
     ${reason(`EXISTS (SELECT 1 FROM pr_ledger_g l WHERE l.gen = ${LEDGER_GEN} AND l.path = ?3 AND l.merged_at IS NOT NULL AND NOT ${mergePassed("l.merged_at")})`, "pr_merged_unsynced")} ||
     ${reason(`${LEDGER_GEN} IS NULL OR ${LEDGER_THROUGH} IS NULL OR julianday(${LEDGER_THROUGH}) < julianday(?23)
        OR (SELECT received_at FROM sub_receipts WHERE seq = ?1) IS NULL OR julianday(${LEDGER_THROUGH}) < julianday((SELECT received_at FROM sub_receipts WHERE seq = ?1))`, "pr_ledger_unknown")}
   , ',') AS r) x WHERE true
   ON CONFLICT (seq) DO UPDATE SET claim = excluded.claim, path = excluded.path, sha256 = excluded.sha256, git_blob = excluded.git_blob,
     env_commit = excluded.env_commit, lts_check_commit = excluded.lts_check_commit, toolchain = excluded.toolchain,
     prereqs = excluded.prereqs, bytes = excluded.bytes, job_id = excluded.job_id, attempt = excluded.attempt,
     failed_check = excluded.failed_check, record = excluded.record, verdict_sig = excluded.verdict_sig, key_id = excluded.key_id,
     sig_ok = excluded.sig_ok, updated_at = excluded.updated_at, seen = sub_accept.seen + 1, would_credit = excluded.would_credit,
     would_credit_sans_ledger = excluded.would_credit_sans_ledger, refuse_reason = excluded.refuse_reason, snapshot_commit = excluded.snapshot_commit, checker_sha256 = excluded.checker_sha256
   WHERE sub_accept.mirror_state IS NULL`;   // (a row credited at acceptance is final: never re-evaluated)

export type AcceptDeps = {
  /** lib/hzreceipt.ts verifyReceipt with the configured keys bound. */
  verify: (receipt: unknown, expect: { seq: number; path: string; sha256: string }, now: Date) => Promise<ReceiptCheck>;
  /** lib/mainindex.ts MAIN_INDEX_MAX_AGE_MS or the Worker's setting (the door's freshness window). */
  maxAgeMs: number;
  /** OMA_ACCEPT_CREDIT only (else absent: shadow): lib/submitstore.ts acceptCreditStmts, run in the same batch right after
   *  each file's row, so a file is credited at acceptance only on that row's own evaluation. */
  live?: (seq: number, claim: string, now: Date) => D1Stmt[];
  /** The PR ledger's freshness (default PR_LEDGER_MAX_LAG_MS): read in SQL, in the row's own statement. */
  ledgerMaxLagMs?: number;
};

let schemaDone: WeakSet<object> = new WeakSet();
/** sub_accept and its view, once per database per isolate (CREATE ... IF NOT EXISTS). */
export async function ensureAcceptSchema(db: D1Like) {
  if (!schemaDone.has(db as object)) { await db.batch(ACCEPT_SCHEMA.map((s) => db.prepare(s))); schemaDone.add(db as object); }
}
/** (tests: forget which databases have the table) */
export function resetAcceptSchema() { schemaDone = new WeakSet(); }

/**
 * Records the shadow decision for each file of a claim and returns it. Writes sub_accept only. A file the lane sends again
 * (a later wave, a retried call) updates its row (seen + 1, the newest evaluation; accepted_at stays the first).
 */
export async function acceptShadow(db: D1Like, claim: string, files: AcceptFile[], now: Date, deps: AcceptDeps): Promise<AcceptResult[]> {
  await ensureAcceptSchema(db);
  await ensurePrLedgerSchema(db);
  // (the PR ledger: read by each row's own statement, in the batch's transaction, after the receipt was verified)
  const ledgerFrom = new Date(now.getTime() - (deps.ledgerMaxLagMs ?? PR_LEDGER_MAX_LAG_MS)).toISOString();
  const nowIso = now.toISOString(), usableFrom = new Date(now.getTime() - deps.maxAgeMs).toISOString();
  const stmts = [];
  const sigOk = new Map<number, boolean>();
  for (const f of files) {
    const rc = await deps.verify(f.receipt, { seq: f.seq, path: f.path, sha256: f.sha256 }, now);
    const rec = rc.record as Record<string, unknown> | undefined;
    // a good receipt is authoritative for its own fields; else the lane's (still evaluated, but never credited)
    const pick = <T>(k: string, lane: T, ok: (x: unknown) => boolean): T => (rc.ok && rec && ok(rec[k]) ? (rec[k] as T) : lane);
    const envCommit = pick<string | null>("env_commit", f.envCommit, (x) => typeof x === "string" && HEX40.test(x));
    // (a good receipt's snapshot_commit, null included: then env_commit is the commit used)
    const snapshot = rc.ok && rec ? (typeof rec.snapshot_commit === "string" && HEX40.test(rec.snapshot_commit) ? rec.snapshot_commit : null) : f.snapshotCommit;
    const checker = rc.ok && rec ? (typeof rec.checker_sha256 === "string" && HEX64.test(rec.checker_sha256) ? rec.checker_sha256 : null) : null;
    const gitBlob = pick<string | null>("git_blob", f.gitBlob, (x) => typeof x === "string" && HEX40.test(x));
    const lts = pick<string | null>("lts_check_commit", f.ltsCheckCommit, (x) => typeof x === "string" && x.length <= 64);
    const tcRaw = rc.ok && rec && rec.toolchain !== undefined ? rec.toolchain : f.toolchain;
    const toolchain = tcRaw === null || tcRaw === undefined ? null : typeof tcRaw === "string" ? tcRaw.slice(0, 500) : JSON.stringify(tcRaw).slice(0, 500);
    const verdict = rc.ok && rec ? (typeof rec.verdict === "string" ? rec.verdict : null) : f.verdict;
    // (a good receipt's own prereqs, null included: null or absent is unknown, never "none")
    const preRaw = rc.ok && rec ? rec.prereqs : f.prereqs;
    const unknownPre = preRaw === null || preRaw === undefined;
    const tooMany = !unknownPre && typeof preRaw === "object" && (Array.isArray(preRaw) ? preRaw.length : Object.keys(preRaw as object).length) > ACCEPT_MAX_PREREQS;
    const pre = unknownPre || tooMany ? null : normPrereqs(preRaw);
    const js: string[] = [];
    if (!rc.ok) js.push(rc.reason);
    if (verdict !== "accepted") js.push("not_accepted");   // (credit only for an accept: none said, none)
    if (unknownPre) js.push("prereqs_unknown");
    else if (tooMany) js.push("prereqs_too_many");
    else if (pre === null) js.push("prereq_unreadable");
    if (f.admit !== "ok") js.push("not_admitted");
    if (rc.ok && verdict === "accepted" && checker === null) js.push("checker_unknown");
    sigOk.set(f.seq, rc.ok);
    const r = rc as { bytes?: string };
    const sig = f.receipt && typeof f.receipt === "object" ? (f.receipt as Record<string, unknown>) : null;
    stmts.push(db.prepare(ACCEPT_UPSERT).bind(
      f.seq, claim, f.path, f.sha256, gitBlob, envCommit, lts, toolchain, JSON.stringify(pre),
      r.bytes ?? null, typeof sig?.sig === "string" ? sig.sig.slice(0, 200) : null,
      typeof sig?.key_id === "string" ? sig.key_id.slice(0, 64) : null, rc.ok ? 1 : 0, nowIso,
      js.map((x) => `${x},`).join(""), usableFrom,
      pick<number | null>("bytes", f.bytes, (x) => Number.isSafeInteger(x)), pick<string | null>("job_id", f.jobId, (x) => typeof x === "string" && x.length <= 100),
      pick<number | null>("attempt", f.attempt, (x) => Number.isSafeInteger(x)),
      rc.ok && rec ? (typeof rec.failed_check === "string" ? rec.failed_check.slice(0, 100) : null) : f.failedCheck,
      snapshot, checker, ledgerFrom,
      // (the lane's attestation counts only for the env_commit evaluated: a good receipt's own, else the lane's)
      envCommit && f.envOnMain && f.envOnMain.env === envCommit ? f.envOnMain.main : null,
    ));
    if (deps.live) stmts.push(...deps.live(f.seq, claim, now));
  }
  stmts.push(db.prepare(ACCEPT_OUTCOME_FILL).bind(nowIso), db.prepare(ACCEPT_FILL_ADVANCE));
  // (credited: the row is in state 'accepted' now, whether this call or an earlier one made it so: a retry answers the same)
  stmts.push(db.prepare(`SELECT a.seq, a.would_credit, a.would_credit_sans_ledger, a.refuse_reason, q.state FROM sub_accept a LEFT JOIN sub_queue q ON q.seq = a.seq
      WHERE a.seq IN (SELECT value FROM json_each(?)) ORDER BY a.seq`).bind(JSON.stringify(files.map((f) => f.seq))));
  const res = (await db.batch(stmts)) as { results?: { seq: number; would_credit: number; would_credit_sans_ledger: number; refuse_reason: string | null; state: string | null }[] }[];
  return (res.at(-1)?.results ?? []).map((x) => ({
    seq: Number(x.seq), wouldCredit: Number(x.would_credit) === 1, wouldCreditSansLedger: Number(x.would_credit_sans_ledger) === 1, refuse: x.refuse_reason ? x.refuse_reason.split(",") : [], sigOk: sigOk.get(Number(x.seq)) ?? false,
    credited: x.state === "accepted",
  }));
}

/**
 * /api/verdict's rule for a receipt (lib/submitcore.ts CreditReceipt) in state 'accepted' (credited at the checking
 * server's acceptance): only while OMA_ACCEPT_CREDIT is on, only with its sub_accept row creditable (would_credit, a
 * verified production receipt) and the commit sent being the receipt's env_commit (the sweep sends it as owed() gives it,
 * in a landing's mergeSha's place). Anything else answers as before: a receipt not landed is refused.
 */
export function acceptedCreditGate(state: string, creditOn: boolean, acc: { envCommit: string | null; creditable: boolean } | null, mergeSha: string):
  { ok: true } | { ok: false; error: string } {
  if (state !== "accepted" || !creditOn) return { ok: false, error: "not_landed" };
  if (!acc || !acc.creditable) return { ok: false, error: "not_creditable" };
  if (!acc.envCommit || acc.envCommit !== mergeSha) return { ok: false, error: "not_landed" };
  return { ok: true };
}

/**
 * Whether any receipt credited at acceptance is not mirrored yet (sub_accept mirror_state 'pending': the partial index
 * sub_accept_mirror_pending, one row read). No table: false (never on). Unreadable: true (fail closed: the paths held).
 * A false answer is kept per isolate for ACCEPT_UNMIRRORED_TTL_MS: with OMA_ACCEPT_CREDIT off no row becomes pending, and
 * with it on the holds are on anyway; a true one is read again each time (a hold never outlives its mirror by more).
 */
export const ACCEPT_UNMIRRORED_TTL_MS = 60_000;
let unmirroredNone: WeakMap<object, number> = new WeakMap();
export async function acceptUnmirroredExist(db: D1Like, now = Date.now()): Promise<boolean> {
  const at = unmirroredNone.get(db as object);
  if (at !== undefined && now - at < ACCEPT_UNMIRRORED_TTL_MS) return false;
  try {
    const r = await db.prepare("SELECT 1 AS x FROM sub_accept WHERE mirror_state = 'pending' LIMIT 1").first<{ x: number }>();
    if (r) return true;
  } catch (e) {
    if (!/no such table/i.test(String(e))) return true;
  }
  unmirroredNone.set(db as object, now);
  return false;
}
/** (tests: forget the answers kept) */
export function resetAcceptUnmirrored() { unmirroredNone = new WeakMap(); }
/** The kill switch as D1 holds it (sub_meta 'accept_kill'): its record, or null. Unreadable: killed (fail closed). */
export async function acceptKillRecord(db: D1Like): Promise<string | null> {
  try {
    const r = await db.prepare("SELECT v FROM sub_meta WHERE k = ?").bind(ACCEPT_KILL_KEY).first<{ v: string }>();
    return r ? String(r.v) : null;
  } catch { return "unreadable"; }
}

/**
 * A runner's re-check of files credited (or that would be credited) at acceptance (the queue's 'recheck' action; the lane
 * re-checks about one accept in N through its own checking path when its RECHECK_ONE_IN=N, default 0: none; 100 meant;
 * tools/site_batch_remote.sh r_verdict, tools/site_batch.sh recheck_report): each result is stored on its row
 * (recheck ok|mismatch); ONE mismatch writes the kill switch's D1 row (sub_meta 'accept_kill': what, when) in the same
 * batch, so every later accept write and mirror call is refused until an operator removes it. Never a credit, a state
 * or points. Returns whether the switch is now set.
 */
export async function acceptRecheck(db: D1Like, items: { seq: number; match: boolean; detail: string }[], now: Date): Promise<{ killed: boolean; results: { seq: number; ok: boolean }[] }> {
  await ensureAcceptSchema(db);
  const nowIso = now.toISOString(), stmts: D1Stmt[] = [];
  for (const it of items) {
    stmts.push(db.prepare("UPDATE sub_accept SET recheck = ?2, recheck_at = ?3 WHERE seq = ?1").bind(it.seq, it.match ? "ok" : "mismatch", nowIso));
    if (!it.match) {
      stmts.push(db.prepare("INSERT OR IGNORE INTO sub_meta (k, v) VALUES (?1, ?2)")
        .bind(ACCEPT_KILL_KEY, JSON.stringify({ at: nowIso, seq: it.seq, why: "runner re-check mismatch", detail: it.detail.slice(0, 300) })));
    }
  }
  stmts.push(db.prepare("SELECT seq FROM sub_accept WHERE seq IN (SELECT value FROM json_each(?))").bind(JSON.stringify(items.map((x) => x.seq))));
  const res = (await db.batch(stmts)) as { results?: { seq: number }[] }[];
  const known = new Set((res.at(-1)?.results ?? []).map((x) => Number(x.seq)));
  return { killed: (await acceptKillRecord(db)) !== null, results: items.map((x) => ({ seq: x.seq, ok: known.has(x.seq) })) };
}

/**
 * The shadow's accuracy before going live (the queue's 'accept_summary' action; read only): rows decided (landed or
 * rejected), how many agree (would_credit and landed, or refused and rejected), the disagreements by refuse reason
 * (refused but landed: each of its reasons once; would credit but rejected: 'would_credit'), the rows still undecided,
 * and the mirror's lag (accepted_at -> mirror_at: done rows' median and largest, pending rows' count and oldest).
 * sansLedger: the same agreement for would_credit_sans_ledger (the PR ledger's reasons left out, ACCEPT_LEDGER_REASONS;
 * its byReason without them), and wouldCredit / wouldCreditSansLedger: how many rows each would credit.
 */
export async function acceptSummary(db: D1Like, now: Date) {
  await ensureAcceptSchema(db);
  const [g, m, pm] = (await db.batch([
    db.prepare(`SELECT would_credit, would_credit_sans_ledger, refuse_reason, outcome, COUNT(*) AS n FROM sub_accept_vs_outcome
      GROUP BY would_credit, would_credit_sans_ledger, refuse_reason, outcome`),
    // (the lag of the newest 5000 mirrored rows; the pending rows counted whole and their oldest read through the partial
    // index sub_accept_mirror_pending: before, the 5000 oldest rows of any state hid a wedged mirror after ~17 h)
    db.prepare(`SELECT accepted_at, mirror_at FROM sub_accept WHERE mirror_state = 'done' ORDER BY seq DESC LIMIT 5000`),
    db.prepare(`SELECT COUNT(*) AS n, MIN(accepted_at) AS oldest FROM sub_accept WHERE mirror_state = 'pending'`),
  ])) as { results?: Record<string, unknown>[] }[];
  let rows = 0, decided = 0, agree = 0, undecided = 0, wouldCredit = 0, wouldCreditSansLedger = 0, agreeSans = 0;
  const byReason: Record<string, number> = {}, byReasonSans: Record<string, number> = {};
  const ledgerReason = new Set<string>(ACCEPT_LEDGER_REASONS);
  for (const x of g.results ?? []) {
    const n = Number(x.n), wc = Number(x.would_credit) === 1, ws = Number(x.would_credit_sans_ledger) === 1, oc = x.outcome as string | null;
    rows += n;
    if (wc) wouldCredit += n;
    if (ws) wouldCreditSansLedger += n;
    if (oc !== "landed" && oc !== "rejected") { undecided += n; continue; }
    decided += n;
    const all = String(x.refuse_reason ?? "").split(",").filter(Boolean);
    if ((oc === "landed") === wc) agree += n;
    else for (const r of wc ? ["would_credit"] : all) byReason[r] = (byReason[r] ?? 0) + n;
    if ((oc === "landed") === ws) agreeSans += n;
    else for (const r of ws ? ["would_credit"] : all.filter((r) => !ledgerReason.has(r))) byReasonSans[r] = (byReasonSans[r] ?? 0) + n;
  }
  const lags: number[] = [];
  for (const x of m.results ?? []) {
    if (typeof x.mirror_at === "string") lags.push(Math.round((Date.parse(x.mirror_at) - Date.parse(String(x.accepted_at))) / 1000));
  }
  const p0 = pm.results?.[0] ?? {};
  const pending = Number(p0.n ?? 0);
  const oldestPendingS = pending && typeof p0.oldest === "string" ? Math.round((now.getTime() - Date.parse(p0.oldest)) / 1000) : null;
  lags.sort((a, b) => a - b);
  return {
    rows, decided, agree, disagree: decided - agree, undecided, byReason, wouldCredit, wouldCreditSansLedger,
    sansLedger: { agree: agreeSans, disagree: decided - agreeSans, byReason: byReasonSans },
    mirror: { done: lags.length, medianLagS: lags.length ? lags[Math.floor(lags.length / 2)] : null, maxLagS: lags.length ? lags[lags.length - 1] : null, pending, oldestPendingS },
  };
}

// --- the PR ledger bridge (gap B) --------------------------------------------------------------------------------------
/**
 * The Worker cannot reach the writer Postgres (merger_handoff.pr_ingest_pending), so a job that can (the ingester,
 * .github/workflows/pr-ingest.yml, or a lane: the queue's 'pr_ledger_put', OIDC) pushes per path the earliest OPEN pull
 * request (filing_at, pr) and the latest MERGE of one (merged_at) into D1, in GENERATIONS (review P1-1: before, the first
 * put, even rows: [] or the first chunk of a seed, made every path it left out read "no open PR"):
 *  - a SEED {seed: {gen, final}}: a full sweep, in chunks of at most PR_LEDGER_MAX_ROWS rows, every chunk with the same
 *    gen (increasing: a gen at or below the complete one is refused) and through_at, the time the sweep's view is
 *    complete through. Its rows are invisible until its LAST chunk (final: true), which makes it the complete
 *    generation (sub_meta 'pr_ledger_gen') and sets 'pr_ledger_through' to its through_at, in one batch. A path with no
 *    row in the complete generation has no open pull request.
 *  - a DELTA (no seed): only once a seed is complete (else 409 pr_ledger_not_seeded); its rows go into the complete
 *    generation (and into a seed under way, so it is not stale when it completes); 'pr_ledger_through' only increases.
 * A row replaces the path's row of its generation only when its put's through_at is later (a late or replayed put never
 * undoes a newer one); a merge not yet passed by the site's index of main (mergePassed) is kept on any later row of the
 * path until it is (review P1-2: the ingester drops a path at merge, main_sync lags up to 30 min).
 * The accept reads it in SQL, in its own transaction (ACCEPT_UPSERT): 'pr_ledger_unknown' while no generation is
 * complete, its through_at is more than PR_LEDGER_MAX_LAG_MS (60 min) behind now, or is before the receipt was received.
 * Old generations' rows are never read again (left in place; nothing deletes them in a batch).
 */
export const PR_LEDGER_SCHEMA = [
  `CREATE TABLE IF NOT EXISTS pr_ledger_g (gen TEXT NOT NULL, path TEXT NOT NULL, filing_at TEXT, pr INTEGER, merged_at TEXT,
     through_at TEXT NOT NULL, updated_at TEXT NOT NULL, PRIMARY KEY (gen, path)) WITHOUT ROWID`,
];
export const PR_LEDGER_THROUGH_KEY = "pr_ledger_through";
export const PR_LEDGER_GEN_KEY = "pr_ledger_gen";
export const PR_LEDGER_SEED_KEY = "pr_ledger_seed_open";
export const PR_LEDGER_MAX_LAG_MS = 60 * 60_000;
export const PR_LEDGER_MAX_ROWS = 2000;
const GEN_RE = /^[A-Za-z0-9_.:-]{1,64}$/;
let ledgerSchemaDone: WeakSet<object> = new WeakSet();
export async function ensurePrLedgerSchema(db: D1Like) {
  if (!ledgerSchemaDone.has(db as object)) { await db.batch(PR_LEDGER_SCHEMA.map((s) => db.prepare(s))); ledgerSchemaDone.add(db as object); }
}
export function resetPrLedgerSchema() { ledgerSchemaDone = new WeakSet(); }
const isoOk = (x: unknown): x is string => typeof x === "string" && x.length <= 40 && /^\d{4}-\d\d-\d\dT/.test(x) && Number.isFinite(Date.parse(x));
const iso = (x: string) => new Date(Date.parse(x)).toISOString();
export type PrLedgerRow = { path: string; filingAt: string | null; pr: number | null; mergedAt: string | null };
export type PrLedgerPutBody = { throughAt: string; rows: PrLedgerRow[]; seed: { gen: string; final: boolean } | null };
/** The put's body, checked: {through_at, rows: [{path, filing_at, pr, merged_at?}], seed?: {gen, final}} (filing_at
 *  null: none open, pr then ignored unless merged_at; filing_at set: pr a positive integer; merged_at: an ISO time or
 *  null); through_at not more than 5 minutes ahead of now. null: refused. */
export function parsePrLedgerPut(b: Record<string, unknown>, now: Date): PrLedgerPutBody | null {
  if (!isoOk(b.through_at) || Date.parse(b.through_at) > now.getTime() + 5 * 60_000) return null;
  if (!Array.isArray(b.rows) || b.rows.length > PR_LEDGER_MAX_ROWS) return null;
  let seed: PrLedgerPutBody["seed"] = null;
  if (b.seed !== undefined && b.seed !== null) {
    const sd = b.seed as Record<string, unknown>;
    if (typeof sd !== "object" || Array.isArray(sd) || typeof sd.gen !== "string" || !GEN_RE.test(sd.gen) || typeof sd.final !== "boolean") return null;
    seed = { gen: sd.gen, final: sd.final };
  }
  const rows: PrLedgerRow[] = [], seen = new Set<string>();
  for (const x of b.rows as unknown[]) {
    if (!x || typeof x !== "object") return null;
    const r = x as Record<string, unknown>;
    if (typeof r.path !== "string" || !PATH_RE.test(r.path) || seen.has(r.path)) return null;
    seen.add(r.path);
    if (r.merged_at !== undefined && r.merged_at !== null && !isoOk(r.merged_at)) return null;
    const mergedAt = isoOk(r.merged_at) ? iso(r.merged_at) : null;
    if (r.filing_at === null || r.filing_at === undefined) { rows.push({ path: r.path, filingAt: null, pr: null, mergedAt }); continue; }
    if (!isoOk(r.filing_at) || !Number.isSafeInteger(r.pr) || (r.pr as number) <= 0) return null;
    rows.push({ path: r.path, filingAt: iso(r.filing_at), pr: r.pr as number, mergedAt });
  }
  return { throughAt: iso(b.through_at), rows, seed };
}
/**
 * Applies a put in ONE batch (see above). {applied: rows changed, throughAt: the complete generation's, gen, seeded:
 * whether a generation is complete} or {error: pr_ledger_not_seeded (a delta before any seed) | pr_ledger_seed_stale (a
 * seed gen at or below the complete one)}.
 */
export async function prLedgerPut(db: D1Like, put: PrLedgerPutBody, now: Date):
  Promise<{ applied: number; throughAt: string | null; gen: string | null; seeded: boolean } | { error: string }> {
  await ensurePrLedgerSchema(db);
  const nowIso = now.toISOString(), stmts: D1Stmt[] = [];
  const meta = (k: string) => `(SELECT v FROM sub_meta WHERE k = '${k}')`;
  // (a seed's guard: its gen above the complete one; a delta's: a generation complete)
  const guard = put.seed ? `NOT EXISTS (SELECT 1 FROM sub_meta WHERE k = '${PR_LEDGER_GEN_KEY}' AND v >= ?6)` : `${meta(PR_LEDGER_GEN_KEY)} IS NOT NULL`;
  const keepMerge = `CASE WHEN excluded.merged_at IS NOT NULL AND (pr_ledger_g.merged_at IS NULL OR ${mergePassed("pr_ledger_g.merged_at")}
      OR julianday(excluded.merged_at) >= julianday(pr_ledger_g.merged_at)) THEN excluded.merged_at
    WHEN pr_ledger_g.merged_at IS NOT NULL AND NOT ${mergePassed("pr_ledger_g.merged_at")} THEN pr_ledger_g.merged_at ELSE excluded.merged_at END`;
  const upsert = (gen: string) => `INSERT INTO pr_ledger_g (gen, path, filing_at, pr, merged_at, through_at, updated_at)
      SELECT ${gen}, ?1, ?2, ?3, ?7, ?4, ?5 WHERE ${guard} AND ${gen} IS NOT NULL
    ON CONFLICT (gen, path) DO UPDATE SET filing_at = excluded.filing_at, pr = excluded.pr, merged_at = ${keepMerge},
      through_at = excluded.through_at, updated_at = excluded.updated_at
    WHERE julianday(excluded.through_at) > julianday(pr_ledger_g.through_at)`;
  const gens = put.seed ? ["?6"] : [meta(PR_LEDGER_GEN_KEY), meta(PR_LEDGER_SEED_KEY)];
  for (const r of put.rows) for (const g of gens) {
    stmts.push(db.prepare(upsert(g)).bind(r.path, r.filingAt, r.pr, put.throughAt, nowIso, put.seed?.gen ?? null, r.mergedAt));
  }
  const nRows = stmts.length;
  if (put.seed) {
    if (!put.seed.final) {
      stmts.push(db.prepare(`INSERT INTO sub_meta (k, v) SELECT ?1, ?2 WHERE NOT EXISTS (SELECT 1 FROM sub_meta WHERE k = ?3 AND v >= ?2)
        ON CONFLICT (k) DO UPDATE SET v = excluded.v`).bind(PR_LEDGER_SEED_KEY, put.seed.gen, PR_LEDGER_GEN_KEY));
    } else {
      // the last chunk: the generation complete, through_at its own (whatever the older one's), the seed no longer open
      const ok = `EXISTS (SELECT 1 FROM sub_meta WHERE k = '${PR_LEDGER_SEED_KEY}' AND v = ?2) AND NOT EXISTS (SELECT 1 FROM sub_meta WHERE k = '${PR_LEDGER_GEN_KEY}' AND v >= ?2)`;
      stmts.push(
        db.prepare(`INSERT INTO sub_meta (k, v) SELECT ?1, ?3 WHERE ${ok} ON CONFLICT (k) DO UPDATE SET v = excluded.v`).bind(PR_LEDGER_THROUGH_KEY, put.seed.gen, put.throughAt),
        db.prepare(`INSERT INTO sub_meta (k, v) SELECT ?1, ?2 WHERE ${ok} ON CONFLICT (k) DO UPDATE SET v = excluded.v`).bind(PR_LEDGER_GEN_KEY, put.seed.gen),
        db.prepare("DELETE FROM sub_meta WHERE k = ?1 AND v = ?2 AND EXISTS (SELECT 1 FROM sub_meta WHERE k = ?3 AND v = ?2)").bind(PR_LEDGER_SEED_KEY, put.seed.gen, PR_LEDGER_GEN_KEY),
      );
    }
  } else {
    stmts.push(db.prepare(
      `INSERT INTO sub_meta (k, v) SELECT ?1, ?2 WHERE ${meta(PR_LEDGER_GEN_KEY)} IS NOT NULL
       ON CONFLICT (k) DO UPDATE SET v = excluded.v WHERE julianday(excluded.v) > julianday(sub_meta.v)`,
    ).bind(PR_LEDGER_THROUGH_KEY, put.throughAt));
  }
  stmts.push(db.prepare(`SELECT ${meta(PR_LEDGER_GEN_KEY)} AS gen, ${meta(PR_LEDGER_THROUGH_KEY)} AS through, ${meta(PR_LEDGER_SEED_KEY)} AS seed`));
  // (refused before anything is written when the state says so; the statements' own guards hold if it changed meanwhile)
  const pre = await db.prepare(`SELECT ${meta(PR_LEDGER_GEN_KEY)} AS gen, ${meta(PR_LEDGER_SEED_KEY)} AS seed`).first<{ gen: string | null; seed: string | null }>();
  if (!put.seed && !pre?.gen) return { error: "pr_ledger_not_seeded" };
  if (put.seed && pre?.gen && pre.gen >= put.seed.gen) return { error: "pr_ledger_seed_stale" };
  if (put.seed?.final) {
    // (the seed open, in the same batch, before its final statements: a seed of one chunk too)
    stmts.splice(nRows, 0, db.prepare(`INSERT INTO sub_meta (k, v) SELECT ?1, ?2 WHERE NOT EXISTS (SELECT 1 FROM sub_meta WHERE k = ?3 AND v >= ?2)
      ON CONFLICT (k) DO UPDATE SET v = excluded.v`).bind(PR_LEDGER_SEED_KEY, put.seed.gen, PR_LEDGER_GEN_KEY));
  }
  const res = (await db.batch(stmts)) as { results?: Record<string, unknown>[]; meta?: { changes?: number }; changes?: number | bigint }[];
  // (applied: the rows each upsert changed, from its own result: a count by updated_at also matched an earlier put of
  // the same millisecond, review P2)
  const applied = res.slice(0, nRows).reduce((n, o) => n + Number(o?.meta?.changes ?? o?.changes ?? 0), 0);
  const st = res.at(-1)?.results?.[0] ?? {};
  return { applied, throughAt: typeof st.through === "string" && st.gen ? st.through : null, gen: typeof st.gen === "string" ? st.gen : null, seeded: typeof st.gen === "string" };
}
