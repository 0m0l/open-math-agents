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
 * would_credit_sans_ledger = 1 when there is none but the PR ledger's, earlier_pr and pr_ledger_unknown (ACCEPT_LEDGER_REASONS):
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
 *                       rule (18 Dec 2026): never equality with snapshot_commit (hz1 reuses a snapshot whose trees match).
 *                       Every accept (shadow stack s1, Julian's rule for r3 + r8): only the commit its admission was
 *                       evaluated at (admitAt: the GitHub lanes' accept_admit commit, or for the accept lane the index
 *                       commit lib/acceptadmit.ts laneAdmit read), exactly: envOnMain must name that commit and
 *                       main_sync must hold it in the row's own statement; never env_commit itself instead (review r7
 *                       P2: the admission's facts are that commit's; no env_commit fallback)
 *   prereq_changed      a prerequisite's blob (when given) is not the index's blob of that path now (main_files)
 *   prereq_unverifiable prerequisites given, but the index has no commit loaded (nothing to read the blobs from)
 *   prereq_unreadable   the prerequisites given cannot be read as {path: blob}
 *   prereqs_unknown     no prerequisites given (null or absent: lts-check could not resolve the imports with
 *                       certainty), which is never taken as "none"; [] (truly none) is fine
 *   checker_unknown     an accepted receipt whose checker_sha256 is null (a receipt rejected before the checker ran
 *                       carries null engine, parity and checker_sha256: fine there, never for an accept)
 *   path_landed         another receipt of the same path is landed or accepted (the live path would not credit this one as new)
 *   path_on_main        main (the site's index, main_files) has the path with other bytes: a replacement is never credited
 *                       at acceptance and stays on the normal landing path (path_landed counts site receipts only: a
 *                       shorter proof over a PR-merged file was credited, and the mirror saw a conflict forever); the same
 *                       blob is not refused; a null git_blob is
 *   earlier_outstanding a lower receipt of the same path is still queued or claimed (the live path would defer)
 *   earlier_pr          the PR intake ledger (the writer Postgres; its D1 copy pr_ledger_paths, filled by the PR
 *                       ingester's pr_ledger_put) has an open pull request on the path filed at or before this receipt
 *                       was received (filing order across lanes; a merged PR is held there by the ingester until its
 *                       merge is in the site's main, mainSha, or 45 min). The owner's decision (18 Dec 2026, final; the
 *                       only behaviour, no switch): the EARLIER filing wins, so such a file is never credited at
 *                       acceptance and stays on the normal landing path
 *   pr_ledger_unknown   that ledger cannot be read as complete for this receipt: not seeded (pr_ledger_head.seeded), a
 *                       generation in flight (gen != done_gen: a refresh whose final chunk has not landed), no through_at,
 *                       through_at more than 60 min behind now, or BEFORE the receipt was received (freshness is not
 *                       coverage: a pull request filed after through_at is not in it; review P1-1); never credited
 *                       without it
 * The ledger is read in the same D1 transaction as the row, after the receipt's signature was checked (review P1-1).
 *   not_admitted        the landing rules do not admit the file now (admit "ok": a replacement keeps main's -- Credit:
 *                       and -- Source: lines, the proof admission rules are unchanged, a new proof's statement is not
 *                       flagged in review, no land audit stop: tools/site_batch.sh accept_admit, the rules plan() applies
 *                       before a landing; review P1-4). A GitHub lane (OIDC) sends its own accept_admit; for the accept
 *                       lane (a lane key) the site decides it and envOnMain itself (lib/acceptadmit.ts laneAdmit) and
 *                       ignores the lane's. Always recorded with "admit:<code>" (admitCode), the reason
 *   admit:<code>        the not_admitted reason (lib/acceptadmit.ts codes, accept_admit's, or none); acceptSummary's
 *                       notAdmitted counts the rows per code and how many would credit were they admitted
 *   prereqs_too_many    more than ACCEPT_MAX_PREREQS prerequisites (never cut: review P1-7)
 *   pre_state_unknown   the lane did not declare the file's expected pre-state (replacesBlob: null for a new file, else
 *                       the blob it replaces; the lane sends the path as it is at env_commit, what hz1 checked against)
 *   pre_state_changed   the site's index of main (main_files at main_sync.load_gen, read in the row's own transaction) does
 *                       not hold that pre-state now: a path an earlier PR merged since env_commit (a "new" file is no longer
 *                       new: the credit sweep would credit it a second time), or a predecessor that changed (r2 review P1-a)
 *   admit_stale         the lane's landing rules (admit) were not evaluated against the commit of main the index
 *                       describes now (admitAt, bound in the call, != main_sync.commit_sha): a review flag, a rule change or
 *                       a land stop that reached main since would be bypassed (r2 review P1-b)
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
 * cursor, the one row of sub_accept_fill). Bounded (Julian's review S1: it scanned every open row on each call), open
 * rows only, through the partial index sub_accept_open (r2 review P2: the cursor's window counted decided rows too):
 * first the cursor moves to the last of the next ACCEPT_FILL_WINDOW open rows past it (ACCEPT_FILL_ADVANCE; when none
 * remain, a new pass: the last of the first window), then the ACCEPT_FILL_WINDOW open rows at or below it are filled
 * (ACCEPT_OUTCOME_FILL): exactly the window the cursor just passed, so no row is skipped when the fill closes some of
 * them, and rows that stay open for long (still queued, or credited at acceptance) never keep the others from being
 * filled. ?1 now.
 */
export const ACCEPT_FILL_WINDOW = 200;
const FILL_CUR = `COALESCE((SELECT after FROM sub_accept_fill WHERE k = 1), 0)`;
export const ACCEPT_OUTCOME_FILL = `UPDATE sub_accept SET outcome = q.state, outcome_sha = q.landed_sha, outcome_reason = substr(q.reason, 1, 300),
     outcome_at = ?1 FROM sub_queue q WHERE q.seq = sub_accept.seq AND sub_accept.outcome IS NULL AND q.state IN ('landed', 'rejected')
     AND sub_accept.seq IN (SELECT seq FROM sub_accept WHERE outcome IS NULL AND seq <= ${FILL_CUR} ORDER BY seq DESC LIMIT ${ACCEPT_FILL_WINDOW})`;
export const ACCEPT_FILL_ADVANCE = `INSERT INTO sub_accept_fill (k, after) SELECT 1, COALESCE(
     (SELECT MAX(seq) FROM (SELECT seq FROM sub_accept WHERE outcome IS NULL AND seq > ${FILL_CUR} ORDER BY seq LIMIT ${ACCEPT_FILL_WINDOW})),
     (SELECT MAX(seq) FROM (SELECT seq FROM sub_accept WHERE outcome IS NULL ORDER BY seq LIMIT ${ACCEPT_FILL_WINDOW})), 0) WHERE true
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
  /** the commit of main the lane evaluated `admit` against (the index's commit it read: else refused 'admit_stale'). For
   *  the accept lane (a lane key) the site sets it itself (lib/acceptadmit.ts laneAdmit: the exact index commit it read),
   *  whatever the lane sent */
  admitAt: string | null;
  /** the expected pre-state of the path on main (r2 review P1-a): declared false: not said ('pre_state_unknown');
   *  blob null: a new file (absent from main), else the exact blob it replaces (the accept lane: the site's, laneAdmit) */
  replaces: { declared: boolean; blob: string | null };
};
export type AcceptResult = { seq: number; wouldCredit: boolean; wouldCreditSansLedger: boolean; refuse: string[]; sigOk: boolean; credited: boolean };
/** The PR intake ledger's reasons: left out of would_credit_sans_ledger (and of acceptSummary's sansLedger). */
export const ACCEPT_LEDGER_REASONS = ["earlier_pr", "pr_ledger_unknown"] as const;
/** At most this many prerequisites a file (more: prereqs_too_many, never cut). */
export const ACCEPT_MAX_PREREQS = 100;

/** A not_admitted reason's code for the row: the admit sent when it is a plain code ([a-z0-9_], at most 40), "none" when
 *  none was sent, else "other" (never free text in refuse_reason). */
export function admitCode(a: string | null): string {
  return a === null ? "none" : /^[a-z0-9_]{1,40}$/.test(a) ? a : "other";
}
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
      admitAt: typeof f.admitAt === "string" && HEX40.test(f.admitAt) ? f.admitAt : null,
      // (present and null: a new file; a blob: that predecessor; absent or anything else: not declared)
      replaces: f.replacesBlob === null ? { declared: true, blob: null }
        : typeof f.replacesBlob === "string" && HEX40.test(f.replacesBlob) ? { declared: true, blob: f.replacesBlob } : { declared: false, blob: null },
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
// is an ancestor of (NULL: none, or an attestation of another env_commit) ?25 the pre-state declared (1) or not (0)
// ?26 the blob it replaces (NULL: a new file) ?27 the commit of main the admission was evaluated against (admitAt; the
// accept lane's: the site's own, laneAdmit). env_commit_unknown and admit_stale both require main_sync to hold exactly
// ?27 in this statement: the check and the credit (AcceptDeps.live, same batch) are one transaction
const reason = (cond: string, name: string) => `CASE WHEN ${cond} THEN '${name},' ELSE '' END`;
// the PR ledger (pr_ledger_paths, pr_ledger_head, below) can be read for this receipt: seeded, no generation in flight
// (r8: gen = done_gen), through_at fresh (?23) and at or after the receipt was received
const LEDGER_KNOWN = `EXISTS (SELECT 1 FROM pr_ledger_head h WHERE h.k = 1 AND h.seeded = 1 AND h.gen = h.done_gen
        AND h.through_at IS NOT NULL AND julianday(h.through_at) >= julianday(?23)
        AND julianday(h.through_at) >= julianday((SELECT received_at FROM sub_receipts WHERE seq = ?1)))`;
// the path's blob in the index of main now (NULL: not on main as the index knows it)
const MAIN_BLOB = `(SELECT f.blob FROM main_files f WHERE f.path = ?3 AND f.load_gen = (SELECT load_gen FROM main_sync WHERE k = 1))`;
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
     ${reason(`?6 IS NULL OR ?27 IS NULL OR ?24 IS NOT ?27
        OR NOT EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND commit_sha != '' AND commit_sha = ?27)`, "env_commit_unknown")} ||
     ${reason(`EXISTS (SELECT 1 FROM json_each(?9) p LEFT JOIN main_files f ON f.path = json_extract(p.value, '$.path')
        AND f.load_gen = (SELECT load_gen FROM main_sync WHERE k = 1) WHERE f.blob IS NOT json_extract(p.value, '$.blob'))`, "prereq_changed")} ||
     ${reason("json_array_length(COALESCE(?9, '[]')) > 0 AND NOT EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND commit_sha != '')", "prereq_unverifiable")} ||
     ${reason("EXISTS (SELECT 1 FROM sub_receipts r JOIN sub_queue q ON q.seq = r.seq WHERE r.path = ?3 AND r.seq != ?1 AND q.state IN ('landed', 'accepted'))", "path_landed")} ||
     ${reason(`EXISTS (SELECT 1 FROM main_files f WHERE f.path = ?3 AND f.load_gen = (SELECT load_gen FROM main_sync WHERE k = 1)
        AND f.blob IS NOT ?5)`, "path_on_main")} ||
     ${reason("EXISTS (SELECT 1 FROM sub_receipts r JOIN sub_queue q ON q.seq = r.seq WHERE r.path = ?3 AND r.seq < ?1 AND q.state IN ('queued', 'claimed'))", "earlier_outstanding")} ||
     ${reason(`?25 = 1 AND ${MAIN_BLOB} IS NOT ?26`, "pre_state_changed")} ||
     ${reason("?27 IS NULL OR NOT EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND commit_sha != '' AND commit_sha = ?27)", "admit_stale")} ||
     ${reason(`EXISTS (SELECT 1 FROM pr_ledger_paths l WHERE l.path = ?3 AND l.filing_at IS NOT NULL
        AND julianday(l.filing_at) <= julianday((SELECT received_at FROM sub_receipts WHERE seq = ?1)))`, "earlier_pr")} ||
     ${reason(`NOT ${LEDGER_KNOWN}`, "pr_ledger_unknown")}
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
    // (with its reason, "admit:<code>": the caller's code, or "none" when it sent none; the summary counts them per code)
    if (f.admit !== "ok") js.push("not_admitted", `admit:${admitCode(f.admit)}`);
    if (!f.replaces.declared) js.push("pre_state_unknown");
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
      // (?27: the admission's commit, exactly; for the accept lane the site's own, laneAdmit)
      f.replaces.declared ? 1 : 0, f.replaces.blob, f.admitAt,
    ));
    if (deps.live) stmts.push(...deps.live(f.seq, claim, now));
  }
  stmts.push(db.prepare(ACCEPT_FILL_ADVANCE), db.prepare(ACCEPT_OUTCOME_FILL).bind(nowIso));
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
 * A false answer is kept per isolate for ACCEPT_UNMIRRORED_TTL_MS, but only while the credit at acceptance has never been
 * armed (the D1 row sub_meta 'accept_credit_on', read in the same statement): r2 review P2, an isolate still running with
 * OMA_ACCEPT_CREDIT "0" (a deploy that flips it to "1" does not stop the old isolates at once) kept "none" for up to 60 s
 * while another isolate credited files. The live path credits only once that row is older than the cache
 * (acceptCreditArmed), so every "none" kept was read before any row could become pending; once armed, nothing is kept
 * (a true answer is read again each time too: a hold never outlives its mirror by more).
 */
export const ACCEPT_UNMIRRORED_TTL_MS = 60_000;
/** The D1 row (sub_meta k) that arms the credit at acceptance: its first live call's time (acceptCreditArmed). */
export const ACCEPT_CREDIT_ON_KEY = "accept_credit_on";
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
  // (whether the credit was ever armed: unreadable counts as armed, so nothing is kept)
  let armed = true;
  try { armed = (await db.prepare("SELECT 1 AS x FROM sub_meta WHERE k = ?").bind(ACCEPT_CREDIT_ON_KEY).first<{ x: number }>()) !== null; } catch { armed = true; }
  if (armed) unmirroredNone.delete(db as object);
  else unmirroredNone.set(db as object, now);
  return false;
}
/**
 * The live path's guard against the cache above: the D1 row sub_meta 'accept_credit_on' is written by the first call with
 * OMA_ACCEPT_CREDIT on (INSERT OR IGNORE: its time stays the first), and a file is credited at acceptance only once that
 * row is ACCEPT_CREDIT_ARM_MS old: until then the call is a shadow (answer shadow: true). An operator removes the row
 * only with the credit off and nothing pending (the caches of "none" come back then).
 */
export const ACCEPT_CREDIT_ARM_MS = ACCEPT_UNMIRRORED_TTL_MS + 15_000;
export async function acceptCreditArmed(db: D1Like, now: Date): Promise<boolean> {
  const res = (await db.batch([
    db.prepare("INSERT OR IGNORE INTO sub_meta (k, v) VALUES (?1, ?2)").bind(ACCEPT_CREDIT_ON_KEY, now.toISOString()),
    db.prepare("SELECT v FROM sub_meta WHERE k = ?1").bind(ACCEPT_CREDIT_ON_KEY),
  ])) as { results?: { v: string }[] }[];
  const at = Date.parse(String(res.at(-1)?.results?.[0]?.v ?? ""));
  return Number.isFinite(at) && now.getTime() - at >= ACCEPT_CREDIT_ARM_MS;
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
 * its byReason without them), and wouldCredit / wouldCreditSansLedger: how many rows each would credit. notAdmitted: per
 * not_admitted code (admit:<code>), the rows and how many would credit (and would credit sans ledger) were they admitted.
 * Only the rows accepted in the last `windowMs` (default ACCEPT_SUMMARY_WINDOW_MS, 7 days; at most 90), read through the
 * index sub_accept_at (r2 review P2: the counts and the done-5,000 read scanned all history); the pending rows are
 * counted whole (the partial index sub_accept_mirror_pending: a wedged mirror is never out of the window).
 */
export const ACCEPT_SUMMARY_WINDOW_MS = 7 * 86_400_000;
export async function acceptSummary(db: D1Like, now: Date, windowMs = ACCEPT_SUMMARY_WINDOW_MS) {
  await ensureAcceptSchema(db);
  const w = Number.isFinite(windowMs) && windowMs > 0 ? Math.min(windowMs, 90 * 86_400_000) : ACCEPT_SUMMARY_WINDOW_MS;
  const since = new Date(now.getTime() - w).toISOString();
  const [g, m, pm] = (await db.batch([
    db.prepare(`SELECT would_credit, would_credit_sans_ledger, refuse_reason, outcome, COUNT(*) AS n FROM sub_accept_vs_outcome
      WHERE accepted_at >= ?1 GROUP BY would_credit, would_credit_sans_ledger, refuse_reason, outcome`).bind(since),
    // (the lag of the newest 5000 mirrored rows of the window; the pending rows counted whole and their oldest read through
    // the partial index sub_accept_mirror_pending: before, the 5000 oldest rows of any state hid a wedged mirror after ~17 h)
    db.prepare(`SELECT accepted_at, mirror_at FROM sub_accept INDEXED BY sub_accept_at WHERE accepted_at >= ?1 AND mirror_state = 'done'
      ORDER BY accepted_at DESC LIMIT 5000`).bind(since),
    db.prepare(`SELECT COUNT(*) AS n, MIN(accepted_at) AS oldest FROM sub_accept INDEXED BY sub_accept_mirror_pending WHERE mirror_state = 'pending'`),
  ])) as { results?: Record<string, unknown>[] }[];
  let rows = 0, decided = 0, agree = 0, undecided = 0, wouldCredit = 0, wouldCreditSansLedger = 0, agreeSans = 0;
  const byReason: Record<string, number> = {}, byReasonSans: Record<string, number> = {};
  const ledgerReason = new Set<string>(ACCEPT_LEDGER_REASONS);
  // not_admitted per code (admit:<code>; a row of before r7 with no code: "unknown"): rows, and how many would credit
  // were they admitted (no other reason) and the same with the PR ledger's reasons left out too
  const notAdmitted: Record<string, { rows: number; wouldCredit: number; wouldCreditSansLedger: number }> = {};
  for (const x of g.results ?? []) {
    const n = Number(x.n), wc = Number(x.would_credit) === 1, ws = Number(x.would_credit_sans_ledger) === 1, oc = x.outcome as string | null;
    rows += n;
    if (wc) wouldCredit += n;
    if (ws) wouldCreditSansLedger += n;
    const rs = String(x.refuse_reason ?? "").split(",").filter(Boolean);
    if (rs.includes("not_admitted")) {
      const code = rs.find((r) => r.startsWith("admit:"))?.slice(6) || "unknown";
      const rest = rs.filter((r) => r !== "not_admitted" && !r.startsWith("admit:"));
      const e = (notAdmitted[code] ??= { rows: 0, wouldCredit: 0, wouldCreditSansLedger: 0 });
      e.rows += n;
      if (!rest.length) e.wouldCredit += n;
      if (!rest.some((r) => !ledgerReason.has(r))) e.wouldCreditSansLedger += n;
    }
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
    since, rows, decided, agree, disagree: decided - agree, undecided, byReason, wouldCredit, wouldCreditSansLedger, notAdmitted,
    sansLedger: { agree: agreeSans, disagree: decided - agreeSans, byReason: byReasonSans },
    mirror: { done: lags.length, medianLagS: lags.length ? lags[Math.floor(lags.length / 2)] : null, maxLagS: lags.length ? lags[lags.length - 1] : null, pending, oldestPendingS },
  };
}

// --- the PR ledger bridge (gap B) --------------------------------------------------------------------------------------
/**
 * The Worker cannot reach the writer Postgres, so the PR ingester (tools/pr_ledger.py, .github/workflows/pr-ingest.yml,
 * Julian's pr-ingest r8, fef77c27) pushes per path the earliest live pull request (filing_at, pr; null: none) into D1
 * with the queue's 'pr_ledger_put' (OIDC). The contract is r8's docs/pr-ledger-put.md (its section 7 lists what changed
 * from r7), with one rule stricter (r2 review P1-c). Each request is handled in ONE D1 batch; on any 400 or 409 nothing
 * is written.
 *  - the PROBE {probe: true} (no other field): changes nothing, answers the state.
 *  - a CHUNK {gen, part, parts, seed, base_gen, final, through_at, rows} (every field, no other; 400 otherwise): gen an
 *    integer 1..2^53-1; 0 <= part < parts; final == (part == parts - 1); base_gen null on a seed, else an integer >= 0;
 *    through_at an ISO time at most 5 min ahead on the final chunk, null on any other; rows at most 2,000 of exactly
 *    {path, filing_at, pr}, each path once, filing_at (ISO) and pr (integer > 0) both set or both null.
 *  - 409 in this order: part 0 with gen <= the site's gen [stale_gen]; a later part not the next one of the same gen,
 *    seed, parts and base_gen [out_of_order]; a delta (seed false) before the site is seeded [seed_required]; a delta's
 *    part 0 while the site's last generation is incomplete (gen != done_gen) [seed_required: r2 review P1-c, a refresh cut
 *    short is only ever replaced by a seed]; a delta whose base_gen is not the site's done_gen [base_gen].
 *  - the rows are STAGED (pr_ledger_stage, per gen; a new gen's part 0 drops what an older one left there) and reach
 *    pr_ledger_paths only with the FINAL chunk, in the same transaction that sets done_gen = gen, seeded (a seed), and
 *    through_at = max(old, its through_at) (r2 review P1-c: chunk 0 of a refresh wrote its rows at once, so receipts
 *    older than the new gen read its paths free before its later chunks landed). The reader also reads unknown while
 *    gen != done_gen (r8 section 5).
 * Answer (every 200) {applied: rows staged by this chunk (0: a probe), throughAt, seeded, gen (the last part 0 applied),
 * doneGen (the last final chunk applied), mainSha}: mainSha, the commit of main the site's index describes, only while the
 * index can be used (lib/submitstore.ts mainUsable: published, observed within maxAgeMs and not ahead of now: r2 review
 * P2), else null; the ingester releases a merged PR's paths once its merge is in it.
 * The accept reads it in SQL, in its own transaction, after the receipt's signature (ACCEPT_UPSERT): 'pr_ledger_unknown'
 * unless seeded, no generation in flight, through_at set and at most PR_LEDGER_MAX_LAG_MS (60 min) behind now, and the
 * receipt received at or before it (freshness is not coverage: review P1-1); else 'earlier_pr' when the path's PR was
 * filed at or before the receipt was received.
 */
export const PR_LEDGER_SCHEMA = [
  `CREATE TABLE IF NOT EXISTS pr_ledger_paths (path TEXT PRIMARY KEY, filing_at TEXT, pr INTEGER, gen INTEGER NOT NULL,
     updated_at TEXT NOT NULL) WITHOUT ROWID`,
  // (r8: replaces pr_ledger_state (0006), which is no longer read or written: left in place, no DROP)
  `CREATE TABLE IF NOT EXISTS pr_ledger_head (k INTEGER PRIMARY KEY CHECK (k = 1), gen INTEGER NOT NULL, next_part INTEGER NOT NULL,
     gen_parts INTEGER NOT NULL, gen_seed INTEGER NOT NULL, gen_base INTEGER, done_gen INTEGER NOT NULL, seeded INTEGER NOT NULL,
     through_at TEXT, op TEXT, updated_at TEXT NOT NULL)`,
  `CREATE TABLE IF NOT EXISTS pr_ledger_stage (gen INTEGER NOT NULL, path TEXT NOT NULL, filing_at TEXT, pr INTEGER,
     PRIMARY KEY (gen, path)) WITHOUT ROWID`,
];
export const PR_LEDGER_MAX_LAG_MS = 60 * 60_000;
export const PR_LEDGER_MAX_ROWS = 2000;
let ledgerSchemaDone: WeakSet<object> = new WeakSet();
export async function ensurePrLedgerSchema(db: D1Like) {
  if (!ledgerSchemaDone.has(db as object)) { await db.batch(PR_LEDGER_SCHEMA.map((s) => db.prepare(s))); ledgerSchemaDone.add(db as object); }
}
export function resetPrLedgerSchema() { ledgerSchemaDone = new WeakSet(); }
const isoOk = (x: unknown): x is string => typeof x === "string" && x.length <= 40 && /^\d{4}-\d\d-\d\dT/.test(x) && Number.isFinite(Date.parse(x));
const iso = (x: string) => new Date(Date.parse(x)).toISOString();
const intOk = (x: unknown, min: number): x is number => typeof x === "number" && Number.isSafeInteger(x) && x >= min;
export type PrLedgerRow = { path: string; filingAt: string | null; pr: number | null };
export type PrLedgerChunk = { gen: number; part: number; parts: number; seed: boolean; final: boolean; base: number | null };
export type PrLedgerPutBody = { throughAt: string | null; rows: PrLedgerRow[]; chunk: PrLedgerChunk | null };
// the body's fields besides the action and its token (r8 section 2: no other field is allowed)
const ENVELOPE = ["action", "oidc"];
const CHUNK_KEYS = ["gen", "part", "parts", "seed", "base_gen", "final", "through_at", "rows"];
const ROW_KEYS = ["path", "filing_at", "pr"];
const sameKeys = (o: Record<string, unknown>, keys: string[]) => {
  const k = Object.keys(o).filter((x) => !ENVELOPE.includes(x));
  return k.length === keys.length && keys.every((x) => Object.prototype.hasOwnProperty.call(o, x));
};
/** The put's body (r8 docs/pr-ledger-put.md section 2, 4.1), checked; null: refused (400). */
export function parsePrLedgerPut(b: Record<string, unknown>, now: Date): PrLedgerPutBody | null {
  if (b.probe !== undefined) {   // the probe: {probe: true} and nothing else
    return b.probe === true && sameKeys(b, ["probe"]) ? { throughAt: null, rows: [], chunk: null } : null;
  }
  if (!sameKeys(b, CHUNK_KEYS)) return null;
  if (!intOk(b.gen, 1) || !intOk(b.part, 0) || !intOk(b.parts, 1) || typeof b.seed !== "boolean" || typeof b.final !== "boolean") return null;
  if (b.part >= b.parts || b.final !== (b.part === b.parts - 1)) return null;
  if (b.seed ? b.base_gen !== null : !intOk(b.base_gen, 0)) return null;
  let throughAt: string | null = null;
  if (b.final) {
    if (!isoOk(b.through_at) || Date.parse(b.through_at) > now.getTime() + 5 * 60_000) return null;
    throughAt = iso(b.through_at);
  } else if (b.through_at !== null) return null;   // (r8: null on a non-final chunk; r7 echoed the site's)
  if (!Array.isArray(b.rows) || b.rows.length > PR_LEDGER_MAX_ROWS) return null;
  const rows: PrLedgerRow[] = [], seen = new Set<string>();
  for (const x of b.rows as unknown[]) {
    if (!x || typeof x !== "object" || Array.isArray(x)) return null;
    const r = x as Record<string, unknown>;
    if (!sameKeys(r, ROW_KEYS) || "action" in r || "oidc" in r) return null;
    if (typeof r.path !== "string" || !PATH_RE.test(r.path) || seen.has(r.path)) return null;
    seen.add(r.path);
    if (r.filing_at === null) {
      if (r.pr !== null) return null;
      rows.push({ path: r.path, filingAt: null, pr: null }); continue;
    }
    if (!isoOk(r.filing_at) || !intOk(r.pr, 1)) return null;
    rows.push({ path: r.path, filingAt: iso(r.filing_at), pr: r.pr });
  }
  return { throughAt, rows, chunk: { gen: b.gen, part: b.part, parts: b.parts, seed: b.seed, final: b.final, base: b.seed ? null : (b.base_gen as number) } };
}
type LedgerHead = { gen: number; next_part: number; gen_parts: number; gen_seed: number; gen_base: number | null; done_gen: number; seeded: number; through_at: string | null };
const HEAD_SQL = "SELECT gen, next_part, gen_parts, gen_seed, gen_base, done_gen, seeded, through_at FROM pr_ledger_head WHERE k = 1";
// the record of the site's index of main (the queue's main_state), for mainSha
const MAIN_SQL = "SELECT commit_sha, observed_at, pending FROM main_sync WHERE k = 1";
const MAIN_MAX_AGE_MS = 30 * 60_000;   // (lib/mainindex.ts MAIN_INDEX_MAX_AGE_MS: this module imports no values)
export type PrLedgerAnswer = { applied: number; throughAt: string | null; seeded: boolean; gen: number; doneGen: number; mainSha: string | null };
/**
 * Applies a put in ONE batch (above): the answer, or {error: stale_gen | out_of_order | seed_required | base_gen} (409:
 * nothing written). A probe writes nothing. maxAgeMs: the index's freshness window for mainSha (the Worker's
 * MAIN_INDEX_MAX_AGE_MS; default 30 min).
 */
export async function prLedgerPut(db: D1Like, put: PrLedgerPutBody, now: Date, maxAgeMs = MAIN_MAX_AGE_MS):
  Promise<PrLedgerAnswer | { error: string }> {
  await ensurePrLedgerSchema(db);
  const answer = async (applied: number): Promise<PrLedgerAnswer> => {
    const h = await db.prepare(HEAD_SQL).first<LedgerHead>();
    let main: string | null = null;
    try {
      const m = await db.prepare(MAIN_SQL).first<{ commit_sha: string; observed_at: string | null; pending: string | null }>();
      // (the acceptance's usability predicate, lib/submitstore.ts mainUsable: published, observed, fresh, not ahead)
      const at = m && typeof m.observed_at === "string" ? Date.parse(m.observed_at) : NaN;
      if (m && !m.pending && /^[0-9a-f]{40}$/.test(String(m.commit_sha)) && Number.isFinite(at)
        && now.getTime() - at <= maxAgeMs && at - now.getTime() <= 60_000) main = m.commit_sha;
    } catch { main = null; }   // (no index table yet)
    return { applied, throughAt: h?.through_at ?? null, seeded: Number(h?.seeded ?? 0) === 1, gen: Number(h?.gen ?? 0),
      doneGen: Number(h?.done_gen ?? 0), mainSha: main };
  };
  const c = put.chunk;
  if (!c) return answer(0);
  // (refused before anything is written, from the state now; the batch's own guard holds if it changed meanwhile)
  const h = await db.prepare(HEAD_SQL).first<LedgerHead>();
  const gen = Number(h?.gen ?? 0), done = Number(h?.done_gen ?? 0), seeded = Number(h?.seeded ?? 0) === 1;
  if (c.part === 0) { if (c.gen <= gen) return { error: "stale_gen" }; }
  else if (!h || c.gen !== gen || c.part !== Number(h.next_part) || (c.seed ? 1 : 0) !== Number(h.gen_seed) || c.parts !== Number(h.gen_parts)
    || c.base !== (h.gen_base === null ? null : Number(h.gen_base))) return { error: "out_of_order" };
  if (!c.seed && !seeded) return { error: "seed_required" };
  if (!c.seed && c.part === 0 && gen !== done) return { error: "seed_required" };   // (a refresh cut short: a seed only)
  if (!c.seed && c.base !== done) return { error: "base_gen" };
  const nowIso = now.toISOString(), op = crypto.randomUUID();
  // the head moves first, under the same conditions (?1 op ?2 gen ?3 part ?4 parts ?5 seed ?6 final ?7 through_at ?8 now
  // ?9 base_gen)
  const cond = c.part === 0
    ? `pr_ledger_head.gen < ?2 AND (?5 = 1 OR (pr_ledger_head.seeded = 1 AND pr_ledger_head.gen = pr_ledger_head.done_gen AND pr_ledger_head.done_gen = ?9))`
    : `pr_ledger_head.gen = ?2 AND pr_ledger_head.next_part = ?3 AND pr_ledger_head.gen_seed = ?5 AND pr_ledger_head.gen_parts = ?4
       AND pr_ledger_head.gen_base IS ?9 AND (?5 = 1 OR (pr_ledger_head.seeded = 1 AND pr_ledger_head.done_gen = ?9))`;
  const mine = "EXISTS (SELECT 1 FROM pr_ledger_head WHERE k = 1 AND op = ?1)";
  const stmts: D1Stmt[] = [db.prepare(
    `INSERT INTO pr_ledger_head (k, gen, next_part, gen_parts, gen_seed, gen_base, done_gen, seeded, through_at, op, updated_at)
       SELECT 1, ?2, ?3 + 1, ?4, ?5, ?9, CASE WHEN ?6 = 1 THEN ?2 ELSE 0 END, CASE WHEN ?6 = 1 AND ?5 = 1 THEN 1 ELSE 0 END,
         CASE WHEN ?6 = 1 THEN ?7 END, ?1, ?8
       WHERE (?3 = 0 AND ?5 = 1) OR EXISTS (SELECT 1 FROM pr_ledger_head WHERE k = 1)   -- (the first row ever: a seed's part 0)
     ON CONFLICT (k) DO UPDATE SET gen = ?2, next_part = ?3 + 1, gen_parts = ?4, gen_seed = ?5, gen_base = ?9,
       done_gen = CASE WHEN ?6 = 1 THEN ?2 ELSE pr_ledger_head.done_gen END,
       seeded = CASE WHEN ?6 = 1 AND ?5 = 1 THEN 1 ELSE pr_ledger_head.seeded END,
       through_at = CASE WHEN ?6 = 1 AND (pr_ledger_head.through_at IS NULL OR julianday(?7) > julianday(pr_ledger_head.through_at))
         THEN ?7 ELSE pr_ledger_head.through_at END,
       op = ?1, updated_at = ?8
     WHERE ${cond}`,
  ).bind(op, c.gen, c.part, c.parts, c.seed ? 1 : 0, c.final ? 1 : 0, put.throughAt, nowIso, c.base)];
  // a new generation: what an older one left staged (cut short) is dropped
  if (c.part === 0) stmts.push(db.prepare(`DELETE FROM pr_ledger_stage WHERE gen != ?2 AND ${mine}`).bind(op, c.gen));
  // the rows, staged in ONE statement (r2 review P2: one statement per row, up to 2,001 in a batch), only when this batch
  // moved the head (op: a replay or a race stages nothing)
  const stageAt = stmts.length;
  stmts.push(db.prepare(`INSERT INTO pr_ledger_stage (gen, path, filing_at, pr)
      SELECT ?2, json_extract(j.value, '$[0]'), json_extract(j.value, '$[1]'), json_extract(j.value, '$[2]') FROM json_each(?3) j WHERE ${mine}
    ON CONFLICT (gen, path) DO UPDATE SET filing_at = excluded.filing_at, pr = excluded.pr`,
  ).bind(op, c.gen, JSON.stringify(put.rows.map((r) => [r.path, r.filingAt, r.pr]))));
  // the final chunk: the generation's rows reach the ledger, in the transaction that completes it
  if (c.final) {
    stmts.push(
      db.prepare(`INSERT INTO pr_ledger_paths (path, filing_at, pr, gen, updated_at)
          SELECT path, filing_at, pr, gen, ?3 FROM pr_ledger_stage WHERE gen = ?2 AND ${mine}
        ON CONFLICT (path) DO UPDATE SET filing_at = excluded.filing_at, pr = excluded.pr, gen = excluded.gen, updated_at = excluded.updated_at`,
      ).bind(op, c.gen, nowIso),
      db.prepare(`DELETE FROM pr_ledger_stage WHERE gen = ?2 AND ${mine}`).bind(op, c.gen),
    );
  }
  const res = (await db.batch(stmts)) as { meta?: { changes?: number }; changes?: number | bigint }[];
  const changed = (o: { meta?: { changes?: number }; changes?: number | bigint } | undefined) => Number(o?.meta?.changes ?? o?.changes ?? 0);
  if (changed(res[0]) === 0) return { error: "out_of_order" };   // (the state moved between the read and the batch)
  return answer(changed(res[stageAt]));
}
