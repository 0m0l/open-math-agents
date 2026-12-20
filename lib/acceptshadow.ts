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
 *   receipt_reused      the verified receipt's own id (key_id, hz1's seq: hz1's global counter, signed, never reused) is
 *                       already held by ANOTHER site row (sub_accept hz_key_id, hz_seq; Julian's anti-replay, 19 Dec
 *                       2026): one hz1 receipt credits at most one row. Checked in the row's own statement; the row
 *                       refused so does not take the id (hz_* NULL), the same row sent again keeps it (ACCEPT_HZ_*)
 *   not_accepted        the verdict (the receipt's, else the lane's) is not "accepted"
 *   not_held            the claim does not hold the receipt now (sub_queue: state 'claimed', this claim, lease not over)
 *   path_mismatch, sha_mismatch, blob_mismatch   the file is not the receipt's (sub_receipts)
 *   index_stale         the site's index of main cannot be used now (lib/submitstore.ts mainUsable's rules)
 *   env_commit_unknown  env_commit (the receipt's: the main hz1 checked against) is not shown to be an ancestor of (or
 *                       equal to) the commit of main the site's index describes (main_sync.commit_sha, what the queue's
 *                       main_state answers): equal to it, or the lane's attestation envOnMain {env, main} (git merge-base
 *                       --is-ancestor env main, run by the lane) naming exactly this env_commit and that commit. Julian's
 *                       rule (18 Dec 2026): never equality with snapshot_commit (hz1 reuses a snapshot whose trees match).
 *                       Every accept (shadow stack, Julian's rule for r3+ and r8): only the commit its admission was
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
 *   path_on_main        main (the site's index, main_files at main_sync.load_gen) has the path at all, whatever its blob:
 *                       a replacement is never credited at acceptance and stays on the normal landing path (path_landed
 *                       counts site receipts only: a shorter proof over a PR-merged file was credited, and the mirror saw
 *                       a conflict forever); r3 review P1-b: the same bytes already on main (a statement or reduction a PR
 *                       merged first) are refused too, never credited a second time
 *   earlier_outstanding a lower receipt of the same path is still queued or claimed (the live path would defer)
 *   path_reserved       a publisher (a pull request's landing, a batch, the publisher, the site's own landing of another
 *                       receipt) holds the path's final reservation (sub_path_reserve, PATH_RESERVE_*: a live publish
 *                       lease) taken right before its push: its push may land the path, so this receipt is not credited
 *                       at acceptance and stays on the normal landing path (Julian's P1, 19 Dec 13:36Z: the cross-lane race)
 *   earlier_pr          the PR intake ledger (the writer Postgres; its D1 copy pr_ledger_c9_rows, filled by the PR
 *                       ingester's pr_ledger_put, contract 12) holds the path for a pull request filed at or before this
 *                       receipt was received (filing order across lanes): an open PR, a closed one (held until an operator
 *                       releases it; a reopen voids that), or a merged one whose final blob for the path (merged, blob;
 *                       null: deleted) the site's usable main (main_files at main_sync.load_gen) does not have yet. The
 *                       sender never releases a hold; the site does, by that one rule. The owner's decision (18 Dec 2026,
 *                       final; the only behaviour, no switch): the EARLIER filing wins, so such a file is never credited at
 *                       acceptance and stays on the normal landing path
 *   pr_ledger_unknown   that ledger cannot be read as complete for this receipt: not seeded (never, or invalidated since
 *                       the last complete seed), a generation in flight (gen != done_gen: a refresh whose final chunk has
 *                       not landed), no through_at, through_at more than 60 min behind now, or BEFORE the receipt was
 *                       received (freshness is not coverage: a pull request filed after through_at is not in it; review
 *                       P1-1), or the site's main not usable (not confirmed within 30 min: a merged row could not be
 *                       compared); never credited without it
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
import type { ReceiptCheck, ReceiptExpect } from "@/lib/hzreceipt";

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
  // (the receipts credited at acceptance, by path: mirror_state is set, 'pending' then 'done', in the very batch that makes
  // the receipt 'accepted' (lib/submitstore.ts acceptCreditStmts) and never cleared; ACCEPT_ALERT_TWICE reads a path's
  // credited receipts through it, never every receipt of the path. Also migration 0019)
  `CREATE INDEX IF NOT EXISTS sub_accept_credited_path ON sub_accept (path, seq) WHERE mirror_state IS NOT NULL`,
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
  // (the would-have-double-credited cases, ACCEPT_DOUBLE_*: also migration 0011)
  `CREATE TABLE IF NOT EXISTS sub_accept_double (seq INTEGER PRIMARY KEY, credit_at TEXT NOT NULL, double_at TEXT, double_why TEXT)`,
  // (the RED ALERTs, ACCEPT_ALERT_*: also migration 0013)
  `CREATE TABLE IF NOT EXISTS sub_accept_alert (seq INTEGER NOT NULL, kind TEXT NOT NULL, path TEXT NOT NULL, at TEXT NOT NULL,
     detail TEXT, forced INTEGER NOT NULL DEFAULT 0, op TEXT, PRIMARY KEY (seq, kind)) WITHOUT ROWID`,
  `CREATE INDEX IF NOT EXISTS sub_accept_alert_at ON sub_accept_alert (at)`,
  // (the final reservation of a path, PATH_RESERVE_*: also migration 0014)
  `CREATE TABLE IF NOT EXISTS sub_path_reserve (path TEXT PRIMARY KEY, kind TEXT NOT NULL, holder TEXT NOT NULL, seq INTEGER,
     at TEXT NOT NULL, expires_at TEXT, op TEXT) WITHOUT ROWID`,
];
/**
 * The hz1 receipt each row holds (Julian's anti-replay, 19 Dec 2026: hz1's seq is its own global counter, signed, never
 * reused): hz_key_id and hz_seq, the VERIFIED record's key_id and seq (NULL for a receipt that did not verify, or a row
 * refused receipt_reused), and at most one row per (hz_key_id, hz_seq) (the unique index; ACCEPT_UPSERT refuses a second
 * row in its own statement first, so the index is only the backstop: were it ever hit, the whole batch fails and nothing
 * is credited). Migration 0015 is a no-op (r14 item 17: no duplicate column). Added by ensureAcceptSchema to a sub_accept created
 * before them (prod: by 0002 or older code), each ALTER only when the column is missing.
 */
export const ACCEPT_HZ_ALTERS = [
  "ALTER TABLE sub_accept ADD COLUMN hz_key_id TEXT",
  "ALTER TABLE sub_accept ADD COLUMN hz_seq INTEGER",
];
export const ACCEPT_HZ_INDEX = "CREATE UNIQUE INDEX IF NOT EXISTS sub_accept_hz_receipt ON sub_accept (hz_key_id, hz_seq) WHERE hz_seq IS NOT NULL";
/**
 * The row's FIRST POSITIVE decision (the live-prep review of a4ebb677, P1 5: would_credit is the newest evaluation's, so a
 * row that was eligible, would have been credited live at once, then refused on a later evaluation and rejected, read as
 * agreement; the live-reserve review P1 4: the first evaluation is not the one live credits either, a row refused first
 * and eligible on a later evaluation is credited live then). first_would_credit is 1 once any evaluation would credit
 * (0 while none has), first_decided_at the time of the first that would (NULL while none has), and neither changes after
 * (ACCEPT_UPSERT); the same for first_would_credit_sans_ledger. A row from before them takes its stored decision as known
 * on its next evaluation (positive: at its updated_at, the best known). The view sub_accept_vs_outcome and the scorecard compare the FIRST decision with the
 * outcome (would_credit there is COALESCE(first_would_credit, would_credit); last_would_credit the newest). Also
 * migration 0020 (three ALTERs and the view); ensureAcceptSchema adds them on first use, each only when missing.
 */
export const ACCEPT_FIRST_ALTERS = [
  "ALTER TABLE sub_accept ADD COLUMN first_would_credit INTEGER",
  "ALTER TABLE sub_accept ADD COLUMN first_would_credit_sans_ledger INTEGER",
  "ALTER TABLE sub_accept ADD COLUMN first_decided_at TEXT",
];
const OUTCOME_OF = "COALESCE(a.outcome, CASE WHEN q.state IN ('landed', 'rejected') THEN q.state END)";
export const ACCEPT_VIEW_FIRST = [
  "DROP VIEW IF EXISTS sub_accept_vs_outcome",
  `CREATE VIEW sub_accept_vs_outcome AS
     SELECT a.seq, a.path, COALESCE(a.first_would_credit, a.would_credit) AS would_credit,
       COALESCE(a.first_would_credit_sans_ledger, a.would_credit_sans_ledger) AS would_credit_sans_ledger, a.refuse_reason, a.accepted_at,
       ${OUTCOME_OF} AS outcome,
       COALESCE(a.outcome_sha, CASE WHEN q.state = 'landed' THEN q.landed_sha END) AS outcome_sha,
       CASE ${OUTCOME_OF}
         WHEN 'landed' THEN COALESCE(a.first_would_credit, a.would_credit) = 1 WHEN 'rejected' THEN COALESCE(a.first_would_credit, a.would_credit) = 0 END AS agree,
       CASE ${OUTCOME_OF}
         WHEN 'landed' THEN COALESCE(a.first_would_credit_sans_ledger, a.would_credit_sans_ledger) = 1
         WHEN 'rejected' THEN COALESCE(a.first_would_credit_sans_ledger, a.would_credit_sans_ledger) = 0 END AS agree_sans_ledger,
       a.would_credit AS last_would_credit, COALESCE(a.first_decided_at, a.accepted_at) AS first_decided_at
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
 * filled. A row credited at acceptance whose mirror is done (mirror_state 'done': its sub_queue state stays 'accepted',
 * never 'landed') is closed too, outcome 'credited' (outcome_sha its mirror_sha): r3 review P2, the cursor crawled such
 * rows forever (outcome NULL, so in sub_accept_open on every pass). The view and acceptSummary read 'credited' as not
 * comparable (agree NULL), as before. ?1 now.
 */
export const ACCEPT_FILL_WINDOW = 200;
const FILL_CUR = `COALESCE((SELECT after FROM sub_accept_fill WHERE k = 1), 0)`;
export const ACCEPT_OUTCOME_FILL = `UPDATE sub_accept SET
     outcome = CASE WHEN q.state IN ('landed', 'rejected') THEN q.state ELSE 'credited' END,
     outcome_sha = CASE WHEN q.state IN ('landed', 'rejected') THEN q.landed_sha ELSE sub_accept.mirror_sha END,
     outcome_reason = CASE WHEN q.state IN ('landed', 'rejected') THEN substr(q.reason, 1, 300) END,
     outcome_at = ?1 FROM sub_queue q WHERE q.seq = sub_accept.seq AND sub_accept.outcome IS NULL
     AND (q.state IN ('landed', 'rejected') OR (q.state = 'accepted' AND sub_accept.mirror_state = 'done'))
     AND sub_accept.seq IN (SELECT seq FROM sub_accept WHERE outcome IS NULL AND seq <= ${FILL_CUR} ORDER BY seq DESC LIMIT ${ACCEPT_FILL_WINDOW})`;
export const ACCEPT_FILL_ADVANCE = `INSERT INTO sub_accept_fill (k, after) SELECT 1, COALESCE(
     (SELECT MAX(seq) FROM (SELECT seq FROM sub_accept WHERE outcome IS NULL AND seq > ${FILL_CUR} ORDER BY seq LIMIT ${ACCEPT_FILL_WINDOW})),
     (SELECT MAX(seq) FROM (SELECT seq FROM sub_accept WHERE outcome IS NULL ORDER BY seq LIMIT ${ACCEPT_FILL_WINDOW})), 0) WHERE true
   ON CONFLICT (k) DO UPDATE SET after = excluded.after`;
/**
 * The would-have-double-credited cases (Julian, 19 Dec 2026: the go-live gate needs them 0 or explained). A row that
 * would have been credited at acceptance (its first evaluation with would_credit = 1: sub_accept_double.credit_at, the
 * time a live credit would have been final) and that THEN hits path_on_main: main got the path (a PR merged it, or
 * another receipt landed it; since r5 any occupant, the same bytes too), so the path would have been credited twice. Recorded once per row
 * (double_at, double_why), never cleared, shadow rows only (mirror_state NULL), and counted by acceptSummary
 * (wouldDoubleCredit). Two ways a row hits it:
 *  - 'path_on_main': a later evaluation of the same receipt (the lane sends it again) refuses it path_on_main
 *    (ACCEPT_DOUBLE_REEVAL, run right after that row's ACCEPT_UPSERT; ACCEPT_DOUBLE_FIRST then records a first credit);
 *  - 'main_other_bytes': while its real outcome is not recorded yet, the index of main (main_files at main_sync.load_gen,
 *    a published load) holds the path with a blob that is not the row's (ACCEPT_DOUBLE_FILL, every accept call, over
 *    the window ACCEPT_OUTCOME_FILL fills, before it: so also on the call that records the outcome).
 * Conservative: a later receipt of the same path landing other bytes before this row's outcome counts too (explained by
 * hand). Nothing here changes a credit: after go-live a credit is never revoked automatically (a credited row whose
 * path main then holds with other bytes stays on the normal landing path, with a red alert: docs/accept-at-hz1.md).
 */
export const ACCEPT_DOUBLE_REEVAL = `UPDATE sub_accept_double SET double_at = ?2, double_why = 'path_on_main'
     WHERE seq = ?1 AND double_at IS NULL AND EXISTS (SELECT 1 FROM sub_accept a WHERE a.seq = ?1 AND a.mirror_state IS NULL
       AND instr(',' || COALESCE(a.refuse_reason, '') || ',', ',path_on_main,') > 0)`;
export const ACCEPT_DOUBLE_FIRST = `INSERT INTO sub_accept_double (seq, credit_at) SELECT seq, ?2 FROM sub_accept WHERE seq = ?1 AND would_credit = 1
   ON CONFLICT (seq) DO NOTHING`;
export const ACCEPT_DOUBLE_FILL = `UPDATE sub_accept_double SET double_at = ?1, double_why = 'main_other_bytes'
     WHERE double_at IS NULL AND seq IN (SELECT seq FROM sub_accept WHERE outcome IS NULL AND seq <= ${FILL_CUR} ORDER BY seq DESC LIMIT ${ACCEPT_FILL_WINDOW})
     AND EXISTS (SELECT 1 FROM sub_accept a JOIN main_files f ON f.path = a.path AND f.load_gen = (SELECT load_gen FROM main_sync WHERE k = 1)
       WHERE a.seq = sub_accept_double.seq AND a.mirror_state IS NULL AND f.blob IS NOT a.git_blob
       AND EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND commit_sha != '' AND pending IS NULL))`;
/**
 * (the live-prep review of a4ebb677, P1 5) ACCEPT_DOUBLE_FILL reads only rows whose outcome is not recorded yet: a row
 * whose outcome was filled (landed with its own bytes, or rejected) and whose path main THEN holds with other bytes kept
 * double_at NULL. ACCEPT_DOUBLE_LATE records it ('main_other_bytes_late'), over the rows accepted within
 * ACCEPT_SUMMARY_WINDOW_MS (?2: now less it; the window acceptSummary and the scorecard count), through sub_accept_at.
 * ?1 now. Shadow rows only (mirror_state NULL), as the others; never a credit changed.
 */
export const ACCEPT_DOUBLE_LATE = `UPDATE sub_accept_double SET double_at = ?1, double_why = 'main_other_bytes_late'
     WHERE double_at IS NULL AND seq IN (SELECT a.seq FROM sub_accept a INDEXED BY sub_accept_at WHERE a.accepted_at >= ?2
       AND a.outcome IS NOT NULL AND a.mirror_state IS NULL)
     AND EXISTS (SELECT 1 FROM sub_accept a JOIN main_files f ON f.path = a.path AND f.load_gen = (SELECT load_gen FROM main_sync WHERE k = 1)
       WHERE a.seq = sub_accept_double.seq AND f.blob IS NOT a.git_blob
       AND EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND commit_sha != '' AND pending IS NULL))`;
/** (the cases recorded at a time: ACCEPT_ALERT_DOUBLE reads this batch's through it; also migration 0020) */
export const ACCEPT_DOUBLE_INDEXES = ["CREATE INDEX IF NOT EXISTS sub_accept_double_at ON sub_accept_double (double_at) WHERE double_at IS NOT NULL"];
/**
 * The double-credit RED ALERT (Julian, 19 Dec 2026 08:29Z: required before go-live). A row that would be, or is, credited
 * twice for its path raises a loud alert, and NOTHING else: no credit is ever revoked automatically, no point removed,
 * the row stays on its normal path (landing, mirror, outcome). The alert is three things at once:
 *  - a durable row in sub_accept_alert (one per receipt and kind, never cleared; forced 1: a drill),
 *  - counters in acceptSummary (redAlerts, real ones; redAlertDrills, forced ones; the first 50 in redAlertRows),
 *  - a log line per alert, `ACCEPT_RED_ALERT {json}` (console.error: the Worker's logs, which monitoring can grep).
 * Kinds, checked in every accept call (in its batch, read only but for the alert row):
 *  - 'would_double_credit' (shadow): a row of this call or of the fill window whose would-have-double-credited case
 *    (sub_accept_double, ACCEPT_DOUBLE_*) was recorded in this batch (detail: path_on_main or main_other_bytes);
 *  - 'credited_on_main' (live): a row credited at acceptance whose mirror is not done (mirror_state 'pending') while the
 *    index's main (main_files at load_gen, a published load) holds its path with other bytes (detail: main's blob);
 *  - 'credited_twice' (live): a receipt of this call credited at acceptance (state 'accepted') while another receipt of
 *    the same path is credited at acceptance too (detail: the other seq).
 * acceptRedAlertDrill forces one 'drill' alert for a shadow row (never a credited one), through the same row, counter
 * and log line, crediting nothing: the queue's 'accept_red_alert_drill {seq}'.
 */
export const ACCEPT_RED_ALERT_PREFIX = "ACCEPT_RED_ALERT";
// ?1 now ?2 the call's seqs (JSON) ?3 the call's own id (op: the log line reads the rows this call wrote, no other)
export const ACCEPT_ALERT_DOUBLE = `INSERT INTO sub_accept_alert (seq, kind, path, at, detail, op)
   SELECT d.seq, 'would_double_credit', a.path, ?1, d.double_why, ?3 FROM sub_accept_double d JOIN sub_accept a ON a.seq = d.seq
   WHERE d.double_at = ?1 AND (d.seq IN (SELECT value FROM json_each(?2)) OR d.double_why = 'main_other_bytes_late'
     OR d.seq IN (SELECT seq FROM sub_accept WHERE outcome IS NULL AND seq <= ${FILL_CUR} ORDER BY seq DESC LIMIT ${ACCEPT_FILL_WINDOW}))
   ON CONFLICT (seq, kind) DO NOTHING`;
export const ACCEPT_ALERT_ON_MAIN = `INSERT INTO sub_accept_alert (seq, kind, path, at, detail, op)
   SELECT a.seq, 'credited_on_main', a.path, ?1, 'main has ' || COALESCE(f.blob, 'no blob'), ?3 FROM sub_accept a INDEXED BY sub_accept_mirror_pending
     JOIN main_files f ON f.path = a.path AND f.load_gen = (SELECT load_gen FROM main_sync WHERE k = 1)
   WHERE a.mirror_state = 'pending' AND f.blob IS NOT a.git_blob
     AND EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND commit_sha != '' AND pending IS NULL) AND ?2 IS NOT NULL AND ?3 IS NOT NULL
   ON CONFLICT (seq, kind) DO NOTHING`;
// (Julian 19 Dec 13:36Z P1: with plain JOINs SQLite started from sub_queue_state (state = 'accepted'), every accepted
// row ever, on each accept. The order is fixed (CROSS JOIN): the call's seqs, their receipts and queue rows by primary
// key, then the receipts of the same path. Codex/Neon live-prep review, 19 Dec 21:07Z P1: "the receipts of the same
// path" was sub_receipts_path, EVERY receipt ever filed for that path (a popular problem: thousands, each with its queue
// row, read on every accept of it): unbounded. Now the other side is only the path's receipts CREDITED at acceptance,
// through the partial index sub_accept_credited_path (mirror_state IS NOT NULL: set in the same batch as the state
// 'accepted', lib/submitstore.ts acceptCreditStmts, never cleared), normally none or one per path, two exactly when this
// alert must fire. Each is still confirmed by its queue row (oq.state = 'accepted') by primary key.
// tests/acceptshadow.test.mjs checks the plan, with and without statistics, and with thousands of uncredited receipts
// of the same path.)
export const ACCEPT_ALERT_TWICE = `INSERT INTO sub_accept_alert (seq, kind, path, at, detail, op)
   SELECT r.seq, 'credited_twice', r.path, ?1, 'also credited: ' || MIN(o.seq), ?3
     FROM json_each(?2) s CROSS JOIN sub_receipts r ON r.seq = s.value
     CROSS JOIN sub_queue q ON q.seq = r.seq
     CROSS JOIN sub_accept o INDEXED BY sub_accept_credited_path ON o.path = r.path AND o.mirror_state IS NOT NULL
     CROSS JOIN sub_queue oq ON oq.seq = o.seq
   WHERE q.state = 'accepted' AND o.seq != r.seq AND oq.state = 'accepted' GROUP BY r.seq, r.path
   ON CONFLICT (seq, kind) DO NOTHING`;
const ALERT_READ = `SELECT seq, kind, path, at, detail, forced FROM sub_accept_alert INDEXED BY sub_accept_alert_at WHERE at = ?1 AND op = ?2 ORDER BY seq, kind`;
type AlertRow = { seq: number; kind: string; path: string; at: string; detail: string | null; forced: number };
function logRedAlerts(rows: AlertRow[]) {
  for (const x of rows) {
    console.error(`${ACCEPT_RED_ALERT_PREFIX} ${JSON.stringify({ seq: Number(x.seq), kind: x.kind, path: x.path, at: x.at, detail: x.detail,
      forced: Number(x.forced) === 1, action: "none: never revoked automatically; explain by hand (docs/accept-at-hz1.md)" })}`);
  }
}
/**
 * The drill (the queue's 'accept_red_alert_drill {seq}'): one forced RED ALERT for the shadow row seq (sub_accept, never
 * credited at acceptance: mirror_state NULL and its receipt not 'accepted'), recorded, counted and logged as a real one
 * but marked forced. Changes nothing else. {alerted: false} when there is no such row or it already had its drill.
 */
export async function acceptRedAlertDrill(db: D1Like, seq: number, now: Date): Promise<{ alerted: boolean }> {
  await ensureAcceptSchema(db);
  const at = now.toISOString(), op = crypto.randomUUID();
  const [ins, got] = (await db.batch([
    db.prepare(`INSERT INTO sub_accept_alert (seq, kind, path, at, detail, forced, op)
        SELECT a.seq, 'drill', a.path, ?2, 'forced in shadow', 1, ?3 FROM sub_accept a WHERE a.seq = ?1 AND a.mirror_state IS NULL
          AND NOT EXISTS (SELECT 1 FROM sub_queue q WHERE q.seq = a.seq AND q.state = 'accepted')
      ON CONFLICT (seq, kind) DO NOTHING`).bind(seq, at, op),
    db.prepare(`SELECT seq, kind, path, at, detail, forced FROM sub_accept_alert WHERE seq = ?1 AND kind = 'drill' AND op = ?2`).bind(seq, op),
  ])) as { meta?: { changes?: number }; changes?: number | bigint; results?: AlertRow[] }[];
  const n = Number(ins?.meta?.changes ?? ins?.changes ?? 0);
  if (n > 0) logRedAlerts(got.results ?? []);
  return { alerted: n > 0 };
}
/**
 * The final reservation of a path (Julian's P1, 19 Dec 2026 13:36Z, the cross-lane race: a pull request passed the
 * accepted-hold check, a site receipt of the same path was credited at acceptance after it, and the pull request still
 * landed: two credit identities for one path). One row per path in sub_path_reserve (migration 0014), taken in ONE D1
 * transaction by whichever comes first:
 *   - the accept (live only): a receipt credited at acceptance writes kind 'accept' (holder receipt:<seq>, no expiry) in
 *     the batch that credits it (PATH_RESERVE_ACCEPT), and is credited only when no live publish lease holds the path
 *     (ACCEPT_UPSERT's 'path_reserved': the check and the credit are one transaction);
 *   - a publisher (tools/path_reserve.sh, the queue's path_reserve action): right before every push that may land the
 *     path (tools/batch_pr.sh, tools/verdict_one.sh before tools/git_merge.sh and the merge API, tools/writer_publish.py,
 *     tools/site_batch.sh), kind 'publish' with a lease (expires_at), refused while a receipt credited at acceptance whose
 *     mirror is not done holds the path (any other receipt than the publisher's own, seq). A publisher that does not get
 *     the reservation does not push that path: it is held, never rejected for it, and no credit or point is ever revoked.
 * Ordering: D1 runs each batch as one transaction, one at a time. If the accept's batch runs first, the path is reserved
 * (and the receipt 'accepted') before the publisher's reservation is read: the publisher is refused and does not push.
 * If the publisher's runs first, its lease is live when the accept's batch evaluates the receipt: 'path_reserved',
 * not credited (the receipt lands or is rejected on the normal path, by the git rules against what the pull request
 * landed). A publisher pushes only right after its reservation answered ok (well within the lease: the reservation is
 * read again before every push attempt).
 * A crash between the reservation and the push (or a push whose answer was lost): the lease blocks acceptance until it
 * has expired AND the site's index of main was observed after that (main_sync.observed_at > expires_at, a published
 * load): a push made under the lease is then in the index, and path_on_main refuses the accept; a push that never
 * landed leaves the lease dead. So a lease is either honoured (its push is on main) or released by time; it never
 * holds a path forever and needs no release call. The accept's own reservation is final; it stops holding publishers
 * once its mirror is done (the bytes are on main: the git rules decide, as for any file on main).
 */
export const PATH_RESERVE_TTL_S = 1800, PATH_RESERVE_TTL_MIN_S = 300, PATH_RESERVE_TTL_MAX_S = 3600, PATH_RESERVE_MAX = 200;
/** SQL: the publish lease row alias p is live at now (an SQL expression): not expired, or the site's usable index of
 *  main has not been observed since it expired (a push made under it may not be in the index yet). */
export function publishLeaseLive(p: string, now: string): string {
  return `(${p}.kind = 'publish' AND (julianday(${p}.expires_at) >= julianday(${now}) OR NOT EXISTS (SELECT 1 FROM main_sync m
        WHERE m.k = 1 AND m.commit_sha != '' AND m.pending IS NULL AND m.observed_at IS NOT NULL
        AND julianday(m.observed_at) > julianday(${p}.expires_at))))`;
}
/** SQL: a receipt other than own (its seq, NULL: none) credited at acceptance holds path while its mirror is not done:
 *  its reservation row, or (rows credited before sub_path_reserve existed) its 'accepted' state itself. */
export function acceptHeld(path: string, own: string): string {
  return `(EXISTS (SELECT 1 FROM sub_path_reserve p LEFT JOIN sub_accept a ON a.seq = p.seq
        WHERE p.path = ${path} AND p.kind = 'accept' AND p.seq IS NOT ${own} AND a.mirror_state IS NOT 'done')
     OR EXISTS (SELECT 1 FROM sub_receipts r JOIN sub_queue q ON q.seq = r.seq AND q.state = 'accepted' LEFT JOIN sub_accept a ON a.seq = r.seq
        WHERE r.path = ${path} AND r.seq IS NOT ${own} AND a.mirror_state IS NOT 'done'))`;
}
/** The accept's final reservation (?1 the receipt's seq, ?2 now): written only once its receipt is 'accepted' (credited in
 *  this batch) and not mirrored yet; it replaces a publish lease (dead: the credit's own check refused a live one). */
export const PATH_RESERVE_ACCEPT = `INSERT INTO sub_path_reserve (path, kind, holder, seq, at, expires_at, op)
   SELECT r.path, 'accept', 'receipt:' || r.seq, r.seq, ?2, NULL, NULL FROM sub_receipts r
   WHERE r.seq = ?1 AND EXISTS (SELECT 1 FROM sub_queue q WHERE q.seq = ?1 AND q.state = 'accepted')
     AND NOT EXISTS (SELECT 1 FROM sub_accept a WHERE a.seq = ?1 AND a.mirror_state = 'done')
   ON CONFLICT (path) DO UPDATE SET kind = 'accept', holder = excluded.holder, seq = excluded.seq, at = excluded.at,
     expires_at = NULL, op = NULL WHERE sub_path_reserve.kind = 'publish'`;
/** A publisher's lease (?1 path, ?2 holder, ?3 now, ?4 expires, ?5 this call's op, ?6 its own receipt's seq or NULL):
 *  taken unless a receipt credited at acceptance holds the path; an earlier publisher's lease is taken over, never
 *  shortened (publishers do not exclude each other: the git rules decide between them, as before). */
const PATH_RESERVE_TAKE = `INSERT INTO sub_path_reserve (path, kind, holder, seq, at, expires_at, op)
   SELECT ?1, 'publish', ?2, ?6, ?3, ?4, ?5 WHERE NOT ${acceptHeld("?1", "?6")}
   ON CONFLICT (path) DO UPDATE SET kind = 'publish', holder = excluded.holder, seq = excluded.seq, at = excluded.at,
     expires_at = CASE WHEN sub_path_reserve.kind = 'publish' AND julianday(sub_path_reserve.expires_at) > julianday(excluded.expires_at)
       THEN sub_path_reserve.expires_at ELSE excluded.expires_at END, op = excluded.op
   WHERE NOT ${acceptHeld("?1", "?6")} AND NOT (sub_path_reserve.kind = 'accept' AND ?6 IS NOT NULL AND sub_path_reserve.seq IS ?6)`;
/** Per item [path, seq]: reserved by this call (?2 its op), or the receipt's own acceptance; else who holds it. */
const PATH_RESERVE_READ = `SELECT json_extract(j.value, '$[0]') AS path,
     EXISTS (SELECT 1 FROM sub_path_reserve p WHERE p.path = json_extract(j.value, '$[0]') AND (p.op = ?2
       OR (p.kind = 'accept' AND json_extract(j.value, '$[1]') IS NOT NULL AND p.seq IS json_extract(j.value, '$[1]')))) AS ok,
     COALESCE((SELECT p.seq FROM sub_path_reserve p WHERE p.path = json_extract(j.value, '$[0]') AND p.kind = 'accept'),
       (SELECT r.seq FROM sub_receipts r JOIN sub_queue q ON q.seq = r.seq AND q.state = 'accepted'
         WHERE r.path = json_extract(j.value, '$[0]') ORDER BY r.seq LIMIT 1)) AS by_seq
   FROM json_each(?1) j`;
export type PathReserveItem = { path: string; seq: number | null };
export type PathReserveBody = { holder: string; ttl: number; items: PathReserveItem[] };
/** The path_reserve body: {holder, items: [{path, seq?}] (or paths: [path]), ttl?} (1-200 distinct paths); null: bad. */
export function parsePathReserve(b: Record<string, unknown>): PathReserveBody | null {
  const holder = b.holder;
  if (typeof holder !== "string" || !/^[A-Za-z0-9:#@+,._-]{1,120}$/.test(holder)) return null;
  const ttl = b.ttl === undefined ? PATH_RESERVE_TTL_S : Number(b.ttl);
  if (!Number.isSafeInteger(ttl) || ttl < PATH_RESERVE_TTL_MIN_S || ttl > PATH_RESERVE_TTL_MAX_S) return null;
  const raw = Array.isArray(b.items) ? b.items : Array.isArray(b.paths) ? (b.paths as unknown[]).map((path) => ({ path })) : null;
  if (!raw || raw.length < 1 || raw.length > PATH_RESERVE_MAX) return null;
  const items: PathReserveItem[] = [], seen = new Set<string>();
  for (const x of raw) {
    const o = x as Record<string, unknown> | null;
    if (!o || typeof o !== "object" || typeof o.path !== "string" || !PATH_RE.test(o.path) || seen.has(o.path)) return null;
    if (o.seq !== undefined && o.seq !== null && !(Number.isSafeInteger(o.seq) && (o.seq as number) > 0)) return null;
    seen.add(o.path);
    items.push({ path: o.path, seq: o.seq === undefined || o.seq === null ? null : (o.seq as number) });
  }
  return { holder, ttl, items };
}
/** Takes the paths' publish leases in ONE transaction and reads back, per path, whether this call holds it (ok) or the
 *  receipt credited at acceptance that does (by). */
export async function pathReserve(db: D1Like, body: PathReserveBody, now: Date): Promise<{ until: string; results: Record<string, { ok: boolean; by?: string }> }> {
  await ensureAcceptSchema(db);
  const nowIso = now.toISOString(), until = new Date(now.getTime() + body.ttl * 1000).toISOString(), op = crypto.randomUUID();
  const stmts = body.items.map((it) => db.prepare(PATH_RESERVE_TAKE).bind(it.path, body.holder, nowIso, until, op, it.seq));
  stmts.push(db.prepare(PATH_RESERVE_READ).bind(JSON.stringify(body.items.map((it) => [it.path, it.seq])), op));
  const res = (await db.batch(stmts)) as { results?: { path: string; ok: number; by_seq: number | null }[] }[];
  const results: Record<string, { ok: boolean; by?: string }> = {};
  for (const it of body.items) results[it.path] = { ok: false, by: "unknown" };
  for (const r of res.at(-1)?.results ?? []) {
    results[r.path] = Number(r.ok) === 1 ? { ok: true } : { ok: false, by: r.by_seq === null || r.by_seq === undefined ? "unknown" : `receipt ${Number(r.by_seq)}` };
  }
  return { until, results };
}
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
// accept lane's: the site's own, laneAdmit) ?28 the oldest confirmation of main still usable for the PR ledger (now less
// PR_LEDGER_MAIN_USABLE_MS) ?29 the verified receipt's key_id ?30 its seq (hz1's own counter; both NULL: no verified
// receipt). env_commit_unknown and admit_stale both require main_sync to hold exactly ?27 in this
// statement: the check and the credit (AcceptDeps.live, same batch) are one transaction
const reason = (cond: string, name: string) => `CASE WHEN ${cond} THEN '${name},' ELSE '' END`;
// the PR ledger (contract 9: pr_ledger_c9_head and pr_ledger_c9_rows, below) can be read for this receipt: seeded, no
// generation in flight (gen = done_gen), through_at fresh (?23) and at or after the receipt was received, and the site's
// main usable (?28: confirmed within PR_LEDGER_MAIN_USABLE_MS)
const RECV = "(SELECT received_at FROM sub_receipts WHERE seq = ?1)";
const LEDGER_KNOWN = ledgerKnown(RECV, "?14", "?23", "?28");
// the path's blob in the index of main now (NULL: not on main as the index knows it)
const MAIN_BLOB = `(SELECT f.blob FROM main_files f WHERE f.path = ?3 AND f.load_gen = (SELECT load_gen FROM main_sync WHERE k = 1))`;
// (x.r, the reasons comma-joined, without the ledger's: empty when nothing else refuses)
const sansLedger = ACCEPT_LEDGER_REASONS.reduce((e, n) => `replace(${e}, ',${n},', ',')`, "(',' || x.r || ',')");
// (the row is refused receipt_reused: it then takes no receipt id, hz_key_id and hz_seq NULL)
const REUSED = "instr(',' || x.r || ',', ',receipt_reused,') > 0";
export const ACCEPT_UPSERT = `INSERT INTO sub_accept (seq, claim, path, sha256, git_blob, env_commit, lts_check_commit, toolchain,
     prereqs, bytes, job_id, attempt, failed_check, record, verdict_sig, key_id, sig_ok, accepted_at, updated_at, seen, would_credit, refuse_reason,
     snapshot_commit, checker_sha256, would_credit_sans_ledger, hz_key_id, hz_seq, first_would_credit, first_would_credit_sans_ledger, first_decided_at)
   SELECT ?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?17, ?18, ?19, ?20, ?10, ?11, ?12, ?13, ?14, ?14, 1, CASE WHEN x.r = '' THEN 1 ELSE 0 END, NULLIF(x.r, ''), ?21, ?22,
     CASE WHEN trim(${sansLedger}, ',') = '' THEN 1 ELSE 0 END,
     CASE WHEN ?30 IS NULL OR ${REUSED} THEN NULL ELSE ?29 END, CASE WHEN ?29 IS NULL OR ${REUSED} THEN NULL ELSE ?30 END,
     CASE WHEN x.r = '' THEN 1 ELSE 0 END, CASE WHEN trim(${sansLedger}, ',') = '' THEN 1 ELSE 0 END, CASE WHEN x.r = '' THEN ?14 END
   FROM (SELECT rtrim(?15 ||
     ${reason(`?29 IS NOT NULL AND ?30 IS NOT NULL AND EXISTS (SELECT 1 FROM sub_accept o WHERE o.hz_seq IS NOT NULL AND o.hz_key_id = ?29
        AND o.hz_seq = ?30 AND o.seq != ?1)`, "receipt_reused")} ||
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
     ${reason(`EXISTS (SELECT 1 FROM main_files f WHERE f.path = ?3 AND f.load_gen = (SELECT load_gen FROM main_sync WHERE k = 1))`, "path_on_main")} ||
     ${reason("EXISTS (SELECT 1 FROM sub_receipts r JOIN sub_queue q ON q.seq = r.seq WHERE r.path = ?3 AND r.seq < ?1 AND q.state IN ('queued', 'claimed'))", "earlier_outstanding")} ||
     ${reason(`EXISTS (SELECT 1 FROM sub_path_reserve p WHERE p.path = ?3 AND p.seq IS NOT ?1 AND ${publishLeaseLive("p", "?14")})`, "path_reserved")} ||
     ${reason(`?25 = 1 AND ${MAIN_BLOB} IS NOT ?26`, "pre_state_changed")} ||
     ${reason("?27 IS NULL OR NOT EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND commit_sha != '' AND commit_sha = ?27)", "admit_stale")} ||
     ${reason(ledgerFiling("?3", RECV, "?14", "?28"), "earlier_pr")} ||
     ${reason(`NOT ${LEDGER_KNOWN}`, "pr_ledger_unknown")}
   , ',') AS r) x WHERE true
   ON CONFLICT (seq) DO UPDATE SET claim = excluded.claim, path = excluded.path, sha256 = excluded.sha256, git_blob = excluded.git_blob,
     env_commit = excluded.env_commit, lts_check_commit = excluded.lts_check_commit, toolchain = excluded.toolchain,
     prereqs = excluded.prereqs, bytes = excluded.bytes, job_id = excluded.job_id, attempt = excluded.attempt,
     failed_check = excluded.failed_check, record = excluded.record, verdict_sig = excluded.verdict_sig, key_id = excluded.key_id,
     sig_ok = excluded.sig_ok, updated_at = excluded.updated_at, seen = sub_accept.seen + 1, would_credit = excluded.would_credit,
     would_credit_sans_ledger = excluded.would_credit_sans_ledger, refuse_reason = excluded.refuse_reason, snapshot_commit = excluded.snapshot_commit, checker_sha256 = excluded.checker_sha256,
     hz_key_id = excluded.hz_key_id, hz_seq = excluded.hz_seq,
     first_would_credit = CASE WHEN COALESCE(sub_accept.first_would_credit, sub_accept.would_credit) = 1 OR excluded.would_credit = 1
       THEN 1 ELSE 0 END,
     first_would_credit_sans_ledger = CASE WHEN COALESCE(sub_accept.first_would_credit_sans_ledger, sub_accept.would_credit_sans_ledger) = 1
       OR excluded.would_credit_sans_ledger = 1 THEN 1 ELSE 0 END,
     first_decided_at = CASE WHEN sub_accept.first_would_credit = 1 THEN COALESCE(sub_accept.first_decided_at, sub_accept.accepted_at)
       WHEN sub_accept.first_would_credit IS NULL AND sub_accept.would_credit = 1 THEN sub_accept.updated_at
       WHEN excluded.would_credit = 1 THEN excluded.updated_at ELSE NULL END
   WHERE sub_accept.mirror_state IS NULL`;   // (a row credited at acceptance is final: never re-evaluated)

export type AcceptDeps = {
  /** lib/hzreceipt.ts verifyReceipt with the configured keys bound. */
  verify: (receipt: unknown, expect: ReceiptExpect, now: Date) => Promise<ReceiptCheck>;
  /** lib/mainindex.ts MAIN_INDEX_MAX_AGE_MS or the Worker's setting (the door's freshness window). */
  maxAgeMs: number;
  /** OMA_ACCEPT_CREDIT only (else absent: shadow): lib/submitstore.ts acceptCreditStmts, run in the same batch right after
   *  each file's row, so a file is credited at acceptance only on that row's own evaluation. */
  live?: (seq: number, claim: string, now: Date) => D1Stmt[];
  /** The PR ledger's freshness (default PR_LEDGER_MAX_LAG_MS): read in SQL, in the row's own statement. */
  ledgerMaxLagMs?: number;
};

let schemaDone: WeakSet<object> = new WeakSet();
/** sub_accept and its view, once per database per isolate (CREATE ... IF NOT EXISTS); a sub_accept created without the
 *  receipt id columns (0002, older code) gets them (ACCEPT_HZ_ALTERS, each only when missing; a concurrent add is the
 *  same column), then their unique index. */
export async function ensureAcceptSchema(db: D1Like) {
  if (schemaDone.has(db as object)) return;
  await db.batch(ACCEPT_SCHEMA.map((s) => db.prepare(s)));
  try { await db.prepare("SELECT hz_key_id, hz_seq FROM sub_accept LIMIT 0").all(); } catch {
    for (const a of ACCEPT_HZ_ALTERS) {
      try { await db.prepare(a).run(); } catch (e) { if (!/duplicate column/i.test(String(e))) throw e; }
    }
  }
  await db.prepare(ACCEPT_HZ_INDEX).run();
  try { await db.prepare("SELECT first_would_credit, first_would_credit_sans_ledger, first_decided_at FROM sub_accept LIMIT 0").all(); } catch {
    for (const a of ACCEPT_FIRST_ALTERS) {
      try { await db.prepare(a).run(); } catch (e) { if (!/duplicate column/i.test(String(e))) throw e; }
    }
  }
  // (the view on the first decision: replaced once, when it has no last_would_credit yet)
  try { await db.prepare("SELECT last_would_credit FROM sub_accept_vs_outcome LIMIT 0").all(); } catch {
    await db.batch(ACCEPT_VIEW_FIRST.map((q) => db.prepare(q)));
  }
  await db.batch(ACCEPT_DOUBLE_INDEXES.map((q) => db.prepare(q)));
  schemaDone.add(db as object);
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
  const ledgerMainFrom = new Date(now.getTime() - PR_LEDGER_MAIN_USABLE_MS).toISOString();
  const nowIso = now.toISOString(), usableFrom = new Date(now.getTime() - deps.maxAgeMs).toISOString();
  const stmts = [];
  const sigOk = new Map<number, boolean>();
  for (const f of files) {
    // (claim and gitBlob: hz1's record carries its own seq, bound to this receipt by this claim's batch, path, sha256, blob)
    const rc = await deps.verify(f.receipt, { seq: f.seq, path: f.path, sha256: f.sha256, claim, gitBlob: f.gitBlob }, now);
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
    // (the receipt's id, hz1's (key_id, seq): only from a VERIFIED record; ACCEPT_UPSERT refuses it held by another row)
    const hzKey = rc.ok && rec && typeof rec.key_id === "string" ? rec.key_id : null;
    const hzSeq = rc.ok && rec && Number.isSafeInteger(rec.seq) ? (rec.seq as number) : null;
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
      f.replaces.declared ? 1 : 0, f.replaces.blob, f.admitAt, ledgerMainFrom,
      // (?29, ?30: the verified receipt's own id, both or neither; an unverified one never takes a slot)
      hzKey !== null && hzSeq !== null ? hzKey : null, hzKey !== null && hzSeq !== null ? hzSeq : null,
    ));
    // (a would-have-double-credited case: an earlier evaluation would have credited it, this one hits path_on_main)
    stmts.push(db.prepare(ACCEPT_DOUBLE_REEVAL).bind(f.seq, nowIso), db.prepare(ACCEPT_DOUBLE_FIRST).bind(f.seq, nowIso));
    // (live: the credit's final reservation of the path, in the same transaction, only once the receipt is 'accepted')
    if (deps.live) stmts.push(...deps.live(f.seq, claim, now), db.prepare(PATH_RESERVE_ACCEPT).bind(f.seq, nowIso));
  }
  const seqs = JSON.stringify(files.map((f) => f.seq)), op = crypto.randomUUID();
  // (the RED ALERTs: after the double cases are recorded and the live credits written, before the fill closes rows)
  stmts.push(db.prepare(ACCEPT_FILL_ADVANCE), db.prepare(ACCEPT_DOUBLE_FILL).bind(nowIso),
    db.prepare(ACCEPT_DOUBLE_LATE).bind(nowIso, new Date(now.getTime() - ACCEPT_SUMMARY_WINDOW_MS).toISOString()),
    db.prepare(ACCEPT_ALERT_DOUBLE).bind(nowIso, seqs, op), db.prepare(ACCEPT_ALERT_ON_MAIN).bind(nowIso, seqs, op), db.prepare(ACCEPT_ALERT_TWICE).bind(nowIso, seqs, op),
    db.prepare(ACCEPT_OUTCOME_FILL).bind(nowIso), db.prepare(ALERT_READ).bind(nowIso, op));
  // (credited: the row is in state 'accepted' now, whether this call or an earlier one made it so: a retry answers the same)
  stmts.push(db.prepare(`SELECT a.seq, a.would_credit, a.would_credit_sans_ledger, a.refuse_reason, q.state FROM sub_accept a LEFT JOIN sub_queue q ON q.seq = a.seq
      WHERE a.seq IN (SELECT value FROM json_each(?)) ORDER BY a.seq`).bind(seqs));
  const res = (await db.batch(stmts)) as { results?: { seq: number; would_credit: number; would_credit_sans_ledger: number; refuse_reason: string | null; state: string | null }[] }[];
  logRedAlerts((res.at(-2)?.results ?? []) as unknown as AlertRow[]);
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
 * The kill switch set on its own (the queue's 'accept_kill' action; the live-reserve review, Codex + Neon P1 3): a runner
 * whose recheck outbox could not reach the site, nor be uploaded (tools/site_batch.sh --recheck-lost, recheck_kill_post),
 * writes the SAME D1 row a re-check mismatch writes (sub_meta 'accept_kill': what, when, the run, the seqs it holds), so
 * every accepting lane holds as it already does for a mismatch (the 'accept' action 503 accept_killed, the accept lane's
 * gate, the mirror 409, owed and ACCEPT_CREDITABLE) until an operator removes it. INSERT OR IGNORE: an earlier record
 * (a mismatch's) is kept. No new table: sub_meta is the store's own (lib/submitstore.ts init, CREATE TABLE IF NOT EXISTS).
 * Returns the record now in D1 (null: not set, which the caller answers as not killed).
 */
export async function acceptKillSet(db: D1Like, rec: { why: string; run: string | null; seqs: number[] }, now: Date): Promise<string | null> {
  await db.prepare("INSERT OR IGNORE INTO sub_meta (k, v) VALUES (?1, ?2)")
    .bind(ACCEPT_KILL_KEY, JSON.stringify({ at: now.toISOString(), why: rec.why.slice(0, 300), run: rec.run, seqs: rec.seqs.slice(0, 50) })).run();
  const r = await acceptKillRecord(db);
  return r === "unreadable" ? null : r;
}

/**
 * A runner's re-check of files credited (or that would be credited) at acceptance (the queue's 'recheck' action; the lane
 * re-checks about one accept in N through its own checking path when its RECHECK_ONE_IN=N, default 0: none; 100 meant;
 * tools/site_batch_remote.sh r_verdict, tools/site_batch.sh recheck_report): each result is stored on its row
 * (recheck ok|mismatch; a mismatch is never overwritten); ONE mismatch writes the kill switch's D1 row (sub_meta 'accept_kill': what, when) in the same
 * batch, so every later accept write and mirror call is refused until an operator removes it. Never a credit, a state
 * or points. Returns whether the switch is now set.
 */
export async function acceptRecheck(db: D1Like, items: { seq: number; match: boolean; detail: string }[], now: Date): Promise<{ killed: boolean; results: { seq: number; ok: boolean }[] }> {
  await ensureAcceptSchema(db);
  const nowIso = now.toISOString(), stmts: D1Stmt[] = [];
  for (const it of items) {
    // (a recorded mismatch is permanent (live-prep review P2, 19 Dec 21:07Z): a later result for the same row, a match
    // from another runner or a resend, never turns 'mismatch' back into 'ok', and a second mismatch keeps the first's
    // time; only a row not yet 'mismatch' is written. The kill row is INSERT OR IGNORE: the first record stays too)
    stmts.push(db.prepare("UPDATE sub_accept SET recheck = ?2, recheck_at = ?3 WHERE seq = ?1 AND (recheck IS NULL OR recheck != 'mismatch')")
      .bind(it.seq, it.match ? "ok" : "mismatch", nowIso));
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
 * wouldDoubleCredit: the rows of the window that would have been credited at acceptance and then hit path_on_main
 * (ACCEPT_DOUBLE_*; the go-live gate requires 0 or each explained), the first 50 in wouldDoubleCreditRows.
 * Only the rows accepted in the last `windowMs` (default ACCEPT_SUMMARY_WINDOW_MS, 7 days; at most 90), read through the
 * index sub_accept_at (r2 review P2: the counts and the done-5,000 read scanned all history); the pending rows are
 * counted whole (the partial index sub_accept_mirror_pending: a wedged mirror is never out of the window).
 */
export const ACCEPT_SUMMARY_WINDOW_MS = 7 * 86_400_000;
export async function acceptSummary(db: D1Like, now: Date, windowMs = ACCEPT_SUMMARY_WINDOW_MS) {
  await ensureAcceptSchema(db);
  const w = Number.isFinite(windowMs) && windowMs > 0 ? Math.min(windowMs, 90 * 86_400_000) : ACCEPT_SUMMARY_WINDOW_MS;
  const since = new Date(now.getTime() - w).toISOString();
  const [g, m, pm, dc, ra, rc] = (await db.batch([
    db.prepare(`SELECT would_credit, would_credit_sans_ledger, refuse_reason, outcome, COUNT(*) AS n FROM sub_accept_vs_outcome
      WHERE accepted_at >= ?1 GROUP BY would_credit, would_credit_sans_ledger, refuse_reason, outcome`).bind(since),
    // (the lag of the newest 5000 mirrored rows of the window; the pending rows counted whole and their oldest read through
    // the partial index sub_accept_mirror_pending: before, the 5000 oldest rows of any state hid a wedged mirror after ~17 h)
    db.prepare(`SELECT accepted_at, mirror_at FROM sub_accept INDEXED BY sub_accept_at WHERE accepted_at >= ?1 AND mirror_state = 'done'
      ORDER BY accepted_at DESC LIMIT 5000`).bind(since),
    db.prepare(`SELECT COUNT(*) AS n, MIN(accepted_at) AS oldest FROM sub_accept INDEXED BY sub_accept_mirror_pending WHERE mirror_state = 'pending'`),
    // (the would-have-double-credited cases of the window: counted whole, the first 50 listed to be explained)
    db.prepare(`SELECT d.seq, a.path, d.double_why, d.double_at, d.credit_at, COUNT(*) OVER () AS n FROM sub_accept_double d JOIN sub_accept a ON a.seq = d.seq
      WHERE d.double_at IS NOT NULL AND a.accepted_at >= ?1 ORDER BY d.seq LIMIT 50`).bind(since),
    // (the RED ALERTs raised in the window: the first 50, then the counts, real and forced)
    db.prepare(`SELECT seq, kind, path, at, detail, forced FROM sub_accept_alert INDEXED BY sub_accept_alert_at WHERE at >= ?1 ORDER BY at, seq LIMIT 50`).bind(since),
    db.prepare(`SELECT COALESCE(SUM(forced = 0), 0) AS real, COALESCE(SUM(forced = 1), 0) AS drills FROM sub_accept_alert INDEXED BY sub_accept_alert_at WHERE at >= ?1`).bind(since),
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
    // (go-live gate: 0, or each one explained; ACCEPT_DOUBLE_*)
    wouldDoubleCredit: Number(dc.results?.[0]?.n ?? 0),
    wouldDoubleCreditRows: (dc.results ?? []).map((x) => ({ seq: Number(x.seq), path: String(x.path), why: String(x.double_why), at: String(x.double_at), creditAt: String(x.credit_at) })),
    // (RED ALERT: never revoked automatically; each one explained by hand. Drills counted apart)
    redAlerts: Number(rc.results?.[0]?.real ?? 0), redAlertDrills: Number(rc.results?.[0]?.drills ?? 0),
    redAlertRows: (ra.results ?? []).map((x) => ({ seq: Number(x.seq), kind: String(x.kind), path: String(x.path), at: String(x.at), detail: x.detail === null ? null : String(x.detail), forced: Number(x.forced) === 1 })),
    mirror: { done: lags.length, medianLagS: lags.length ? lags[Math.floor(lags.length / 2)] : null, maxLagS: lags.length ? lags[lags.length - 1] : null, pending, oldestPendingS },
  };
}

// --- the PR ledger bridge (gap B) --------------------------------------------------------------------------------------
/**
 * The Worker cannot reach the writer Postgres, so the PR ingester (tools/pr_ledger.py, .github/workflows/pr-ingest.yml,
 * Julian's pr-ingest r10, 718e5ee) pushes per path the earliest pull request that may still land it (filing_at, pr,
 * merged, blob; null: none) into D1 with the queue's 'pr_ledger_put' (OIDC). The contract is CONTRACT 12 (pr-ingest
 * r14's docs/pr-ledger-put.md, julianibarz/open-math-agents pr-ingest-r14 2a13517, as r15 8c72779 has it; section 10
 * items 13-24 its receiver checklist, section 11 its 77 vectors: tests/pr_ledger_c12_vectors.jsonl,
 * tests/acceptledger12.test.mjs. Rollout step 2: deploy; confirm probes show contract 12 for 10 min; no invalidation by
 * the Worker: older coverage reads UNKNOWN via c12_gen, and the r15 sender reseeds): contract 11
 * plus "contract": 12 REQUIRED on every chunk and every invalidate (missing or any other value: 400; an r12/r13 sender
 * never sends it, so none of its requests lands; an r10/r11 one is refused besides by from_at), every answer naming 12,
 * an invalidate and a main reset clearing from_at, a seeded head with from_at NULL read UNKNOWN (and still taking a
 * delta, which never sets it), and (round 3, Codex + Neon; r15 item 19) coverage BOUND TO ITS WRITER: the head's
 * c12_gen is the done_gen of the last generation contract-12 code completed (a seed's final chunk sets it; a delta's
 * moves it on only while it already equals done_gen, the base it built on), and nothing reads the ledger unless
 * c12_gen = done_gen (ledgerSeededC12, in ledgerKnown; the answer's seeded and a delta's acceptance are the head's
 * own, vectors 74-75). Any generation older code completes (a contract-11 Worker after a
 * rollback, one still draining, a restore of a backup it wrote) moves done_gen without it, so it reads UNKNOWN by
 * construction, never on a one-time mark. After a backup restore, invalidate anyway (publishers stopped): a restore of
 * contract-12 coverage is consistent in itself but older than what the sender has published since.
 * Contract 11 is pr-ingest r12's docs/pr-ledger-put.md (julianibarz/open-math-agents pr-ingest-r12 ccc130d): contract 10 (r10's: contract 9, r9 76441df, plus the
 * invalidation epoch below and a seed that replaces the ledger; tests/acceptledger10.test.mjs) plus three changes:
 * every chunk carries from_at (a seed's final chunk: its coverage start, ISO; every other chunk null; the key
 * required, so a contract-10 chunk is a 400); a seed's base_gen is the doneGen it replaces (an integer >= 0 on every
 * chunk; part 0 of a seed on another base is 409 base_gen, after stale_epoch and stale_gen, checked in the write too);
 * the head keeps the last complete seed's from_at and the reader is UNKNOWN while it is unset or the receipt was
 * received before it. Rollout: the column's first use (its runtime ADD COLUMN) invalidates every contract-10 coverage
 * (prLedgerC11Rollout). r13 (pr-ingest-r13 4d4dc7b, section 10 items 7-12) adds nothing to the wire; its items are
 * here: from_at IS NOT NULL in ledgerKnown (7), one head DDL (8, lib/submitstore.ts PR_LEDGER_HEAD_DDL), the empty
 * head's INSERT on base_gen 0 only (9), the stage DELETE at rollout (10), and the rollback's invalidation
 * (12, tools/pr_ledger_c11_rollback.sql). Contract 12 (r14 items 15 and 17; Codex + Neon review of the c11 receiver):
 * an invalidate and a main reset (lib/submitstore.ts ledgerMainReset) also clear from_at, so a seed an older Worker
 * completes after them (from_at untouched) is never read with a stale coverage start, and a rollback then a re-upgrade
 * invalidates again; migrations 0012, 0017 and 0018 are no-ops (the runtime ADD COLUMNs, which tolerate the column, and
 * the DDL are the only places that add epoch, from_at and c12_gen).
 * Each request is handled in ONE D1 batch; on any 400 or 409 nothing is written. The sender never releases a hold: the site does, by one
 * rule (a merged row reads free only on its usable main's exact blob, below).
 *  - the PROBE {probe: true} (no other field): changes nothing, answers the state.
 * Every request's own text (the route's) has each key once, in every object (round 3: JSON.parse keeps the last of two;
 * a duplicate, of any key, is a 400), "contract" spelled exactly 12.
 *  - INVALIDATE {invalidate: true, reason, contract: 12} (reason ^[a-z][a-z0-9-]{0,39}$, no other field): epoch + 1, seeded = false and no
 *    generation open (next_part NULL: a later part of the one in flight gets 409 out_of_order; its staged rows are
 *    dropped), from_at NULL (contract 12). gen, done_gen, through_at and the rows are kept. Unknown until a later seed's final chunk. Idempotent.
 *  - a CHUNK {gen, part, parts, seed, base_gen, final, through_at, from_at, rows, epoch, contract: 12} (every field, no other; 400 otherwise): epoch
 *    the answer's epoch the sender read before preparing it (an integer >= 0; r3 review 08:09Z, an addition to contract 9's
 *    section 3.1 the sender must send); gen an
 *    integer 1..2^53-1; 0 <= part < parts; final == (part == parts - 1); base_gen an integer >= 0 (contract 11: a seed's too);
 *    from_at (contract 11) an ISO time on a seed's final chunk, not after its through_at, null on every other;
 *    through_at an ISO time at most 5 min ahead on the final chunk, null on any other; rows at most 2,000 of exactly
 *    {path, filing_at, pr, merged, blob}, each path once: filing_at (ISO) and pr (integer > 0) both set or both null;
 *    merged a boolean, true only with a filing; blob 40 lowercase hex or null, set only when merged (merged with blob
 *    null: that merge deleted the path).
 *  - 409: first, any part, epoch not the site's (an invalidate came after it was prepared) [stale_epoch]; then in
 *    contract 9's order. Part 0: gen <= the site's gen [stale_gen]; a delta while not seeded (never, or
 *    invalidated) [seed_required]; a delta while a generation is in flight, gen != done_gen [gen_in_flight: a delta
 *    never takes over an incomplete generation, only a seed does; r3 answered seed_required here, the same rule]; a
 *    delta, or (contract 11) a seed, whose base_gen is not done_gen [base_gen]. A later part: no generation open, or not the next part of the same
 *    gen, seed, parts and base_gen [out_of_order]. Each is checked again INSIDE the write (the head's conditional
 *    upsert): a request that lost a race is answered from the state it lost to, never applied.
 *  - the rows are STAGED (pr_ledger_c9_stage, per gen; a new gen's part 0 drops what an older one left there) and reach
 *    pr_ledger_c9_rows only with the FINAL chunk: its request first marks the generation as publishing (next_part =
 *    parts, a part no chunk can have: any later part is out_of_order, a delta's part 0 gen_in_flight, the reader
 *    unknown), then copies the staged rows PR_LEDGER_MAX_ROWS at a time, one D1 batch each (r3 review P2: a 6,000-row
 *    generation was copied by one statement in one request), and the batch that copies the last of them sets done_gen
 *    = gen, next_part NULL and, for a seed, seeded and through_at = ITS through_at (a store reset is published as it
 *    is), for a delta through_at = max(old, its). A SEED REPLACES THE LEDGER (contract 10, section 3.5): that same last
 *    batch and the ones after it (PR_LEDGER_MAX_ROWS a batch, by the index pr_ledger_c9_rows_gen; completion waits for
 *    the last), before seeded is set, delete every pr_ledger_c9_rows row the seed's generation did not stage (the rows it
 *    copied carry gen = the seed's gen; a row of any other gen is a path the seed did not carry), under the head's own
 *    completion guard (this request's op, the seed's gen and epoch, its generation publishing, nothing of it still
 *    staged); a delta only upserts its rows. A final request cut short leaves the generation publishing (unknown);
 *    the same final chunk sent again resumes it (re-staged, the copy goes on), anything else waits for a new seed. Rows
 *    copied before such a cut stay (each a per-path fact of that later generation; the ledger reads unknown until a
 *    generation completes). (r2 review P1-c; Julian, 19 Dec 2026: compatible with contract 9, whose reader reads
 *    unknown while gen != done_gen, so a row is never read before its generation completes either way.)
 * Answer (every 200) {ok, contract: 12, applied (rows staged by this chunk; 0: a probe or an invalidate), throughAt,
 * seeded, gen (the last part 0 applied), doneGen (the last final chunk applied), mainSha, epoch (invalidates so far)}:
 * mainSha the commit of main the site's index describes while that main is USABLE (published, not loading,
 * main_observed_at set, within PR_LEDGER_MAIN_USABLE_MS = 30 min and not after now), else null.
 * The accept reads it in SQL, in its own transaction, after the receipt's signature (ACCEPT_UPSERT, ledgerKnown and
 * ledgerFiling below): 'pr_ledger_unknown' unless seeded by contract 12 (c12_gen = done_gen), gen == done_gen, through_at set and at most
 * PR_LEDGER_MAX_LAG_MS (60 min) behind now, the receipt received at or before it and (contract 11) at or after the
 * head's from_at (set), and the site's main usable; else
 * 'earlier_pr' when the path's row is a filing at or before the receipt was received, or a MERGED row whatever its
 * filing time (review P1-7: the merge lands the path). A row with filing_at null is no filing; a merged row is none only
 * while the usable main (main_files at main_sync.load_gen) has the path at exactly its blob (blob null: lacks the path);
 * any other row is a filing. A full load of the site's index of main, or its invalidation (main rolled back), makes the
 * ledger unknown in the same transaction (seeded = 0, epoch + 1: lib/submitstore.ts mainSync and mainInvalidate, review
 * P1-2), until the sender's next seed, read against the main as it is now.
 * Tables (CONTRACT 9, migrations 0011_pr_ledger_c9.sql and 0016_pr_ledger_rows_gen.sql (0012, 0017 and 0018 are no-ops:
 * epoch, from_at and c12_gen are added by ensurePrLedgerSchema), also created on first use): pr_ledger_c9_head,
 * pr_ledger_c9_rows and pr_ledger_c9_stage. r8's pr_ledger_head and pr_ledger_stage (0009) and pr_ledger_paths (0006) are no longer read or
 * written (no DROP): their rows lack merged and blob, their head cannot say "no generation open", and a head seeded
 * under r8 must never vouch for rows that do not carry contract 9's holds.
 */
/** Migration 0016_pr_ledger_rows_gen.sql's statement: a seed's replace finds the rows of other generations by it. */
export const PR_LEDGER_ROWS_GEN_INDEX = "CREATE INDEX IF NOT EXISTS pr_ledger_c9_rows_gen ON pr_ledger_c9_rows (gen)";
export const PR_LEDGER_SCHEMA = [
  `CREATE TABLE IF NOT EXISTS pr_ledger_c9_head (k INTEGER PRIMARY KEY CHECK (k = 1), gen INTEGER NOT NULL, next_part INTEGER,
     gen_parts INTEGER NOT NULL, gen_seed INTEGER NOT NULL, gen_base INTEGER, done_gen INTEGER NOT NULL, seeded INTEGER NOT NULL,
     through_at TEXT, op TEXT, invalid_reason TEXT, invalid_at TEXT, updated_at TEXT NOT NULL, epoch INTEGER NOT NULL DEFAULT 0,
     from_at TEXT, c12_gen INTEGER)`,
  `CREATE TABLE IF NOT EXISTS pr_ledger_c9_rows (path TEXT PRIMARY KEY, filing_at TEXT, pr INTEGER, merged INTEGER NOT NULL,
     blob TEXT, gen INTEGER NOT NULL, updated_at TEXT NOT NULL) WITHOUT ROWID`,
  PR_LEDGER_ROWS_GEN_INDEX,
  `CREATE TABLE IF NOT EXISTS pr_ledger_c9_stage (gen INTEGER NOT NULL, path TEXT NOT NULL, filing_at TEXT, pr INTEGER,
     merged INTEGER NOT NULL, blob TEXT, PRIMARY KEY (gen, path)) WITHOUT ROWID`,
];
/**
 * The contract the answer names, and (contract 12, r14 item 14) the "contract" every chunk and invalidate must carry: 12.
 * Every sender checks the contract of every answer, its probe's first, and puts nothing unless it is its own; and the
 * receiver refuses (400) every chunk and invalidate without "contract": 12, so an r12/r13 sender (contract 11, no such
 * key) lands nothing even if it never probed, and an r10/r11 sender's chunks are refused besides (no from_at). Probes
 * keep their shape ({probe: true}, any other key a 400), so any sender can read which contract a site answers.
 */
export const PR_LEDGER_CONTRACT = 12;
export const PR_LEDGER_MAX_LAG_MS = 60 * 60_000;
/** Contract 9 section 7: the site's main is usable while confirmed within 30 min (MAIN_USABLE, tools/pr_ledger.py). */
export const PR_LEDGER_MAIN_USABLE_MS = 30 * 60_000;
export const PR_LEDGER_MAX_ROWS = 2000;
let ledgerSchemaDone: WeakSet<object> = new WeakSet();
export async function ensurePrLedgerSchema(db: D1Like) {
  if (ledgerSchemaDone.has(db as object)) return;
  await db.batch(PR_LEDGER_SCHEMA.map((s) => db.prepare(s)));
  // (a head created by 0011 before 0012: its epoch column, added here when missing; a concurrent add is the same column)
  try { await db.prepare("SELECT epoch FROM pr_ledger_c9_head LIMIT 0").all(); } catch {
    try { await db.prepare(PR_LEDGER_EPOCH_ALTER).run(); } catch (e) { if (!/duplicate column/i.test(String(e))) throw e; }
  }
  // (contract 11: a head created before it gets its from_at column here, in ONE batch with the invalidation of every
  // contract-10 coverage (prLedgerC11Rollout); a concurrent add, or one by lib/submitstore.ts ensureLedgerHead, fails as
  // a whole with "duplicate column" and is ignored: the other one did both. Contract 12: this, not migration 0017 (a
  // no-op), adds the column, so either order of the migration and the Worker is safe)
  try { await db.prepare("SELECT from_at FROM pr_ledger_c9_head LIMIT 0").all(); } catch {
    try { await db.batch(prLedgerC11Rollout(db, true, new Date())); } catch (e) { if (!/duplicate column/i.test(String(e))) throw e; }
  }
  // (contract 12, round 3: the head's c12_gen (ledgerSeededC12), added here when missing, NULL: a head from before it
  // reads unknown until a contract-12 seed completes; no invalidation needed, none done)
  try { await db.prepare("SELECT c12_gen FROM pr_ledger_c9_head LIMIT 0").all(); } catch {
    try { await db.prepare(PR_LEDGER_C12_ALTER).run(); } catch (e) { if (!/duplicate column/i.test(String(e))) throw e; }
  }
  // (and, every first use: a head seeded without a coverage start, a contract-10 seed applied by an older Worker still
  // serving during the rollout, is invalidated the same way; idempotent, never touches a contract-11 seed or one in flight;
  // liveness only since round 3: such a head is unknown by c12_gen already)
  await db.batch(prLedgerC11Rollout(db, false, new Date()));
  ledgerSchemaDone.add(db as object);
}
/** The head's from_at column (contract 11: the last complete seed's from_at, the coverage start), added at runtime by
 *  ensurePrLedgerSchema (and lib/submitstore.ts ensureLedgerHead), never by a migration (0017 is a no-op, contract 12). */
export const PR_LEDGER_FROM_ALTER = "ALTER TABLE pr_ledger_c9_head ADD COLUMN from_at TEXT";
/** The invalid_reason of the contract-11 rollout's invalidation. */
export const PR_LEDGER_C11_REASON = "contract-11";
/**
 * Contract 11's rollout (section 10.5): no contract-10 coverage stays readable. A head without from_at (every head
 * before this column existed, and a seed an older Worker completes during the rollout) gets what an invalidate does,
 * acknowledged by the next probe: epoch + 1, seeded = 0, next_part NULL (a generation in flight is dead), its staged
 * rows dropped; gen, done_gen, through_at and the rows kept. alter: with the column's ALTER first, in the same batch
 * (lib/submitstore.ts ensureLedgerHead runs the same). Condition: from_at NULL and seeded = 1, or (alter) anything at all: a head that existed
 * before the column was added. A contract-11 seed always sets from_at, so a later run never touches its coverage, nor a
 * first contract-11 seed in flight (seeded = 0). The reader also requires from_at (ledgerKnown), so even a head this
 * has not reached yet reads unknown.
 */
export function prLedgerC11Rollout(db: D1Like, alter: boolean, now: Date): D1Stmt[] {
  const op = crypto.randomUUID(), at = now.toISOString();
  return [
    ...(alter ? [db.prepare(PR_LEDGER_FROM_ALTER)] : []),
    db.prepare(`UPDATE pr_ledger_c9_head SET seeded = 0, next_part = NULL, op = ?1, invalid_reason = ?2, invalid_at = ?3, updated_at = ?3,
        epoch = epoch + 1 WHERE k = 1 AND from_at IS NULL AND (?4 = 1 OR seeded = 1)`).bind(op, PR_LEDGER_C11_REASON, at, alter ? 1 : 0),
    db.prepare("DELETE FROM pr_ledger_c9_stage WHERE EXISTS (SELECT 1 FROM pr_ledger_c9_head WHERE k = 1 AND op = ?1)").bind(op),
  ];
}
/**
 * Contract 12, round 3 (Codex + Neon, r14 review P1-1): coverage bound to its writer. The head's c12_gen column: the
 * done_gen of the last generation contract-12 code completed (prLedgerPut's final batch: a seed's sets it; a delta's
 * moves it on only while it already equals done_gen). Added at runtime only (ensurePrLedgerSchema, lib/submitstore.ts
 * ensureLedgerHead; "duplicate column" tolerated), in the DDL for a new head; migration 0018 is a no-op.
 */
export const PR_LEDGER_C12_ALTER = "ALTER TABLE pr_ledger_c9_head ADD COLUMN c12_gen INTEGER";
/** SQL: the head h is seeded BY CONTRACT 12: seeded, and its last complete generation completed by contract-12 code.
 *  The one predicate of every reader (ledgerKnown: the accept's ACCEPT_UPSERT and prLedgerRead). */
export function ledgerSeededC12(h: string): string {
  return `(${h}.seeded = 1 AND ${h}.c12_gen IS NOT NULL AND ${h}.c12_gen = ${h}.done_gen)`;
}
/** The head's invalidation epoch column (added at runtime only: migration 0012 is a no-op since contract 12). */
export const PR_LEDGER_EPOCH_ALTER = "ALTER TABLE pr_ledger_c9_head ADD COLUMN epoch INTEGER NOT NULL DEFAULT 0";
export function resetPrLedgerSchema() { ledgerSchemaDone = new WeakSet(); }

/**
 * The reader's SQL (one definition, used by ACCEPT_UPSERT and prLedgerRead). Arguments are SQL expressions: recv the
 * receipt's received_at, now, lagFrom (now less PR_LEDGER_MAX_LAG_MS), mainFrom (now less PR_LEDGER_MAIN_USABLE_MS),
 * path. ledgerMain: the site's main usable (the same predicate as the answer's mainSha): main_observed_at set, within
 * PR_LEDGER_MAIN_USABLE_MS and NOT after now (no tolerance: the queue stores it clamped to the site's own clock, so a
 * later one is a bad record, never a usable main).
 */
export function ledgerMain(now: string, mainFrom: string): string {
  return `EXISTS (SELECT 1 FROM main_sync WHERE k = 1 AND commit_sha != '' AND pending IS NULL
        AND observed_at IS NOT NULL AND julianday(observed_at) >= julianday(${mainFrom}) AND julianday(observed_at) <= julianday(${now}))`;
}
// (contract 11: from_at, the last complete seed's coverage start, must be set (a head seeded under contract 10, or by
// an older Worker during the rollout, never vouches for anything) and the receipt received at or after it (section 6):
// a PR closed or merged before it was never read) (contract 12, round 3: and seeded by contract 12, ledgerSeededC12: a
// generation older code completed never vouches for anything either)
export function ledgerKnown(recv: string, now: string, lagFrom: string, mainFrom: string): string {
  return `(EXISTS (SELECT 1 FROM pr_ledger_c9_head h WHERE h.k = 1
        AND ${ledgerSeededC12("h")} AND h.gen = h.done_gen AND h.through_at IS NOT NULL AND julianday(h.through_at) >= julianday(${lagFrom})
        AND julianday(h.through_at) >= julianday(${recv})
        AND h.from_at IS NOT NULL AND julianday(${recv}) >= julianday(h.from_at)) AND ${ledgerMain(now, mainFrom)})`;
}
/**
 * The path's row holds it for a receipt received at recv: not a null filing, and not a merged row the usable main already
 * has; then an open (or closed) PR's filing at or before recv, and a MERGED row whatever its filing time: a merge not yet
 * on the usable main lands the path anyway, so it holds the path unconditionally until that main has its blob (review
 * P1-7, Neon: such a row filed after the receipt read free, and the receipt could be credited for a path the merge then
 * replaces).
 */
export function ledgerFiling(path: string, recv: string, now: string, mainFrom: string): string {
  return `EXISTS (SELECT 1 FROM pr_ledger_c9_rows l
        WHERE l.path = ${path} AND l.filing_at IS NOT NULL AND (l.merged = 1 OR julianday(l.filing_at) <= julianday(${recv}))
        AND NOT (l.merged = 1 AND ${ledgerMain(now, mainFrom)} AND (SELECT f.blob FROM main_files f WHERE f.path = ${path}
          AND f.load_gen = (SELECT load_gen FROM main_sync WHERE k = 1)) IS l.blob))`;
}

/**
 * Contract 9 section 6 as one read (the accept's own SQL, for tests and tools): null (UNKNOWN for a receipt received at
 * receivedAt) or path -> the filing time that holds it (null: no filing; the accept refuses earlier_pr when it is at or
 * before the receipt's received_at). Read only.
 */
export async function prLedgerRead(db: D1Like, paths: string[], receivedAt: string, now: Date): Promise<Record<string, string | null> | null> {
  await ensurePrLedgerSchema(db);
  const n = now.toISOString(), lag = new Date(now.getTime() - PR_LEDGER_MAX_LAG_MS).toISOString();
  const mf = new Date(now.getTime() - PR_LEDGER_MAIN_USABLE_MS).toISOString();
  const k = await db.prepare(`SELECT ${ledgerKnown("?1", "?2", "?3", "?4")} AS known`).bind(receivedAt, n, lag, mf).first<{ known: number }>();
  if (!k || Number(k.known) !== 1) return null;
  const out: Record<string, string | null> = {};
  for (const p of paths) {
    // (any filing time: ?6 is later than every one)
    const r = await db.prepare(`SELECT CASE WHEN ${ledgerFiling("?5", "?6", "?2", "?4")} THEN (SELECT filing_at FROM pr_ledger_c9_rows WHERE path = ?5) END AS f`)
      .bind(receivedAt, n, lag, mf, p, "9999-12-31T23:59:59.999Z").first<{ f: string | null }>();
    out[p] = r?.f ?? null;
  }
  return out;
}

// (contract 10: ISO 8601 UTC with milliseconds, as toISOString writes it; strict: the parsed time must give back the very
// same string, so a rolled-over date or time, 2026-02-30 or T24:00, that Date.parse moves to another day is refused, as is
// any other spelling; review P2)
const isoOk = (x: unknown): x is string => {
  if (typeof x !== "string" || !/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\.\d{3}Z$/.test(x)) return false;
  const t = Date.parse(x);
  return Number.isFinite(t) && new Date(t).toISOString() === x;
};
const iso = (x: string) => new Date(Date.parse(x)).toISOString();
const intOk = (x: unknown, min: number): x is number => typeof x === "number" && Number.isSafeInteger(x) && x >= min;
export type PrLedgerRow = { path: string; filingAt: string | null; pr: number | null; merged: boolean; blob: string | null };
export type PrLedgerChunk = { gen: number; part: number; parts: number; seed: boolean; final: boolean; base: number; epoch: number };
/** chunk null: a probe (invalidate null) or an invalidate (its reason). fromAt: a seed's final chunk's from_at (contract 11). */
export type PrLedgerPutBody = { throughAt: string | null; fromAt?: string | null; rows: PrLedgerRow[]; chunk: PrLedgerChunk | null; invalidate: string | null };
// the body's fields besides the action and its token (contract 9 section 2: no other field is allowed)
const ENVELOPE = ["action", "oidc"];
const CHUNK_KEYS = ["gen", "part", "parts", "seed", "base_gen", "final", "through_at", "from_at", "rows", "epoch", "contract"];
const ROW_KEYS = ["path", "filing_at", "pr", "merged", "blob"];
const REASON_RE = /^[a-z][a-z0-9-]{0,39}$/;
const sameKeys = (o: Record<string, unknown>, keys: string[], envelope = true) => {
  const k = Object.keys(o).filter((x) => !envelope || !ENVELOPE.includes(x));
  return k.length === keys.length && keys.every((x) => Object.prototype.hasOwnProperty.call(o, x));
};
/**
 * The request's own text, scanned strictly (round 3, r14 item 14 review: JSON.parse keeps the LAST of two equal keys, so
 * {"contract": 11, "contract": 12} or a second gen or reason would pass unseen): the top-level keys, decoded (escapes
 * resolved), each with its value's exact text; null when any object, at any depth, has a key twice, or the text is not
 * one JSON object.
 */
export function jsonTopKeys(raw: string): Map<string, string> | null {
  let i = 0;
  const n = raw.length;
  const ws = () => { while (i < n && (raw[i] === " " || raw[i] === "\t" || raw[i] === "\n" || raw[i] === "\r")) i++; };
  const ESC: Record<string, string> = { '"': '"', "\\": "\\", "/": "/", b: "\b", f: "\f", n: "\n", r: "\r", t: "\t" };
  const str = (): string | null => {
    if (raw[i] !== '"') return null;
    i++;
    let s = "";
    while (i < n) {
      const ch = raw[i++];
      if (ch === '"') return s;
      if (ch === "\\") {
        const e = raw[i++];
        if (e === "u") {
          const h = raw.slice(i, i + 4);
          if (!/^[0-9a-fA-F]{4}$/.test(h)) return null;
          s += String.fromCharCode(parseInt(h, 16)); i += 4;
        } else if (e !== undefined && e in ESC) s += ESC[e];
        else return null;
      } else if (ch < " ") return null;
      else s += ch;
    }
    return null;
  };
  const LIT = /-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?|true|false|null/y;
  const value = (depth: number): boolean => {
    ws();
    if (depth > 64) return false;
    if (raw[i] === "{") return object(depth + 1, null);
    if (raw[i] === "[") {
      i++; ws();
      if (raw[i] === "]") { i++; return true; }
      for (;;) {
        if (!value(depth + 1)) return false;
        ws();
        if (raw[i] === ",") { i++; continue; }
        if (raw[i] === "]") { i++; return true; }
        return false;
      }
    }
    if (raw[i] === '"') return str() !== null;
    LIT.lastIndex = i;
    const m = LIT.exec(raw);
    if (!m) return false;
    i += m[0].length;
    return true;
  };
  const object = (depth: number, top: Map<string, string> | null): boolean => {
    i++; ws();
    const seen = new Set<string>();
    if (raw[i] === "}") { i++; return true; }
    for (;;) {
      ws();
      const k = str();
      if (k === null || seen.has(k)) return false;
      seen.add(k);
      ws();
      if (raw[i] !== ":") return false;
      i++; ws();
      const at = i;
      if (!value(depth)) return false;
      top?.set(k, raw.slice(at, i));
      ws();
      if (raw[i] === ",") { i++; continue; }
      if (raw[i] === "}") { i++; return true; }
      return false;
    }
  };
  const top = new Map<string, string>();
  ws();
  if (raw[i] !== "{" || !object(1, top)) return null;
  ws();
  return i === n ? top : null;
}
/**
 * Contract 12 (r14, section 10 item 14): the request's "contract" is the integer 12: the key required on every chunk
 * and every invalidate (an r12/r13 sender, contract 11, never sends it: 400), and any other value a 400 ("12", 11,
 * true; 12.0 too: the request's own text, when the caller has it, must spell the value exactly 12: jsonTopKeys).
 */
const contractOk = (b: Record<string, unknown>, top: Map<string, string> | null) =>
  b.contract === PR_LEDGER_CONTRACT && (top === null || top.get("contract") === String(PR_LEDGER_CONTRACT));
/** The put's body (contract 9 sections 2 and 3.1; contract 12: its "contract"), checked; null: refused (400). raw: the
 *  request's text (the route's): every key once, in every object (jsonTopKeys), and the exact spelling of "contract". */
export function parsePrLedgerPut(b: Record<string, unknown>, now: Date, raw?: string): PrLedgerPutBody | null {
  const top = raw === undefined ? null : jsonTopKeys(raw);
  if (raw !== undefined && top === null) return null;
  const has = (k: string) => Object.prototype.hasOwnProperty.call(b, k);
  if (has("probe")) {   // the probe: {probe: true} and nothing else (contract 12: no contract either)
    return b.probe === true && sameKeys(b, ["probe"]) ? { throughAt: null, rows: [], chunk: null, invalidate: null } : null;
  }
  if (has("invalidate")) {   // {invalidate: true, reason, contract: 12} and nothing else
    return b.invalidate === true && sameKeys(b, ["invalidate", "reason", "contract"]) && contractOk(b, top) && typeof b.reason === "string"
      && REASON_RE.test(b.reason) ? { throughAt: null, rows: [], chunk: null, invalidate: b.reason } : null;
  }
  if (!sameKeys(b, CHUNK_KEYS) || !contractOk(b, top)) return null;
  if (!intOk(b.gen, 1) || !intOk(b.part, 0) || !intOk(b.parts, 1) || typeof b.seed !== "boolean" || typeof b.final !== "boolean"
    || !intOk(b.epoch, 0)) return null;
  if (b.part >= b.parts || b.final !== (b.part === b.parts - 1)) return null;
  // (contract 11: base_gen an integer >= 0 on every chunk, a seed's too: the doneGen it replaces)
  if (!intOk(b.base_gen, 0)) return null;
  let throughAt: string | null = null, fromAt: string | null = null;
  if (b.final) {
    if (!isoOk(b.through_at) || Date.parse(b.through_at) > now.getTime() + 5 * 60_000) return null;
    throughAt = iso(b.through_at);
  } else if (b.through_at !== null) return null;   // (null on a non-final chunk)
  // (contract 11: from_at on every chunk, the key required (a contract-10 chunk has none: 400); a seed's final chunk:
  // its coverage start, ISO; every other chunk, a delta's final one too: null)
  if (b.seed && b.final) {
    // (fail closed: missing or not strict ISO is a 400; and (Julian, 21 Dec 2026) a coverage start after the seed's own
    // claim is a 400 too: equal is allowed)
    if (!isoOk(b.from_at) || throughAt === null || Date.parse(b.from_at) > Date.parse(throughAt)) return null;
    fromAt = iso(b.from_at);
  } else if (b.from_at !== null) return null;
  if (!Array.isArray(b.rows) || b.rows.length > PR_LEDGER_MAX_ROWS) return null;
  const rows: PrLedgerRow[] = [], seen = new Set<string>();
  for (const x of b.rows as unknown[]) {
    if (!x || typeof x !== "object" || Array.isArray(x)) return null;
    const r = x as Record<string, unknown>;
    if (!sameKeys(r, ROW_KEYS, false)) return null;
    if (typeof r.path !== "string" || !PATH_RE.test(r.path) || seen.has(r.path)) return null;
    seen.add(r.path);
    if (typeof r.merged !== "boolean") return null;
    // blob: only on a merged row (40 lowercase hex, or null: the merge deleted the path)
    if (r.blob !== null && !(r.merged && typeof r.blob === "string" && HEX40.test(r.blob))) return null;
    if (r.filing_at === null) {
      if (r.pr !== null || r.merged) return null;   // (merged needs a filing)
      rows.push({ path: r.path, filingAt: null, pr: null, merged: false, blob: null }); continue;
    }
    if (!isoOk(r.filing_at) || !intOk(r.pr, 1)) return null;
    rows.push({ path: r.path, filingAt: iso(r.filing_at), pr: r.pr, merged: r.merged, blob: r.merged ? (r.blob as string | null) : null });
  }
  return { throughAt, fromAt, rows, invalidate: null,
    chunk: { gen: b.gen, part: b.part, parts: b.parts, seed: b.seed, final: b.final, base: b.base_gen as number, epoch: b.epoch as number } };
}
// (seeded: the head's own (contract 12, r14 item 16 and vectors 54-55: a seeded head whose from_at is NULL answers
// seeded and takes a delta, which never sets from_at; r15 item 19 and vectors 74-75: so does a head whose last
// generation older code completed, c12_gen != done_gen: the delta never moves c12_gen; the reader alone reads them
// UNKNOWN, ledgerKnown, until a contract-12 seed. c11 answered such a head unseeded and refused its deltas)
type LedgerHead = { gen: number; next_part: number | null; gen_parts: number; gen_seed: number; gen_base: number | null; done_gen: number; seeded: number; through_at: string | null; epoch: number };
const HEAD_SQL = `SELECT gen, next_part, gen_parts, gen_seed, gen_base, done_gen, seeded,
  through_at, epoch FROM pr_ledger_c9_head WHERE k = 1`;
// the record of the site's index of main (the queue's main_state), for mainSha
const MAIN_SQL = "SELECT commit_sha, observed_at, pending FROM main_sync WHERE k = 1";
export type PrLedgerAnswer = { contract: number; applied: number; throughAt: string | null; seeded: boolean; gen: number; doneGen: number; mainSha: string | null; epoch: number };
/** Contract 9 section 3.2: the 409 a chunk gets from this head (null: none). */
function ledgerConflict(c: PrLedgerChunk, h: LedgerHead | null): string | null {
  const gen = Number(h?.gen ?? 0), done = Number(h?.done_gen ?? 0), seeded = Number(h?.seeded ?? 0) === 1;
  // (first, any part: a chunk prepared under another invalidation epoch than the site's, above all a seed read before a
  // later invalidate, is never applied: it would make the ledger readable again on what the invalidate voided)
  if (c.epoch !== Number(h?.epoch ?? 0)) return "stale_epoch";
  if (c.part === 0) {
    if (c.gen <= gen) return "stale_gen";
    if (!c.seed && !seeded) return "seed_required";
    if (!c.seed && gen !== done) return "gen_in_flight";
    // (contract 11: a seed too, after stale_epoch and stale_gen: a seed prepared before another generation completed
    // never replaces that generation's rows)
    if (c.base !== done) return "base_gen";
    return null;
  }
  // (the next part; or the final chunk sent again while its generation is publishing, next_part = parts: it resumes)
  const resume = c.final && h?.next_part != null && Number(h.next_part) === Number(h.gen_parts);
  if (!h || h.next_part === null || c.gen !== gen || (c.part !== Number(h.next_part) && !resume) || (c.seed ? 1 : 0) !== Number(h.gen_seed)
    || c.parts !== Number(h.gen_parts) || c.base !== (h.gen_base === null ? null : Number(h.gen_base))) return "out_of_order";
  return null;
}
/**
 * Applies a put in ONE batch (above): the answer, or {error: stale_epoch | stale_gen | seed_required | gen_in_flight |
 * base_gen | out_of_order} (409: nothing written). A probe writes nothing. maxAgeMs: the main's usability window for mainSha
 * (contract 9: 30 min).
 */
export async function prLedgerPut(db: D1Like, put: PrLedgerPutBody, now: Date, maxAgeMs = PR_LEDGER_MAIN_USABLE_MS):
  Promise<PrLedgerAnswer | { error: string }> {
  await ensurePrLedgerSchema(db);
  const answer = async (applied: number): Promise<PrLedgerAnswer> => {
    const h = await db.prepare(HEAD_SQL).first<LedgerHead>();
    let main: string | null = null;
    try {
      const m = await db.prepare(MAIN_SQL).first<{ commit_sha: string; observed_at: string | null; pending: string | null }>();
      // (usable: published, not loading, confirmed within maxAgeMs and not after now: a missing or future observed_at is
      // never usable, r3 review 08:09Z; ledgerMain states the same in SQL)
      const at = m && typeof m.observed_at === "string" ? Date.parse(m.observed_at) : NaN;
      if (m && !m.pending && /^[0-9a-f]{40}$/.test(String(m.commit_sha)) && Number.isFinite(at)
        && now.getTime() - at <= maxAgeMs && at <= now.getTime()) main = m.commit_sha;
    } catch { main = null; }   // (no index table yet)
    return { contract: PR_LEDGER_CONTRACT, applied, throughAt: h?.through_at ?? null, seeded: Number(h?.seeded ?? 0) === 1,
      gen: Number(h?.gen ?? 0), doneGen: Number(h?.done_gen ?? 0), mainSha: main, epoch: Number(h?.epoch ?? 0) };
  };
  const nowIso = now.toISOString(), op = crypto.randomUUID();
  if (put.invalidate !== null) {
    // (one batch: unknown until a later seed completes; the generation in flight, if any, is dead and its staged rows go)
    // (and a new epoch, the head created when there is none: every chunk prepared before it is refused stale_epoch)
    // (contract 12, Neon P2: and from_at NULL: a seed an older Worker completes after it, which leaves from_at as it was,
    // stays unknown and is invalidated by the next first use, prLedgerC11Rollout, instead of inheriting this coverage start)
    await db.batch([
      db.prepare(`INSERT INTO pr_ledger_c9_head (k, gen, next_part, gen_parts, gen_seed, gen_base, done_gen, seeded, through_at, op,
          invalid_reason, invalid_at, updated_at, epoch) VALUES (1, 0, NULL, 0, 0, NULL, 0, 0, NULL, ?1, ?2, ?3, ?3, 1)
        ON CONFLICT (k) DO UPDATE SET seeded = 0, next_part = NULL, from_at = NULL, op = ?1, invalid_reason = ?2, invalid_at = ?3,
          updated_at = ?3, epoch = pr_ledger_c9_head.epoch + 1`)
        .bind(op, put.invalidate, nowIso),
      db.prepare("DELETE FROM pr_ledger_c9_stage"),
    ]);
    return answer(0);
  }
  const c = put.chunk;
  if (!c) return answer(0);
  // (refused before anything is written, from the state now; the batch's own guard holds if it changed meanwhile)
  const pre = ledgerConflict(c, await db.prepare(HEAD_SQL).first<LedgerHead>());
  if (pre) return { error: pre };
  // the head moves first, under the same conditions, inside the write (?1 op ?2 gen ?3 part ?4 parts ?5 seed ?6 final
  // ?7 through_at ?8 now ?9 base_gen ?10 epoch) (contract 11: part 0's done_gen = base_gen for a seed too, so a seed whose
  // part 0 read done_gen X never applies once another final chunk moved it; a delta needs the head seeded, contract 12:
  // whatever its from_at, vector 55, and whoever completed its last generation, vector 75: only the reader binds it)
  const cond = `pr_ledger_c9_head.epoch = ?10 AND ` + (c.part === 0
    ? `pr_ledger_c9_head.gen < ?2 AND pr_ledger_c9_head.done_gen = ?9 AND (?5 = 1 OR (pr_ledger_c9_head.seeded = 1
         AND pr_ledger_c9_head.gen = pr_ledger_c9_head.done_gen))`
    : `pr_ledger_c9_head.next_part IS NOT NULL AND pr_ledger_c9_head.gen = ?2
       AND (pr_ledger_c9_head.next_part = ?3 OR (?6 = 1 AND pr_ledger_c9_head.next_part = ?4))
       AND pr_ledger_c9_head.gen_seed = ?5 AND pr_ledger_c9_head.gen_parts = ?4 AND pr_ledger_c9_head.gen_base IS ?9`);
  const mine = "EXISTS (SELECT 1 FROM pr_ledger_c9_head WHERE k = 1 AND op = ?1)";
  // (a ledger row of another generation than ?2, the seed's: two ranges of pr_ledger_c9_rows_gen, never a scan)
  const OLD_GEN = "(gen < ?2 OR gen > ?2)";
  // the head moves; a final chunk only marks its generation publishing (next_part = parts): done_gen, seeded and
  // through_at move with the last copy below (a single-part seed's part 0 is its final chunk too)
  const stmts: D1Stmt[] = [db.prepare(
    `INSERT INTO pr_ledger_c9_head (k, gen, next_part, gen_parts, gen_seed, gen_base, done_gen, seeded, through_at, op, updated_at)
       SELECT 1, ?2, CASE WHEN ?6 = 1 THEN ?4 ELSE ?3 + 1 END, ?4, ?5, ?9, 0, 0, NULL, ?1, ?8
       WHERE (?3 = 0 AND ?5 = 1 AND ?10 = 0 AND ?9 = 0) OR EXISTS (SELECT 1 FROM pr_ledger_c9_head WHERE k = 1)   -- (the first row ever: a seed's part 0, epoch 0, base_gen 0: the empty head's done_gen)
     ON CONFLICT (k) DO UPDATE SET gen = ?2, next_part = CASE WHEN ?6 = 1 THEN ?4 ELSE ?3 + 1 END, gen_parts = ?4, gen_seed = ?5,
       gen_base = ?9, op = ?1, updated_at = ?8
     WHERE ${cond}`,
  ).bind(op, c.gen, c.part, c.parts, c.seed ? 1 : 0, c.final ? 1 : 0, put.throughAt, nowIso, c.base, c.epoch)];
  // a new generation: what an older one left staged (cut short) is dropped
  if (c.part === 0) stmts.push(db.prepare(`DELETE FROM pr_ledger_c9_stage WHERE gen != ?2 AND ${mine}`).bind(op, c.gen));
  // the rows, staged in ONE statement, only when this batch moved the head (op: a replay or a race stages nothing)
  const stageAt = stmts.length;
  stmts.push(db.prepare(`INSERT INTO pr_ledger_c9_stage (gen, path, filing_at, pr, merged, blob)
      SELECT ?2, json_extract(j.value, '$[0]'), json_extract(j.value, '$[1]'), json_extract(j.value, '$[2]'), json_extract(j.value, '$[3]'),
        json_extract(j.value, '$[4]') FROM json_each(?3) j WHERE ${mine}
    ON CONFLICT (gen, path) DO UPDATE SET filing_at = excluded.filing_at, pr = excluded.pr, merged = excluded.merged, blob = excluded.blob`,
  ).bind(op, c.gen, JSON.stringify(put.rows.map((r) => [r.path, r.filingAt, r.pr, r.merged ? 1 : 0, r.blob]))));
  // the final chunk: the generation's rows reach the ledger PR_LEDGER_MAX_ROWS at a time, the first piece in this batch,
  // and the batch that copies the last of them completes the generation (?4 parts ?5 seed ?7 through_at)
  const publish = (): D1Stmt[] => {
    const piece = `path IN (SELECT path FROM pr_ledger_c9_stage WHERE gen = ?2 ORDER BY path LIMIT ${PR_LEDGER_MAX_ROWS})`;
    return [
      db.prepare(`INSERT INTO pr_ledger_c9_rows (path, filing_at, pr, merged, blob, gen, updated_at)
          SELECT path, filing_at, pr, merged, blob, gen, ?3 FROM pr_ledger_c9_stage WHERE gen = ?2 AND ${piece} AND ${mine}
        ON CONFLICT (path) DO UPDATE SET filing_at = excluded.filing_at, pr = excluded.pr, merged = excluded.merged, blob = excluded.blob,
          gen = excluded.gen, updated_at = excluded.updated_at`,
      ).bind(op, c.gen, nowIso),
      db.prepare(`DELETE FROM pr_ledger_c9_stage WHERE gen = ?2 AND ${piece} AND ${mine}`).bind(op, c.gen),
      // (contract 10: a seed replaces the ledger. Once every staged row is copied, before seeded is set and under the
      // head's completion guard: every row this seed's generation did not copy (another gen) goes, PR_LEDGER_MAX_ROWS a
      // batch, found by pr_ledger_c9_rows_gen (review P2: one unbounded DELETE, a scan of the whole ledger), and the
      // completion below waits until none is left; a delta deletes nothing)
      db.prepare(`DELETE FROM pr_ledger_c9_rows WHERE ?5 = 1
          AND path IN (SELECT path FROM pr_ledger_c9_rows WHERE ?5 = 1 AND ${OLD_GEN} LIMIT ${PR_LEDGER_MAX_ROWS})
          AND EXISTS (SELECT 1 FROM pr_ledger_c9_head
          WHERE k = 1 AND op = ?1 AND gen = ?2 AND next_part = ?4 AND gen_seed = 1 AND epoch = ?6)
          AND NOT EXISTS (SELECT 1 FROM pr_ledger_c9_stage WHERE gen = ?2)`,
      ).bind(op, c.gen, null, c.parts, c.seed ? 1 : 0, c.epoch),
      db.prepare(`UPDATE pr_ledger_c9_head SET done_gen = ?2, next_part = NULL,
          seeded = CASE WHEN ?5 = 1 THEN 1 ELSE seeded END,
          -- (contract 11: a seed's final sets the coverage start, ITS from_at; a delta never changes it)
          from_at = CASE WHEN ?5 = 1 THEN ?3 ELSE from_at END,
          -- (contract 12, round 3: the generation is bound to its writer: a seed's final sets c12_gen; a delta's moves it on
          -- only from a generation contract-12 code completed (c12_gen = the old done_gen), so a delta never adopts older
          -- coverage; older code never sets it)
          c12_gen = CASE WHEN ?5 = 1 OR c12_gen = done_gen THEN ?2 ELSE c12_gen END,
          -- (a seed's final: its own claim, even when older; a delta's final: the later of the two)
          through_at = CASE WHEN ?5 = 1 THEN ?7 WHEN through_at IS NULL OR julianday(?7) > julianday(through_at) THEN ?7 ELSE through_at END,
          updated_at = ?8
        WHERE k = 1 AND op = ?1 AND gen = ?2 AND next_part = ?4 AND NOT EXISTS (SELECT 1 FROM pr_ledger_c9_stage WHERE gen = ?2)
          AND (?5 = 0 OR NOT EXISTS (SELECT 1 FROM pr_ledger_c9_rows WHERE ${OLD_GEN}))`,
      ).bind(op, c.gen, put.fromAt ?? null, c.parts, c.seed ? 1 : 0, null, put.throughAt, nowIso),
    ];
  };
  if (c.final) stmts.push(...publish());
  const res = (await db.batch(stmts)) as { meta?: { changes?: number }; changes?: number | bigint }[];
  const changed = (o: { meta?: { changes?: number }; changes?: number | bigint } | undefined) => Number(o?.meta?.changes ?? o?.changes ?? 0);
  // (the state moved between the read and the batch: nothing was written; answered from the state it lost to)
  if (changed(res[0]) === 0) return { error: ledgerConflict(c, await db.prepare(HEAD_SQL).first<LedgerHead>()) ?? "out_of_order" };
  if (c.final) {
    // (the rest of the copy, then of a seed's replace, one batch a piece, while this request still owns the head and a
    // piece moved or deleted rows) (publish(): [copy, unstage, the seed's replace, complete])
    let last = res.slice(-4);
    while (changed(last[3]) === 0 && (changed(last[1]) > 0 || changed(last[2]) > 0)) last = (await db.batch(publish())) as typeof res;
  }
  return answer(changed(res[stageAt]));
}
