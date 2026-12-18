-- The submissions database (production: oma-submissions, binding SUBMISSIONS): "credit at hz1 acceptance"
-- (lib/acceptshadow.ts, the queue's 'accept' action while OMA_ACCEPT_SHADOW or OMA_ACCEPT_CREDIT is "1"). Per receipt
-- (seq), what the site decides for a file the checking server accepted: would_credit (1/0), refuse_reason (ALL the
-- reasons, comma-joined; NULL when none) and would_credit_sans_ledger (1/0: the same with the PR ledger's reasons,
-- earlier_pr and pr_ledger_unknown, left out), with the receipt's fields (path, sha256, git_blob, env_commit, snapshot_commit,
-- lts_check_commit, checker_sha256, toolchain, prereqs as [{path, blob}] JSON or null when unknown, bytes, job_id,
-- attempt, failed_check), the signed record's exact bytes (record), its signature (verdict_sig), key_id and whether it
-- verified (sig_ok); the real outcome for the shadow comparison (outcome landed|rejected, outcome_sha, outcome_reason,
-- outcome_at; the view sub_accept_vs_outcome); a runner re-check (recheck ok|mismatch, recheck_at); the mirror's state
-- once credited at acceptance (OMA_ACCEPT_CREDIT only: mirror_state pending|done, mirror_sha, mirror_at).
-- In shadow nothing in the live path reads it: no sub_queue state, credit, receipt, claim order or points depend on it.
-- The action also creates it on first use (only while a flag is on), so applying this is optional.
-- Idempotent and additive only (IF NOT EXISTS; no DROP, no ALTER, no data). Apply (owner, once):
--   npx wrangler d1 execute oma-submissions --remote --file migrations/submissions/0002_sub_accept.sql
-- It belongs to the submissions database only: never run it against oma-catalog or lts-bio-desk.
-- (lib/acceptshadow.ts ACCEPT_SCHEMA states the same; tests/acceptshadow.test.mjs checks that the two agree.)
CREATE TABLE IF NOT EXISTS sub_accept (seq INTEGER PRIMARY KEY, claim TEXT, path TEXT NOT NULL, sha256 TEXT NOT NULL,
     git_blob TEXT, env_commit TEXT, lts_check_commit TEXT, toolchain TEXT, prereqs TEXT NOT NULL DEFAULT '[]',
     bytes INTEGER, job_id TEXT, attempt INTEGER, failed_check TEXT,
     record TEXT, verdict_sig TEXT, key_id TEXT, sig_ok INTEGER NOT NULL DEFAULT 0, accepted_at TEXT NOT NULL,
     updated_at TEXT NOT NULL, seen INTEGER NOT NULL DEFAULT 1, would_credit INTEGER NOT NULL, would_credit_sans_ledger INTEGER NOT NULL, refuse_reason TEXT,
     mirror_sha TEXT, mirror_state TEXT, mirror_at TEXT, checker_sha256 TEXT, snapshot_commit TEXT,
     outcome TEXT, outcome_sha TEXT, outcome_reason TEXT, outcome_at TEXT, recheck TEXT, recheck_at TEXT);
CREATE INDEX IF NOT EXISTS sub_accept_at ON sub_accept (accepted_at);
CREATE INDEX IF NOT EXISTS sub_accept_open ON sub_accept (seq) WHERE outcome IS NULL;
CREATE VIEW IF NOT EXISTS sub_accept_vs_outcome AS
     SELECT a.seq, a.path, a.would_credit, a.would_credit_sans_ledger, a.refuse_reason, a.accepted_at,
       COALESCE(a.outcome, CASE WHEN q.state IN ('landed', 'rejected') THEN q.state END) AS outcome,
       COALESCE(a.outcome_sha, CASE WHEN q.state = 'landed' THEN q.landed_sha END) AS outcome_sha,
       CASE COALESCE(a.outcome, CASE WHEN q.state IN ('landed', 'rejected') THEN q.state END)
         WHEN 'landed' THEN a.would_credit = 1 WHEN 'rejected' THEN a.would_credit = 0 END AS agree,
       CASE COALESCE(a.outcome, CASE WHEN q.state IN ('landed', 'rejected') THEN q.state END)
         WHEN 'landed' THEN a.would_credit_sans_ledger = 1 WHEN 'rejected' THEN a.would_credit_sans_ledger = 0 END AS agree_sans_ledger
     FROM sub_accept a LEFT JOIN sub_queue q ON q.seq = a.seq;
