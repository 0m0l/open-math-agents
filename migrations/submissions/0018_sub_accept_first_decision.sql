-- The submissions database (production: oma-submissions, binding SUBMISSIONS): each sub_accept row's FIRST decision, and
-- the scorecard's view on it (the live-prep review of a4ebb677, P1 5: would_credit is the newest evaluation's, so a row
-- eligible at first (credited at once, live) and refused later read as agreement once rejected). lib/acceptshadow.ts
-- ACCEPT_FIRST_ALTERS, ACCEPT_VIEW_FIRST and ACCEPT_DOUBLE_INDEXES state the same (tests/acceptshadow.test.mjs checks
-- that they agree):
--   first_would_credit, first_would_credit_sans_ledger, first_decided_at   the FIRST POSITIVE decision (the live-reserve
--     review P1 4: live credits at the first evaluation that would credit, not at the first evaluation): 1 and its time
--     once an evaluation would credit, never changed after; 0 and NULL while none has (ACCEPT_UPSERT);
--     NULL on rows from before this: their stored decision is taken as known on their next evaluation, and the view
--     falls back to would_credit meanwhile;
--   sub_accept_vs_outcome   would_credit and agree on the first decision; last_would_credit the newest;
--   sub_accept_double_at    the would-have-double-credited cases by the time they were recorded.
-- Numbered 0018: 0017 is sub_accept_credited_path. Needs 0002 and 0011 applied first.
-- The accept action also adds the columns, the view and the index on first use (each only when missing), so applying this
-- is optional; run it ONCE (ALTERs: a second run fails with "duplicate column name", harmlessly, changing nothing).
-- Additive only (no data dropped; the view is replaced). Apply (owner, once):
--   npx wrangler d1 execute oma-submissions --remote --file migrations/submissions/0018_sub_accept_first_decision.sql
-- It belongs to the submissions database only: never run it against oma-catalog or lts-bio-desk.
ALTER TABLE sub_accept ADD COLUMN first_would_credit INTEGER;
ALTER TABLE sub_accept ADD COLUMN first_would_credit_sans_ledger INTEGER;
ALTER TABLE sub_accept ADD COLUMN first_decided_at TEXT;
DROP VIEW IF EXISTS sub_accept_vs_outcome;
CREATE VIEW sub_accept_vs_outcome AS
     SELECT a.seq, a.path, COALESCE(a.first_would_credit, a.would_credit) AS would_credit,
       COALESCE(a.first_would_credit_sans_ledger, a.would_credit_sans_ledger) AS would_credit_sans_ledger, a.refuse_reason, a.accepted_at,
       COALESCE(a.outcome, CASE WHEN q.state IN ('landed', 'rejected') THEN q.state END) AS outcome,
       COALESCE(a.outcome_sha, CASE WHEN q.state = 'landed' THEN q.landed_sha END) AS outcome_sha,
       CASE COALESCE(a.outcome, CASE WHEN q.state IN ('landed', 'rejected') THEN q.state END)
         WHEN 'landed' THEN COALESCE(a.first_would_credit, a.would_credit) = 1 WHEN 'rejected' THEN COALESCE(a.first_would_credit, a.would_credit) = 0 END AS agree,
       CASE COALESCE(a.outcome, CASE WHEN q.state IN ('landed', 'rejected') THEN q.state END)
         WHEN 'landed' THEN COALESCE(a.first_would_credit_sans_ledger, a.would_credit_sans_ledger) = 1
         WHEN 'rejected' THEN COALESCE(a.first_would_credit_sans_ledger, a.would_credit_sans_ledger) = 0 END AS agree_sans_ledger,
       a.would_credit AS last_would_credit, COALESCE(a.first_decided_at, a.accepted_at) AS first_decided_at
     FROM sub_accept a LEFT JOIN sub_queue q ON q.seq = a.seq;
CREATE INDEX IF NOT EXISTS sub_accept_double_at ON sub_accept_double (double_at) WHERE double_at IS NOT NULL;
