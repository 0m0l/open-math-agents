-- The submissions database (production: oma-submissions, binding SUBMISSIONS): "credit at hz1 acceptance" shadow fixes
-- (Julian's review of 08045ec, S1 and P1-8; lib/acceptshadow.ts ACCEPT_SCHEMA states the same):
--   sub_accept_fill            the cursor of ACCEPT_OUTCOME_FILL (one row: the last seq of the previous window; 0 starts
--                              a pass), so each accept call fills the real outcome of at most 200 open rows, never all
--   sub_accept_mirror_pending  the rows credited at acceptance whose mirror to main is not done (the mirror's work list,
--                              mirror_pending; accept_summary's pending count and oldest; the holds): read without a scan
-- Numbered 0005: 0004 is taken by claude/hz-accept-lane-r1 (0004_sub_lane_rate). Needs 0002 (sub_accept) applied first.
-- The action also creates both on first use (only while OMA_ACCEPT_SHADOW or OMA_ACCEPT_CREDIT is "1"), so applying this
-- is optional. Idempotent and additive only (IF NOT EXISTS; no DROP, no ALTER, no data). Apply (owner, once):
--   npx wrangler d1 execute oma-submissions --remote --file migrations/submissions/0005_sub_accept_fill.sql
-- It belongs to the submissions database only: never run it against oma-catalog or lts-bio-desk.
CREATE INDEX IF NOT EXISTS sub_accept_mirror_pending ON sub_accept (seq) WHERE mirror_state = 'pending';
CREATE TABLE IF NOT EXISTS sub_accept_fill (k INTEGER PRIMARY KEY CHECK (k = 1), after INTEGER NOT NULL);
