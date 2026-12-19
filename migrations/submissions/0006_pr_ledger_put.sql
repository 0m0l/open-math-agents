-- The submissions database (production: oma-submissions, binding SUBMISSIONS): the PR ledger of "credit at hz1
-- acceptance", as Julian's PR ingester r7 puts it (the queue's pr_ledger_put; lib/acceptshadow.ts PR_LEDGER_SCHEMA states
-- the same, tests/acceptshadow.test.mjs checks that the two agree). pr_ledger_paths: per path the earliest OPEN pull
-- request (filing_at, pr; NULL: none open), the generation that wrote it. pr_ledger_state (one row): the last generation
-- (gen, next_part, parts, seed), whether the ledger is seeded, and through_at, moved only by a generation's final chunk.
-- Replaces pr_ledger (0003), which is no longer read (left in place: no DROP).
-- Numbered 0006: 0004 (0004_sub_lane_rate), 0007 and 0008 (0007_sub_lane_skip, 0008_sub_lane_skip2) are the accept
-- lane's, 0005 is 0005_sub_accept_fill.sql. Julian's 039/040 are writer Postgres migrations (supabase/pending-review/): no overlap.
-- The action also creates them on first use (only while OMA_ACCEPT_SHADOW or OMA_ACCEPT_CREDIT is "1"), so applying this
-- is optional. Idempotent and additive only (IF NOT EXISTS; no DROP, no ALTER, no data). Apply (owner, once):
--   npx wrangler d1 execute oma-submissions --remote --file migrations/submissions/0006_pr_ledger_put.sql
-- It belongs to the submissions database only: never run it against oma-catalog or lts-bio-desk.
CREATE TABLE IF NOT EXISTS pr_ledger_paths (path TEXT PRIMARY KEY, filing_at TEXT, pr INTEGER, gen INTEGER NOT NULL,
     updated_at TEXT NOT NULL) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS pr_ledger_state (k INTEGER PRIMARY KEY CHECK (k = 1), gen INTEGER NOT NULL, next_part INTEGER NOT NULL,
     parts INTEGER NOT NULL, seed INTEGER NOT NULL, seeded INTEGER NOT NULL, through_at TEXT, op TEXT, updated_at TEXT NOT NULL);
