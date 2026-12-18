-- The submissions database (production: oma-submissions, binding SUBMISSIONS): the PR ledger of "credit at hz1
-- acceptance" in GENERATIONS (Julian's review of 08045ec, P1-1 and P1-2; lib/acceptshadow.ts PR_LEDGER_SCHEMA states the
-- same, tests/acceptshadow.test.mjs checks that the two agree). Per (gen, path): the earliest OPEN pull request
-- (filing_at, pr; NULL: none open) and the latest MERGE of one (merged_at, kept until the site's index of main passes
-- it), through_at the put's time. A seed (the queue's pr_ledger_put with seed {gen, final}) becomes the complete
-- generation (sub_meta 'pr_ledger_gen', 'pr_ledger_through') only with its last chunk; deltas are refused before that.
-- Replaces pr_ledger (0003), which is no longer read (left in place: no DROP).
-- Numbered 0006: 0004 is taken by claude/hz-accept-lane-r1 (0004_sub_lane_rate), 0005 by 0005_sub_accept_fill.sql.
-- The action also creates it on first use (only while OMA_ACCEPT_SHADOW or OMA_ACCEPT_CREDIT is "1"), so applying this is
-- optional. Idempotent and additive only (IF NOT EXISTS; no DROP, no ALTER, no data). Apply (owner, once):
--   npx wrangler d1 execute oma-submissions --remote --file migrations/submissions/0006_pr_ledger_gen.sql
-- It belongs to the submissions database only: never run it against oma-catalog or lts-bio-desk.
CREATE TABLE IF NOT EXISTS pr_ledger_g (gen TEXT NOT NULL, path TEXT NOT NULL, filing_at TEXT, pr INTEGER, merged_at TEXT,
     through_at TEXT NOT NULL, updated_at TEXT NOT NULL, PRIMARY KEY (gen, path)) WITHOUT ROWID;
