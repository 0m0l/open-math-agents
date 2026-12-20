-- The submissions database (production: oma-submissions, binding SUBMISSIONS): the PR ledger of "credit at hz1
-- acceptance" on Julian's pr-ingest r8 contract (docs/pr-ledger-put.md of pr-ingest-r8, fef77c27; lib/acceptshadow.ts
-- PR_LEDGER_SCHEMA states the same, tests/acceptshadow.test.mjs checks that the two agree):
--   pr_ledger_head   (one row) the generation in flight or last applied: gen (the last part 0 applied), next_part,
--                    gen_parts, gen_seed and gen_base (fixed by part 0), done_gen (the last final chunk applied), seeded,
--                    through_at (moved only by a final chunk). Replaces pr_ledger_state (0006): r8 adds done_gen and
--                    base_gen, which an ALTER would add only once (not re-runnable); pr_ledger_state is no longer read or
--                    written and is left in place (no DROP).
--   pr_ledger_stage  a generation's rows until its final chunk (r2 review P1-c): they reach pr_ledger_paths only in the
--                    transaction that completes the generation.
-- Numbered 0009: claude/hz-accept-lane-r6 (e9c582d, built on this branch's a29ee11) holds 0002-0008 in one sequence
-- (0005 and 0006 this branch's, 0007 sub_lane_skip, 0008 sub_lane_skip2); 0009 is the next free number. Needs nothing
-- else applied first (pr_ledger_paths is 0006's).
-- The action also creates both on first use (only while OMA_ACCEPT_SHADOW or OMA_ACCEPT_CREDIT is "1"), so applying this
-- is optional. Idempotent and additive only (IF NOT EXISTS; no DROP, no ALTER, no data). Apply (owner, once), before the
-- PR ingester's first put:
--   npx wrangler d1 execute oma-submissions --remote --file migrations/submissions/0009_pr_ledger_r8.sql
-- It belongs to the submissions database only: never run it against oma-catalog or lts-bio-desk.
CREATE TABLE IF NOT EXISTS pr_ledger_head (k INTEGER PRIMARY KEY CHECK (k = 1), gen INTEGER NOT NULL, next_part INTEGER NOT NULL,
     gen_parts INTEGER NOT NULL, gen_seed INTEGER NOT NULL, gen_base INTEGER, done_gen INTEGER NOT NULL, seeded INTEGER NOT NULL,
     through_at TEXT, op TEXT, updated_at TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS pr_ledger_stage (gen INTEGER NOT NULL, path TEXT NOT NULL, filing_at TEXT, pr INTEGER,
     PRIMARY KEY (gen, path)) WITHOUT ROWID;
