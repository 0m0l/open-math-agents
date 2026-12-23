-- The submissions database (production: oma-submissions, binding SUBMISSIONS): the PR ledger of "credit at hz1
-- acceptance" on Julian's CONTRACT 9 (pr-ingest r9, 76441df, docs/pr-ledger-put.md), and the shadow's
-- would-have-double-credited cases (lib/acceptshadow.ts PR_LEDGER_SCHEMA and ACCEPT_SCHEMA state the same,
-- tests/acceptshadow.test.mjs checks that they agree):
--   pr_ledger_c9_head   (one row) gen (the last part 0 applied), next_part (NULL: no generation open: after a final
--                       chunk or an invalidate), gen_parts, gen_seed, gen_base (fixed by part 0), done_gen (the last final
--                       chunk applied), seeded (cleared by an invalidate), through_at (moved only by a final chunk: a
--                       seed's own claim, a delta's max), the last invalidate's reason and time.
--   pr_ledger_c9_rows   per path: filing_at, pr (NULL: no filing), merged and blob (a merged row's final blob at the merge
--                       commit, NULL: deleted; it reads free only on the site's usable main holding exactly that blob).
--   pr_ledger_c9_stage  a generation's rows until its final chunk (r2 review P1-c; Julian: compatible with contract 9).
--   sub_accept_double   per receipt that would have been credited at acceptance (credit_at, its first such evaluation)
--                       and then hit path_on_main (double_at, double_why): accept_summary's wouldDoubleCredit.
-- They REPLACE 0009's pr_ledger_head and pr_ledger_stage and 0006's pr_ledger_paths, which contract 9 makes wrong (rows
-- without merged and blob; a head that cannot say "no generation open"; a head seeded under r8 must never vouch for rows
-- that do not carry contract 9's holds). Those are no longer read or written and are left in place (no DROP). New tables
-- rather than ALTERs: re-runnable, and the new head starts unseeded, so the ledger reads unknown until the sender's first
-- contract 9 seed completes.
-- Numbered 0011: 0009 is shadow-accept r3's (0009_pr_ledger_r8.sql), 0010 is claude/hz-accept-lane-r7's main_sync_hist.
-- Needs nothing else applied first (sub_accept_double is read with sub_accept, 0002).
-- The action also creates them on first use (only while OMA_ACCEPT_SHADOW or OMA_ACCEPT_CREDIT is "1"), so applying this
-- is optional. Idempotent and additive only (IF NOT EXISTS; no DROP, no ALTER, no data). Apply (owner, once), before the
-- PR ingester's first contract 9 put:
--   npx wrangler d1 execute oma-submissions --remote --file migrations/submissions/0011_pr_ledger_c9.sql
-- It belongs to the submissions database only: never run it against oma-catalog or lts-bio-desk.
CREATE TABLE IF NOT EXISTS pr_ledger_c9_head (k INTEGER PRIMARY KEY CHECK (k = 1), gen INTEGER NOT NULL, next_part INTEGER,
     gen_parts INTEGER NOT NULL, gen_seed INTEGER NOT NULL, gen_base INTEGER, done_gen INTEGER NOT NULL, seeded INTEGER NOT NULL,
     through_at TEXT, op TEXT, invalid_reason TEXT, invalid_at TEXT, updated_at TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS pr_ledger_c9_rows (path TEXT PRIMARY KEY, filing_at TEXT, pr INTEGER, merged INTEGER NOT NULL,
     blob TEXT, gen INTEGER NOT NULL, updated_at TEXT NOT NULL) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS pr_ledger_c9_stage (gen INTEGER NOT NULL, path TEXT NOT NULL, filing_at TEXT, pr INTEGER,
     merged INTEGER NOT NULL, blob TEXT, PRIMARY KEY (gen, path)) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS sub_accept_double (seq INTEGER PRIMARY KEY, credit_at TEXT NOT NULL, double_at TEXT, double_why TEXT);
