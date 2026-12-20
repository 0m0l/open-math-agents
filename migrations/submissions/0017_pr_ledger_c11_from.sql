-- The submissions database (production: oma-submissions, binding SUBMISSIONS): the PR ledger head's coverage start,
-- contract 11 (pr-ingest r12, docs/pr-ledger-put.md section 10): from_at, the last complete seed's from_at; the accept
-- reads pr_ledger_unknown while it is NULL or the receipt was received before it (lib/acceptshadow.ts ledgerKnown).
-- lib/acceptshadow.ts PR_LEDGER_SCHEMA, PR_LEDGER_FROM_ALTER and prLedgerC11Rollout state the same;
-- tests/acceptledger11.test.mjs checks that 0011 + 0012 + 0016 + 0017 and the code agree.
-- The rollout (section 10.5): no contract-10 seed stays readable. With the column, in the same file: what an invalidate
-- does (epoch + 1, seeded = 0, no generation open; gen, done_gen, through_at and the rows kept), reason 'contract-11',
-- and the staged rows of any generation in flight dropped. The next probe acknowledges it (seeded false, a new epoch);
-- the first contract-11 seed (sender r12+) sets from_at and makes the ledger readable again.
-- Needs 0011 and 0012 applied first (pr_ledger_c9_head with epoch). The Worker does the same on first use when the
-- column is missing (ADD COLUMN and the invalidation in one batch), so applying this is optional. Run it at most ONCE:
-- if the Worker already added the column it fails with "duplicate column name: from_at" (nothing to do then).
-- Apply (owner), after the contract-11 Worker is deployed and before the r12 sender is switched on:
--   npx wrangler d1 execute oma-submissions --remote --file migrations/submissions/0017_pr_ledger_c11_from.sql
-- It belongs to the submissions database only: never run it against oma-catalog or lts-bio-desk.
ALTER TABLE pr_ledger_c9_head ADD COLUMN from_at TEXT;
UPDATE pr_ledger_c9_head SET seeded = 0, next_part = NULL, op = 'migration-0017', invalid_reason = 'contract-11',
  invalid_at = strftime('%Y-%m-%dT%H:%M:%fZ', 'now'), updated_at = strftime('%Y-%m-%dT%H:%M:%fZ', 'now'), epoch = epoch + 1
  WHERE k = 1 AND from_at IS NULL;
DELETE FROM pr_ledger_c9_stage WHERE EXISTS (SELECT 1 FROM pr_ledger_c9_head WHERE k = 1 AND op = 'migration-0017');
