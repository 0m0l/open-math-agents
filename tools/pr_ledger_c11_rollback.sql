-- Rollback of the PR ledger receiver from contract 11 or 12 (from_at) to contract 10 (docs/pr-ledger-put.md section 10,
-- item 12, r13):
-- the submissions database (production: oma-submissions, binding SUBMISSIONS). NOT a migration (kept out of
-- migrations/ so that no migration run applies it): run it by hand, once, only when rolling the Worker back.
-- Order (owner): (1) switch .github/pr-ingest to `off` and wait for a green pr-ingest run in that mode (the site
-- acknowledged its shutdown invalidate); (2) run this file; (3) deploy the contract-10 Worker. A contract-10 reader
-- ignores from_at, so it would read a contract-11 seed for receipts before that seed's coverage start: this invalidates
-- (epoch + 1, seeded = 0, no generation open, staged rows deleted) and clears from_at, so a seed a contract-10 sender
-- completes later (from_at NULL) is invalidated again by the contract-12 Worker's first use if it is rolled forward
-- (lib/acceptshadow.ts prLedgerC11Rollout; contract 12 also clears from_at on every invalidate and main reset, so a
-- contract-10 seed completed after one of those is invalidated on roll-forward too). The column stays (the contract-10
-- Worker names its columns; no DROP).
--   npx wrangler d1 execute oma-submissions --remote --file tools/pr_ledger_c11_rollback.sql
-- tests/acceptledger12.test.mjs runs it.
UPDATE pr_ledger_c9_head SET seeded = 0, next_part = NULL, from_at = NULL, op = 'rollback-c11', invalid_reason = 'contract-11-rollback',
  invalid_at = strftime('%Y-%m-%dT%H:%M:%fZ', 'now'), updated_at = strftime('%Y-%m-%dT%H:%M:%fZ', 'now'), epoch = epoch + 1
  WHERE k = 1;
DELETE FROM pr_ledger_c9_stage;
