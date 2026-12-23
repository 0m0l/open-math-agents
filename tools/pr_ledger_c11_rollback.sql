-- Rollback of the PR ledger receiver from contract 11 or 12 (from_at) to an older Worker (contract 10, or contract 11 from
-- 12) (docs/pr-ledger-put.md section 10, item 12, r13):
-- the submissions database (production: oma-submissions, binding SUBMISSIONS). NOT a migration (kept out of
-- migrations/ so that no migration run applies it): run it by hand only when rolling the Worker back.
-- Order (owner): (1) switch .github/pr-ingest to `off` and wait for a green pr-ingest run in that mode (the site
-- acknowledged its shutdown invalidate); (2) run this file; (3) deploy the older Worker. A contract-10 reader ignores
-- from_at, so it would read a contract-11 seed for receipts before that seed's coverage start: this invalidates
-- (a new epoch, seeded = 0, no generation open, staged rows deleted) and clears from_at. The new epoch is max(epoch + 1,
-- now in ms) (r16 item 25: lib/acceptshadow.ts ledgerEpochNext), never one issued before, even after a backup restore.
-- Rolled forward again, the contract-12 Worker never reads a generation the older Worker completed: it reads only
-- coverage whose last generation contract-12 code completed (the head's c12_gen = done_gen, lib/acceptshadow.ts
-- ledgerSeededC12; review round 3, r15 item 19), so the older seeds read UNKNOWN until a contract-12 seed.
-- Safe to run twice (the second run changes nothing while the head is still as the first left it: epoch kept), on a
-- site with no head row (the invalid head is created, epoch 1), with no ledger tables at all (created, contract 11's
-- shape), and on a database that never had contract 12 (no c12_gen named here). It needs no c12_gen; the column, if
-- there, stays (no DROP: the older Worker names its columns).
--   npx wrangler d1 execute oma-submissions --remote --file tools/pr_ledger_c11_rollback.sql
-- After a backup restore (D1 time travel), whatever the Worker: stop the publishers (.github/pr-ingest `off`) and
-- invalidate with an invalidate put (it always moves the epoch; this file skips a head already as it leaves it), then let
-- the sender seed again. Before any read, check that invalidate's epoch is above every `site epoch` line in the
-- pr-ingest.yml run logs since the backup (docs/pr-ledger-put.md section 8, "Incident: a D1 restore"); if it is not,
-- wait until the Worker clock passes it and invalidate again. Credit stays off until then.
-- tests/acceptledger12.test.mjs runs it.
CREATE TABLE IF NOT EXISTS pr_ledger_c9_head (k INTEGER PRIMARY KEY CHECK (k = 1), gen INTEGER NOT NULL, next_part INTEGER,
     gen_parts INTEGER NOT NULL, gen_seed INTEGER NOT NULL, gen_base INTEGER, done_gen INTEGER NOT NULL, seeded INTEGER NOT NULL,
     through_at TEXT, op TEXT, invalid_reason TEXT, invalid_at TEXT, updated_at TEXT NOT NULL, epoch INTEGER NOT NULL DEFAULT 0,
     from_at TEXT);
CREATE TABLE IF NOT EXISTS pr_ledger_c9_stage (gen INTEGER NOT NULL, path TEXT NOT NULL, filing_at TEXT, pr INTEGER,
     merged INTEGER NOT NULL, blob TEXT, PRIMARY KEY (gen, path)) WITHOUT ROWID;
-- the head: created invalid when there is none; else invalidated unless it is exactly as this file leaves it (its op,
-- unseeded, no generation open, no coverage start): a second run changes nothing
INSERT INTO pr_ledger_c9_head (k, gen, next_part, gen_parts, gen_seed, gen_base, done_gen, seeded, through_at, op, invalid_reason,
    invalid_at, updated_at, epoch, from_at)
  VALUES (1, 0, NULL, 0, 0, NULL, 0, 0, NULL, 'rollback-c11', 'contract-11-rollback', strftime('%Y-%m-%dT%H:%M:%fZ', 'now'),
    strftime('%Y-%m-%dT%H:%M:%fZ', 'now'), MAX(1, CAST(ROUND((julianday('now') - 2440587.5) * 86400000) AS INTEGER)), NULL)
  ON CONFLICT (k) DO UPDATE SET seeded = 0, next_part = NULL, from_at = NULL, op = 'rollback-c11', invalid_reason = 'contract-11-rollback',
    invalid_at = excluded.invalid_at, updated_at = excluded.updated_at,
    epoch = MAX(pr_ledger_c9_head.epoch + 1, CAST(ROUND((julianday('now') - 2440587.5) * 86400000) AS INTEGER))
  WHERE NOT (pr_ledger_c9_head.op IS 'rollback-c11' AND pr_ledger_c9_head.seeded = 0 AND pr_ledger_c9_head.next_part IS NULL
    AND pr_ledger_c9_head.from_at IS NULL);
-- the staged rows (r15 item 22): only rows of a generation that is not complete (gen != done_gen), and only while the
-- head is as this file leaves it (no generation open: every such row is dead). The guard reads the head the statement
-- above wrote, so the delete is safe whether or not the file runs as one transaction (no BEGIN here: D1 takes none).
DELETE FROM pr_ledger_c9_stage WHERE gen != (SELECT done_gen FROM pr_ledger_c9_head WHERE k = 1)
  AND EXISTS (SELECT 1 FROM pr_ledger_c9_head WHERE k = 1 AND op IS 'rollback-c11' AND seeded = 0 AND next_part IS NULL);
