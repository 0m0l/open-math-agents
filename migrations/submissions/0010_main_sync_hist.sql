-- The commits of main the site's index published (lib/submitstore.ts mainSync, on a sync's last chunk), the newest
-- MAIN_HIST_KEEP (500) by first publish: when each was first and last published, and the facts of its tree the batch job
-- sent with it (tools/main_sync.py facts, lib/mainindex.ts MainFacts; NULL: not sent or not read): land_stop (1 when
-- .github/land-audit-stop is in the tree), rules (the blobs of tools/lint.py and tools/large_proofs.txt), flagged (a JSON
-- array of the statement ids flagged in content/open_review.json and content/community_review.json). Read only by the
-- accept lane's admission (lib/acceptadmit.ts): main_sync keeps the latest commit alone. Also created on first use
-- (lib/submitstore.ts SCHEMA). Numbered 0010: after r6's 0002-0008 and claude/shadow-accept-r3's 0009_pr_ledger_r8.sql.
CREATE TABLE IF NOT EXISTS main_sync_hist (commit_sha TEXT PRIMARY KEY, first_at TEXT NOT NULL, last_at TEXT NOT NULL,
  land_stop INTEGER, rules TEXT, flagged TEXT) WITHOUT ROWID;
CREATE INDEX IF NOT EXISTS main_sync_hist_first ON main_sync_hist (first_at);
-- (empty at first: the next sync's publish, a confirmation included, records the commit the index holds then; no read of
-- main_sync here, so it also runs on a D1 where the Worker never created that table)
