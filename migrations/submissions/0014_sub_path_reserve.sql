-- The submissions database (production: oma-submissions, binding SUBMISSIONS): the final reservation of a path, one row
-- per path (Julian's P1, 19 Dec 2026 13:36Z, the cross-lane race; lib/acceptshadow.ts PATH_RESERVE_* and ACCEPT_SCHEMA
-- state the same, tests/acceptshadow.test.mjs checks that they agree):
--   sub_path_reserve   kind 'accept': a receipt credited at acceptance (holder receipt:<seq>, seq, no expiry), written in
--                      the batch that credits it; kind 'publish': a publisher's lease taken right before its push (the
--                      queue's path_reserve action, tools/path_reserve.sh), expires_at its end, op the call that took it,
--                      seq the publisher's own receipt (the site's landing of that receipt) or NULL.
-- Numbered 0014: 0013 is sub_accept_alert (shadow stack s2). Needs 0002 (sub_accept) for the reads that join it.
-- The accept and the path_reserve action also create it on first use, so applying this is optional. Idempotent and
-- additive only (IF NOT EXISTS; no DROP, no ALTER, no data). Apply (owner, once):
--   npx wrangler d1 execute oma-submissions --remote --file migrations/submissions/0014_sub_path_reserve.sql
-- It belongs to the submissions database only: never run it against oma-catalog or lts-bio-desk.
CREATE TABLE IF NOT EXISTS sub_path_reserve (path TEXT PRIMARY KEY, kind TEXT NOT NULL, holder TEXT NOT NULL, seq INTEGER,
     at TEXT NOT NULL, expires_at TEXT, op TEXT) WITHOUT ROWID;
