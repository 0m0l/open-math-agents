-- The submissions database (production: oma-submissions, binding SUBMISSIONS): the double-credit RED ALERTs of "credit
-- at hz1 acceptance" (Julian, 19 Dec 2026 08:29Z; lib/acceptshadow.ts ACCEPT_SCHEMA states the same,
-- tests/acceptshadow.test.mjs checks that they agree):
--   sub_accept_alert   one row per receipt and kind (would_double_credit, credited_on_main, credited_twice; drill: a
--                      forced one, forced = 1), never cleared, never acted on: no credit is revoked automatically.
--                      accept_summary counts them (redAlerts, redAlertDrills); each is also logged ACCEPT_RED_ALERT.
-- Numbered 0013 (0014 on claude/shadow-accept-r5; renumbered on shadow stack s2: 0012 is the PR ledger's epoch).
-- Needs nothing applied first.
-- The action also creates it on first use (only while OMA_ACCEPT_SHADOW or OMA_ACCEPT_CREDIT is "1"), so applying this
-- is optional. Idempotent and additive only (IF NOT EXISTS; no DROP, no ALTER, no data). Apply (owner, once):
--   npx wrangler d1 execute oma-submissions --remote --file migrations/submissions/0013_sub_accept_alert.sql
-- It belongs to the submissions database only: never run it against oma-catalog or lts-bio-desk.
CREATE TABLE IF NOT EXISTS sub_accept_alert (seq INTEGER NOT NULL, kind TEXT NOT NULL, path TEXT NOT NULL, at TEXT NOT NULL,
     detail TEXT, forced INTEGER NOT NULL DEFAULT 0, op TEXT, PRIMARY KEY (seq, kind)) WITHOUT ROWID;
CREATE INDEX IF NOT EXISTS sub_accept_alert_at ON sub_accept_alert (at);
