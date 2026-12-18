-- The submissions database (production: oma-submissions, binding SUBMISSIONS): the SHADOW record of "credit at hz1
-- acceptance" (lib/acceptshadow.ts, the queue's 'accept' action while OMA_ACCEPT_SHADOW is "1"): per receipt (seq), what
-- the site WOULD decide if a file the checking server accepted were credited then: would_credit (1/0) and refuse_reason
-- (comma-joined; NULL when none), with the receipt's fields (path, sha256, git_blob, env_commit, lts_check_commit,
-- toolchain, prereqs as [{path, blob}] JSON, bytes, job_id, attempt, failed_check), the signed record's exact bytes
-- (record), its signature (verdict_sig), key_id and whether it verified (sig_ok). mirror_sha and mirror_state: kept NULL
-- in shadow (for the mirror's commit later).
-- Written by nothing else and read by nothing in the live path: no sub_queue state, credit, receipt, claim order or
-- points depend on it. The action also creates it on first use (only while the flag is on), so applying this is optional.
-- Idempotent and additive only (IF NOT EXISTS; no DROP, no ALTER, no data). Apply (owner, once):
--   npx wrangler d1 execute oma-submissions --remote --file migrations/submissions/0002_sub_accept.sql
-- It belongs to the submissions database only: never run it against oma-catalog or lts-bio-desk.
-- (lib/acceptshadow.ts ACCEPT_SCHEMA states the same; tests/acceptshadow.test.mjs checks that the two agree.)
CREATE TABLE IF NOT EXISTS sub_accept (seq INTEGER PRIMARY KEY, claim TEXT, path TEXT NOT NULL, sha256 TEXT NOT NULL,
     git_blob TEXT, env_commit TEXT, lts_check_commit TEXT, toolchain TEXT, prereqs TEXT NOT NULL DEFAULT '[]',
     bytes INTEGER, job_id TEXT, attempt INTEGER, failed_check TEXT,
     record TEXT, verdict_sig TEXT, key_id TEXT, sig_ok INTEGER NOT NULL DEFAULT 0, accepted_at TEXT NOT NULL,
     updated_at TEXT NOT NULL, seen INTEGER NOT NULL DEFAULT 1, would_credit INTEGER NOT NULL, refuse_reason TEXT,
     mirror_sha TEXT, mirror_state TEXT);
CREATE INDEX IF NOT EXISTS sub_accept_at ON sub_accept (accepted_at);
