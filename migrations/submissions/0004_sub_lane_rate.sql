-- The submissions database (production: oma-submissions, binding SUBMISSIONS): the accept lane's per-key request counter
-- (lib/acceptlane.ts takeLaneRate; DRAFT, used only while the Worker secret OMA_ACCEPT_LANE_KEYS holds a key): one row per
-- lane key ("lane:<name>"), w the start (ms) of the current minute, n the lane's requests in it. Nothing else reads it.
-- The route also creates it on first use, so applying this is optional. Idempotent and additive only (IF NOT EXISTS; no
-- DROP, no ALTER, no data). Apply (owner, once, only if the lane goes ahead):
--   npx wrangler d1 execute oma-submissions --remote --file migrations/submissions/0004_sub_lane_rate.sql
-- It belongs to the submissions database only: never run it against oma-catalog or lts-bio-desk.
-- (lib/acceptlane.ts LANE_RATE_TABLE states the same; tests/acceptlane.test.mjs checks that the two agree.)
CREATE TABLE IF NOT EXISTS sub_lane_rate (k TEXT PRIMARY KEY, w INTEGER NOT NULL, n INTEGER NOT NULL);
