-- The submissions database (production: oma-submissions, binding SUBMISSIONS): the hz1 receipt each sub_accept row holds
-- (Julian's anti-replay, 19 Dec 2026: hz1's seq is its own global counter, signed, never reused; lib/acceptshadow.ts
-- ACCEPT_HZ_ALTERS and ACCEPT_HZ_INDEX state the same, tests/acceptshadow.test.mjs checks that they agree):
--   hz_key_id, hz_seq        the VERIFIED receipt's key_id and seq (NULL: no receipt verified, or the row was refused
--                            receipt_reused); at most one row per (hz_key_id, hz_seq): one hz1 receipt credits at most one
--                            site row. The accept refuses a second row (receipt_reused) in the row's own statement; the
--                            unique index is the backstop.
-- Numbered 0015: 0014 is sub_path_reserve. Needs 0002 (sub_accept) applied first. Every existing row gets NULL in both
-- (the partial index skips them: no conflict possible on existing data).
-- The accept action also adds the columns and the index on first use (each column only when missing), so applying this
-- is optional; run it ONCE (ALTERs: a second run, or one after the action added the columns, fails with "duplicate
-- column name: hz_key_id", harmlessly, changing nothing). Additive only (no DROP, no data). Apply (owner, once):
--   npx wrangler d1 execute oma-submissions --remote --file migrations/submissions/0015_sub_accept_hz_receipt.sql
-- It belongs to the submissions database only: never run it against oma-catalog or lts-bio-desk.
ALTER TABLE sub_accept ADD COLUMN hz_key_id TEXT;
ALTER TABLE sub_accept ADD COLUMN hz_seq INTEGER;
CREATE UNIQUE INDEX IF NOT EXISTS sub_accept_hz_receipt ON sub_accept (hz_key_id, hz_seq) WHERE hz_seq IS NOT NULL;
