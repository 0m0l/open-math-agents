-- The submissions database (production: oma-submissions, binding SUBMISSIONS): two partial indexes for the daily report
-- of decisions by cause (tools/reject_causes.py, .github/workflows/reject-causes.yml), which reads only its window's
-- rejections (by updated_at) and landings (by landed_at), naming these indexes with INDEXED BY. Without them that report
-- would read every rejection ever made; with them it reads the window's rows only.
-- Partial: rows still queued or claimed (the busy ones) are never in them, so the lanes' writes do not maintain them.
-- Not created by the Worker (lib/submitstore.ts init): building them reads every row of sub_queue once, too long for a
-- request (the first cold request after a deploy would build them, and a D1 timeout would make every request retry).
-- Until they exist the report fails (exit 2) and nothing else changes.
-- Idempotent and additive only (IF NOT EXISTS; no DROP, no ALTER, no data). Apply (owner, once, at a quiet time):
--   npx wrangler d1 execute oma-submissions --remote --file migrations/submissions/0021_sub_queue_report_at.sql
-- (0019/0020 are taken by the live-reserve branch.) It belongs to the submissions database only: never run it against
-- oma-catalog or lts-bio-desk.
CREATE INDEX IF NOT EXISTS sub_queue_rejected_at ON sub_queue (updated_at) WHERE state = 'rejected';
CREATE INDEX IF NOT EXISTS sub_queue_landed_at ON sub_queue (landed_at) WHERE state IN ('landed', 'accepted');
