-- The accept lane's skip marks per mode (lib/acceptlane.ts laneSkipMarks; DRAFT, unused while OMA_ACCEPT_LANE_KEYS holds
-- no key): receipts the lane is done with, for the mode it gave them up in (a live claim leaves out live marks only, so
-- a shadow sample's never carry into live; a shadow claim leaves out both). A lane claim (lib/submitstore.ts claim
-- opts.laneSkip) leaves their submissions out, so the GitHub lanes take them at once. Also created on first use
-- (lib/submitstore.ts SCHEMA, lib/acceptlane.ts LANE_SKIP_TABLE).
-- A new table, not 0009's edited: a D1 where 0009 already ran keeps its table as it was (CREATE TABLE IF NOT EXISTS
-- would never add the mode column). Its marks (either shape of 0009) are moved here as shadow marks: a live claim
-- retries those receipts, never skips one wrongly. Numbered 0010 to stay clear of claude/shadow-accept-r2's 0005 and
-- 0006; renumber at merge if needed.
CREATE TABLE IF NOT EXISTS sub_lane_skip2 (seq INTEGER NOT NULL, mode TEXT NOT NULL CHECK (mode IN ('live', 'shadow')), at TEXT NOT NULL, claim TEXT NOT NULL, PRIMARY KEY (seq, mode));
INSERT OR IGNORE INTO sub_lane_skip2 (seq, mode, at, claim) SELECT seq, 'shadow', at, claim FROM sub_lane_skip;
DROP TABLE IF EXISTS sub_lane_skip;
