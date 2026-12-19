-- The accept lane's skip marks (lib/acceptlane.ts laneSkipMarks; DRAFT, unused while OMA_ACCEPT_LANE_KEYS holds no key):
-- receipts the lane is done with, per mode (a live claim ignores shadow marks). A lane claim (lib/submitstore.ts claim opts.laneSkip) leaves their submissions out, so
-- the GitHub lanes take them at once. Numbered 0009 to stay clear of claude/shadow-accept-r2's 0005+; renumber at merge
-- if needed. Also created on first use (lib/submitstore.ts SCHEMA, lib/acceptlane.ts LANE_SKIP_TABLE).
CREATE TABLE IF NOT EXISTS sub_lane_skip (seq INTEGER NOT NULL, mode TEXT NOT NULL CHECK (mode IN ('live', 'shadow')), at TEXT NOT NULL, claim TEXT NOT NULL, PRIMARY KEY (seq, mode));
