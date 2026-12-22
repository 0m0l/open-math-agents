-- The accept lane's skip marks (lib/acceptlane.ts laneSkipMarks; DRAFT, unused while OMA_ACCEPT_LANE_KEYS holds no key):
-- receipts the lane is done with. A lane claim (lib/submitstore.ts claim opts.laneSkip) leaves their submissions out, so
-- the GitHub lanes take them at once. Numbered 0007 (was 0009 on claude/hz-accept-lane-r3; renumbered at the rebase onto
-- claude/shadow-accept-r2: one sequence 0002-0008). Superseded by 0008 (sub_lane_skip2), which must run after it.
-- Also created on first use (lib/submitstore.ts SCHEMA, lib/acceptlane.ts LANE_SKIP_TABLE).
CREATE TABLE IF NOT EXISTS sub_lane_skip (seq INTEGER PRIMARY KEY, at TEXT NOT NULL, claim TEXT NOT NULL);
