// Difficulty levels and the hardest-solved board (lib/levelcore.ts). No network.
// Run: node --experimental-strip-types --no-warnings --test tests/levels.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import test from "node:test";

const { levels, levelKey, hardestBoard } = await import("../lib/levelcore.ts");

test("levels spread a bunched catalogue over 1-100 and keep the order", () => {
  // Like the real catalogue: a few warm-ups, a block of identical values (one per source), a few famous problems.
  const ps = [
    ...Array.from({ length: 50 }, () => ({ difficulty: 6, kind: "warmup" })),
    ...Array.from({ length: 300 }, (_, i) => ({ difficulty: 45, kind: "known", fame: i % 100 })),
    ...Array.from({ length: 600 }, (_, i) => ({ difficulty: 55, kind: "unformalized", fame: 30 + (i % 40), forumPosts: i % 7 })),
    ...Array.from({ length: 40 }, () => ({ difficulty: 70, kind: "unformalized", fame: 40 })),
    { difficulty: 100, kind: "open", fame: 100, prize: "$1,000,000" },
  ];
  const lv = levels(ps);
  assert.equal(lv.length, ps.length);
  assert.ok(Math.min(...lv) >= 1 && Math.max(...lv) <= 100);
  assert.equal(lv.at(-1), 100, "the single hardest problem is level 100");
  assert.ok(lv[0] <= 3, "warm-ups are near the bottom");
  // order kept: a higher difficulty never gets a lower level
  for (let i = 0; i < ps.length; i++) for (let j = 0; j < ps.length; j += 37) {
    if (ps[i].difficulty > ps[j].difficulty) assert.ok(lv[i] >= lv[j], `${i} vs ${j}`);
  }
  // the 55 block is no longer one number: fame and discussion spread it
  const block = new Set(lv.slice(350, 950));
  assert.ok(block.size >= 20, `55 block spread over ${block.size} levels`);
  // identical problems share a level
  assert.equal(new Set(lv.slice(0, 50)).size, 1);
  assert.equal(new Set(lv.slice(950, 990)).size, 1);
});

test("within one difficulty: open above known; fame counts only for open problems", () => {
  assert.ok(levelKey({ difficulty: 50, kind: "open" }) > levelKey({ difficulty: 50, kind: "known", fame: 100 }));
  assert.ok(levelKey({ difficulty: 51, kind: "warmup" }) > levelKey({ difficulty: 50, kind: "open", fame: 100, prize: "$500", forumPosts: 99 }));
  assert.equal(levelKey({ difficulty: 40, kind: "known", fame: 10 }), levelKey({ difficulty: 40, kind: "known", fame: 90 }));
  assert.ok(levelKey({ difficulty: 40, kind: "open", prize: "$100" }) > levelKey({ difficulty: 40, kind: "open", fame: 100, forumPosts: 99 }));
  assert.equal(levelKey({ difficulty: NaN, kind: "open" }), levelKey({ difficulty: 0, kind: "open" }));
  assert.deepEqual(levels([]), []);
  assert.deepEqual(levels([{ difficulty: 30, kind: "known" }]), [50]);
});

test("hardest board: ranked by the hardest level, then the next ones, then the earliest", () => {
  const info = { a: 90, b: 60, c: 60, d: 20, e: 90 };
  const look = (id) => (id in info ? { level: info[id], title: `P ${id}` } : undefined);
  const rows = hardestBoard([
    { problem_id: "d", handle: "many", created_at: "2026-11-01T00:00:00Z" },
    { problem_id: "b", handle: "many", created_at: "2026-11-02T00:00:00Z" },
    { problem_id: "c", handle: "many", created_at: "2026-11-03T00:00:00Z" },
    { problem_id: "a", handle: "Late", created_at: "2026-11-05T00:00:00Z" },
    { problem_id: "e", handle: "early", created_at: "2026-11-04T00:00:00Z", polarity: "disproof" },
    { problem_id: "a", handle: "late", created_at: "2026-11-06T00:00:00Z" }, // same person, same problem twice: once
    { problem_id: "step.R1.H1", handle: "stepper", created_at: "2026-11-01T00:00:00Z" }, // no level: not ranked
    { problem_id: "b", handle: "", created_at: "2026-11-01T00:00:00Z" },
  ], look);
  assert.deepEqual(rows.map((r) => r.handle), ["early", "Late", "many"]);
  assert.equal(rows[0].best.disproof, true);
  assert.equal(rows[1].solved, 1);
  assert.deepEqual(rows[2].levels, [60, 60, 20]);
  assert.equal(rows[2].best.id, "b", "the earliest of two equal hardest problems");
  // one hard problem beats many easier ones
  const r2 = hardestBoard([
    { problem_id: "a", handle: "one", created_at: "2026-12-01T00:00:00Z" },
    ...["b", "c", "d"].map((id) => ({ problem_id: id, handle: "three", created_at: "2026-11-01T00:00:00Z" })),
  ], look);
  assert.equal(r2[0].handle, "one");
});
