/**
 * Difficulty levels and the "hardest solved" board. Pure functions, no imports: lib/catalog.ts and the board page use
 * them, tests/levels.test.mjs checks them.
 *
 * Why a level: the catalogue's difficulty is a heuristic set mostly per source (every MathOverflow question 55, every
 * arXiv abstract 70, OEIS conjectures 37/45/55), so nearly everything sat between 37 and 70 and the number told a
 * reader little. The level keeps the same order and spreads it over 1-100 by rank: level L means harder than about
 * L% of the catalogue. Within one difficulty, an open problem ranks above a known result, and among open problems a
 * prize, a better-known problem (fame) and more forum discussion rank higher: a problem many people know and have
 * not solved is the harder bet. Problems that tie on all of these share one level.
 *
 * The level is for reading and ranking only. Points still follow the difficulty (lib/points.ts), and the ledger
 * recomputes past credits from it, so the difficulty itself must not change here.
 */

export type Levelable = { difficulty: number; kind: string; prize?: string | null; fame?: number; forumPosts?: number };

const KIND_RANK: Record<string, number> = { warmup: 0, known: 1, open: 2, unformalized: 2 };
const int = (x: number | undefined, hi: number) => Math.max(0, Math.min(hi, Math.round(Number.isFinite(x) ? (x as number) : 0)));

/** One number that orders problems: difficulty first, then kind, then (open problems only) prize, fame, discussion. */
export function levelKey(p: Levelable): number {
  const k = KIND_RANK[p.kind] ?? 1;
  const open = k === 2;
  const prize = open && p.prize ? 1 : 0;
  const fame = open ? int(p.fame, 100) : 0;
  const posts = open ? int(p.forumPosts, 99) : 0;
  return (((int(p.difficulty, 100) * 3 + k) * 2 + prize) * 101 + fame) * 100 + posts;
}

/**
 * The level (1-100) of each problem, in the same order: the mid-rank percentile of its key among all of them.
 * A typed-array sort of one number per problem: a few milliseconds for the ~63k problems, once per isolate.
 */
export function levels(ps: Levelable[]): number[] {
  const n = ps.length;
  if (n === 0) return [];
  const keys = new Float64Array(n);
  for (let i = 0; i < n; i++) keys[i] = levelKey(ps[i]);
  const sorted = keys.slice().sort();
  const levelOf = new Map<number, number>();
  for (let i = 0; i < n; ) {
    let j = i;
    while (j < n && sorted[j] === sorted[i]) j++;
    const mid = (i + (j - i) / 2) / n; // share of problems below, counting half the ties
    levelOf.set(sorted[i], Math.max(1, Math.min(100, Math.round(mid * 100))));
    i = j;
  }
  const out = new Array<number>(n);
  for (let i = 0; i < n; i++) out[i] = levelOf.get(keys[i])!;
  return out;
}

export type SolvedLike = { problem_id: string; handle: string; created_at: string; polarity?: string };
export type LevelInfo = { level: number; title: string };
export type HardestRow = {
  handle: string;
  /** The hardest problem this person solved (the earliest, among equals). */
  best: { id: string; title: string; level: number; at: string; disproof: boolean };
  /** Their levels, hardest first (catalogue problems only; steps of reductions have no level). */
  levels: number[];
  solved: number;
};

/**
 * Everyone who solved a catalogue problem, ranked by the level of the hardest one; ties go to the second hardest,
 * then the third, and so on, then to whoever got there first. A disproof counts like a proof (the site's rule).
 */
export function hardestBoard(solved: SolvedLike[], info: (id: string) => LevelInfo | undefined): HardestRow[] {
  const by = new Map<string, { handle: string; seen: Set<string>; items: { id: string; title: string; level: number; at: string; disproof: boolean }[] }>();
  for (const s of solved) {
    if (!s.handle || !s.problem_id) continue;
    const p = info(s.problem_id);
    if (!p) continue;
    const k = s.handle.toLowerCase();
    let e = by.get(k);
    if (!e) { e = { handle: s.handle, seen: new Set(), items: [] }; by.set(k, e); }
    if (e.seen.has(s.problem_id)) continue;
    e.seen.add(s.problem_id);
    e.items.push({ id: s.problem_id, title: p.title, level: p.level, at: s.created_at, disproof: s.polarity === "disproof" });
  }
  const rows: HardestRow[] = [];
  for (const e of by.values()) {
    e.items.sort((a, b) => b.level - a.level || (a.at < b.at ? -1 : a.at > b.at ? 1 : 0));
    rows.push({ handle: e.handle, best: e.items[0], levels: e.items.map((x) => x.level), solved: e.items.length });
  }
  rows.sort((a, b) => {
    const n = Math.max(a.levels.length, b.levels.length);
    for (let i = 0; i < n; i++) {
      const d = (b.levels[i] ?? 0) - (a.levels[i] ?? 0);
      if (d) return d;
    }
    if (a.best.at !== b.best.at) return a.best.at < b.best.at ? -1 : 1;
    return a.handle.localeCompare(b.handle);
  });
  return rows;
}
