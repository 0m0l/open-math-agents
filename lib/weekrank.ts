/**
 * The rankings of /contributors besides the all-time board: this week, last week, the newcomers, by field and
 * by AI model. One pass over the credits the site already has, made by the cron (lib/tablesmake.ts); a page only reads the result. Pure: no database, no catalogue. Tests: tests/week-rankings.test.mjs.
 *
 * Points are read, never computed: each credit keeps the points its row has (0 while the solved list has them on hold),
 * and lands in one week, the week of its `at`. So the weeks add up to the credits given here.
 */
import type { Outcome } from "@/lib/outcome";
import { labRanking, modelRanking, type LabRow, type ModelRow } from "@/lib/rankcore";

/** One credit: a result (result true), or points alone (a compensation). later: a proof of a problem the solved list gives to
 * another proof; models and labs leave it out, as the labs ranking does. at: ISO, when it was accepted. */
export type RankCredit = { id: string; handle: string; model: string | null; points: number; at: string; result: boolean; later?: boolean; disproof: boolean; reduction: boolean };
/** [rank, handle, points, results, refuted]: rank is shared by equal points and equal results. */
export type RankLine = [number, string, number, number, number];
export type Board = { people: number; points: number; results: number; rows: RankLine[] };
export type FieldBoard = Board & { name: string; slug: string; week: number };
export type WeekRanks = {
  at: number;
  /** Whether the later proofs of problems already solved are in the points (lib/weekranksmake.ts). */
  later: boolean;
  /** Monday 00:00 UTC of this week and of the last one; the day the newcomers' days began. */
  week: string; last: string; since: string;
  thisWeek: Board; lastWeek: Board; newcomers: Board;
  /** Every week with a credit, oldest first: [Monday, points, results, people]. */
  weeks: [string, number, number, number][];
  fields: FieldBoard[];
  models: ModelRow[]; labs: LabRow[];
  /** Results of the solved list: all, closures of reductions (no model applies), no model declared, a text that names no known model. */
  declared: { results: number; closures: number; none: number; other: number };
};

export const BOARD_ROWS = 300;
export const FIELD_ROWS = 50;
/** A newcomer: first accepted result in the last NEW_DAYS days. */
export const NEW_DAYS = 14;
const DAY = 86_400_000;
export const NO_FIELD = "No field listed";

/** Monday 00:00 UTC of the week of t (ms). */
export function weekStart(t: number): number {
  const day = Math.floor(t / DAY);
  return (day - ((day + 3) % 7)) * DAY; // 1 Jan 1970 was a Thursday
}
const iso = (t: number) => new Date(t).toISOString().slice(0, 10);
export const fieldSlug = (name: string) => name.toLowerCase().normalize("NFKD").replace(/[^a-z0-9]+/g, "-").replace(/^-|-$/g, "");

type Acc = { handle: string; points: number; results: number; disproofs: number };
class Tally {
  by = new Map<string, Acc>();
  add(c: RankCredit) {
    const k = c.handle.toLowerCase();
    let a = this.by.get(k);
    if (!a) this.by.set(k, (a = { handle: c.handle, points: 0, results: 0, disproofs: 0 }));
    a.points += c.points;
    if (!c.result) return;
    a.results++;
    if (c.disproof) a.disproofs++;
  }
  /** Points first, then results (the order of the all-time board), then the name; equal points and results share a rank. */
  board(max: number, keep: (k: string) => boolean = () => true): Board {
    const all = [...this.by.entries()].filter(([k]) => keep(k)).map(([, a]) => a);
    all.sort((a, b) => b.points - a.points || b.results - a.results || (a.handle.toLowerCase() < b.handle.toLowerCase() ? -1 : 1));
    const rows: RankLine[] = [];
    let rank = 0;
    for (let i = 0; i < Math.min(max, all.length); i++) {
      const a = all[i], up = all[i - 1];
      if (!up || up.points !== a.points || up.results !== a.results) rank = i + 1;
      rows.push([rank, a.handle, a.points, a.results, a.disproofs]);
    }
    return { people: all.length, points: all.reduce((n, a) => n + a.points, 0), results: all.reduce((n, a) => n + a.results, 0), rows };
  }
}

/**
 * info: what an id counts as (outcomeOf) and its one field, the first the catalogue lists (a step: its problem's), so
 * a result is in exactly one field. firstAt: when a person's first accepted proof was, if known to be earlier than
 * their first credit here (a later proof of a solved problem is accepted but not in the list).
 */
export function weekRankings(credits: Iterable<RankCredit>, info: (id: string) => { outcome: Outcome; field: string | null },
  now = Date.now(), firstAt: (handle: string) => string | undefined = () => undefined): WeekRanks {
  const t = weekTally(info, now);
  for (const c of credits) t.add(c);
  return t.done(firstAt);
}

/** weekRankings, given its credits one by one: they need not all be in memory together. */
export function weekTally(info: (id: string) => { outcome: Outcome; field: string | null }, now: number) {
  const week = weekStart(now), last = week - 7 * DAY;
  const since = now - NEW_DAYS * DAY;
  const weeks = new Map<number, Tally>(), fields = new Map<string, { all: Tally; week: number }>();
  const everyone = new Tally();
  const first = new Map<string, number>();
  // what labRanking and modelRanking read, in columns (tens of thousands of rows); problem_id is already what the result counts as (its outcome)
  const kinds: Outcome[] = [], handles: string[] = [], said: (string | null)[] = [], times: number[] = [];
  const results = { *[Symbol.iterator]() {
    for (let i = 0; i < kinds.length; i++) yield { problem_id: kinds[i], handle: handles[i], model: said[i], created_at: new Date(times[i]).toISOString() };
  } };
  let count = 0, closures = 0;
  const add = (c: RankCredit) => {
    const t = Date.parse(c.at), k = c.handle.toLowerCase();
    const w = weekStart(t);
    let tw = weeks.get(w);
    if (!tw) weeks.set(w, (tw = new Tally()));
    tw.add(c);
    everyone.add(c);
    if (c.result && t < (first.get(k) ?? Infinity)) first.set(k, t);
    const { field, outcome } = info(c.id);
    const name = field ?? NO_FIELD;
    let f = fields.get(name);
    if (!f) fields.set(name, (f = { all: new Tally(), week: 0 }));
    f.all.add(c);
    if (w === week) f.week += c.points;
    if (!c.result || c.later) return;
    count++;
    if (c.reduction) closures++;
    else { kinds.push(outcome); handles.push(c.handle); said.push(c.model); times.push(t); }
  };
  const done = (firstAt: (handle: string) => string | undefined): WeekRanks => {
    const isNew = (k: string) => {
      const earlier = Date.parse(firstAt(k) ?? "");
      const f = first.get(k);
      return f !== undefined && f >= since && !(earlier < since);
    };
    const known = (outcome: string) => outcome as Outcome;
    const models = modelRanking(results, known, now);
    const labs = labRanking(results, known, now);
    return {
      at: now, week: iso(week), last: iso(last), since: iso(since), later: false,
      thisWeek: (weeks.get(week) ?? new Tally()).board(BOARD_ROWS),
      lastWeek: (weeks.get(last) ?? new Tally()).board(BOARD_ROWS),
      newcomers: everyone.board(BOARD_ROWS, isNew),
      weeks: [...weeks.entries()].sort((a, b) => a[0] - b[0]).map(([w, t]) => {
        const b = t.board(0);
        return [iso(w), b.points, b.results, b.people];
      }),
      fields: [...fields.entries()].map(([name, f]) => ({ name, slug: fieldSlug(name), week: f.week, ...f.all.board(FIELD_ROWS) }))
        .sort((a, b) => Number(a.name === NO_FIELD) - Number(b.name === NO_FIELD) || b.points - a.points || (a.name < b.name ? -1 : 1)),
      models: models.rows, labs: labs.rows,
      declared: { results: count, closures, none: models.none, other: models.other },
    };
  };
  return { add, done };
}
