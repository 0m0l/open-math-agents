/**
 * The desk does not deal the same dead work again (23 Dec 2026, owner's call). Among the problems (and steps) it draws,
 * app/api/desk/next puts:
 *   - after all the others, those this handle released in the last NOREPEAT_DAYS days (rank 2);
 *   - after the rest, those many handles handed back with no progress in those days (rank 1, STALE below).
 * Only the desk's own choice changes: a problem asked for by name (problem=, tools/oma.sh next --problem) is handed out as
 * before. Nothing is ever removed: when every candidate has a rank, the lowest is drawn, so the desk answers what it
 * answered before rather than nothing. Without the lists (the database cannot tell, the 045 migration not applied, the
 * switch off), every rank is 0: today's behaviour.
 *
 * The switch: the Worker variable DESK_NOREPEAT = "0", or the DESK_KV key NOREPEAT_OFF_KEY (any value; kept across the
 * hourly deploy, which puts back the variables cloudflare.config.ts declares), turns it off without a deploy.
 *
 * Pure (no Workers imports), so node --test runs it.
 */

export const NOREPEAT_DAYS = 7;
/** The latest leases of the handle read (the busiest handle released 16,000 distinct problems in 7 days, 23 Dec). */
export const RELEASED_MAX = 5000;
/** Many returns and no progress: at least `returns` hand-backs (released or expired, a reduction aside) from at least
 * `handles` handles in NOREPEAT_DAYS days, and no lease submitted or settled, no reduction (152 problems on 23 Dec). */
export const STALE = { returns: 10, handles: 5 } as const;
/** How long a request waits for the lists (usually served from memory or the data centre's cache). */
export const NOREPEAT_MS = 1500;
/** The DESK_KV key that turns it off while present. */
export const NOREPEAT_OFF_KEY = "desk:norepeat-off:v1";

export type NoRepeat = { released: ReadonlySet<string>; stale: ReadonlySet<string> };
export type Rank = (id: string) => number;

/** The switch's value: off only for "0" (unset, "1" or anything else: on). */
export function noRepeatOn(v: unknown): boolean {
  return String(v ?? "").trim() !== "0";
}

/** A list as the database answers it (a JSON array of ids): a set, or null when it is not one. */
export function idSet(v: unknown): Set<string> | null {
  return Array.isArray(v) ? new Set(v.filter((x): x is string => typeof x === "string" && x.length > 0)) : null;
}

/** The rank of each id: 2 released by this handle lately, 1 stale, 0 otherwise; undefined without lists (no change). */
export function noRepeatRank(n: NoRepeat | null | undefined): Rank | undefined {
  if (!n || (!n.released.size && !n.stale.size)) return undefined;
  return (id) => (n.released.has(id) ? 2 : n.stale.has(id) ? 1 : 0);
}

/** The candidates of the lowest rank present (all of them without a rank): what a plain pick chooses among. */
export function lowestRank<T extends { id: string }>(cands: readonly T[], rank: Rank | undefined): T[] {
  if (!rank || !cands.length) return [...cands];
  let min = Infinity;
  for (const c of cands) min = Math.min(min, rank(c.id));
  return cands.filter((c) => rank(c.id) === min);
}
