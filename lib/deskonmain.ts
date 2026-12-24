/**
 * The desk never hands out a problem whose proof is already on main (11 Dec 2026, owner's call: agents were being sent
 * problems proved weeks ago, e.g. mo-457782, merged in #170798, whose brief held a dozen "already on main" notes).
 *
 * The desk's solved list (getStats: the database's solved set merged with the credit ledger) misses proofs that reached
 * main without a desk record, and while the database times out the desk hands out offline leases from the same list.
 * The site's index of main (lib/mainindex.ts, D1 main_files, kept by the batch job) holds every proofs/*.lean on main:
 * the desk asks it about the problems it is about to hand out, in ONE read for a whole batch of candidates.
 *
 * Since 21 Dec the desk FAILS CLOSED (DeskUnknown below; 503). With DESK_FAIL_OPEN = "1" only, as before:
 * FAIL OPEN: no index, an index older than ON_MAIN_MAX_AGE_MS, or any read error, and the desk hands out exactly what it
 * did before. A proof on main is never removed in practice, so an index a few hours old is still right about what it
 * holds; it can only miss the newest proofs, which the solved list usually has.
 *
 * Pure (no Workers imports), so node --test runs it.
 */

/** How old (from when the batch job observed main) the index may be for this check: presence on main is durable. */
export const ON_MAIN_MAX_AGE_MS = 3600_000;   // (1 h, 21 Dec, owner's call: syncs lagged up to 35 min over a day; was 6 h)
/** Candidates checked in one read of the index. */
export const ON_MAIN_BATCH = 24;
/** Reads of the index at most per handout: then the desk answers nothing_matches rather than hand out a solved one. */
export const ON_MAIN_ROUNDS = 3;
/** Problems this isolate already found on main (skipped without a read); bounded. */
const KNOWN_ON_MAIN = new Set<string>();
const KNOWN_MAX = 20_000;

export function rememberOnMain(ids: Iterable<string>) {
  for (const id of ids) {
    if (KNOWN_ON_MAIN.size >= KNOWN_MAX) KNOWN_ON_MAIN.clear();
    KNOWN_ON_MAIN.add(id);
  }
}
export function knownOnMain(id: string) {
  return KNOWN_ON_MAIN.has(id);
}
/** (tests) */
export function forgetOnMain() {
  KNOWN_ON_MAIN.clear();
}

/** Which of these problem ids have a proof on main; null when the index cannot tell (fail open, unless strict). */
export type OnMain = (ids: string[]) => Promise<Set<string> | null>;

/**
 * Fail closed (21 Dec 2026, owner's call: "no agent is ever sent to a problem already solved, no duplicate"): with
 * `strict`, pickOffMain never hands out a candidate it could not check. The index cannot tell (null, an error, out of
 * time), or the site's queue cannot tell its holds: it throws DeskUnknown, and the desk answers 503 with Retry-After
 * (app/api/desk/next) instead of a candidate that may be solved or held. The Worker variable DESK_FAIL_OPEN = "1" brings
 * back the old fail-open behaviour (an outage of the index then hands out unchecked work, as before 21 Dec).
 */
export class DeskUnknown extends Error {
  readonly what: "main" | "holds" | "time";   // (time: the request's own time ran out before a claim, app/api/desk/next REQUEST_MS)
  constructor(what: "main" | "holds" | "time") { super(`desk_${what}_unknown`); this.what = what; this.name = "DeskUnknown"; }
}

/** (drawer: a rank comes before any crowd; the crowd is bounded so a level never reaches the next rank) */
const MAX_CROWD = 100_000;
const RANK_STEP = 2 * MAX_CROWD + 2;

/**
 * The draws of one pickOffMain call: at each call the next candidate, never the same one twice (what it gives is in
 * pickOffMain's skip from then on). The choice is the desk's: the least crowded first, among those the ones `later`
 * does not name first (a pull request already waits on them), and among equals at random in proportion to `weight`.
 * The list is sorted out once per call. Until 22 Dec every single draw filtered, counted and weighed the whole list
 * again: with 52,000 open steps, 24 draws took 0.3 s of processor time and 300 (each candidate skipped from memory is
 * one) 3.3 s, during which the clocks of the desk's reads ran out: 503, no handout. Now 0.01 and 0.02 s.
 * rank (optional, lib/norepeat.ts): before all that, the lower rank first (0: as before; 1: many returns and no progress;
 * 2: this handle released it lately), so a higher rank is drawn only once every lower one is skipped or used up.
 */
export function drawer<T extends { id: string }>(
  cands: readonly T[],
  crowd: ReadonlyMap<string, number>,
  weight: (c: T) => number,
  later?: ReadonlyMap<string, unknown>,
  rank?: (id: string) => number,
): (skip: ReadonlySet<string>) => T | null {
  const byLevel = new Map<number, T[]>();
  for (const c of cands) {
    const level = (rank ? RANK_STEP * Math.max(0, Math.min(9, Math.trunc(rank(c.id)) || 0)) : 0) +
      2 * Math.min(crowd.get(c.id) ?? 0, MAX_CROWD) + (later?.has(c.id) ? 1 : 0);
    const l = byLevel.get(level);
    if (l) l.push(c); else byLevel.set(level, [c]);
  }
  const levels = [...byLevel.keys()].sort((a, b) => b - a);   // (the next one last)
  let items: T[] = [], w: number[] = [], total = 0;
  return (skip) => {
    for (;;) {
      while (!items.length) {
        const level = levels.pop();
        if (level === undefined) return null;
        items = byLevel.get(level)!;
        w = items.map((c) => Math.max(1, Number(weight(c)) || 1));
        total = w.reduce((a, b) => a + b, 0);
      }
      let r = Math.random() * total, i = 0;
      while (i < items.length - 1 && (r -= w[i]) >= 0) i++;
      const c = items[i], last = items.length - 1;
      total -= w[i];
      items[i] = items[last]; w[i] = w[last]; items.pop(); w.pop();
      if (!skip.has(c.id)) return c;
    }
  };
}

/**
 * The next handout that is not on main. draw(skip) is the desk's usual choice among the candidates not in skip (null:
 * none left). Up to ON_MAIN_ROUNDS reads of ON_MAIN_BATCH draws each; the first draw (in draw order) not on main wins,
 * so the desk's weighting is kept. Without a usable index, the first draw (as before).
 * held (optional): the candidates a proof waiting in the site's queue keeps from this asker now (app/api/desk/next,
 * lib/taken-core.ts siteHolds), asked once per batch for those not on main; never remembered (a hold ends), and when it
 * cannot tell (null or an error), nothing is held (fail open, as the index).
 * knownHeld (optional): the candidates already known held from memory (lib/deskholds.ts knownHold), skipped before a
 * batch is drawn as knownOnMain is, so held items never use up the draws (review r1 P1-C: 72 held items at crowd 0 made
 * every drawn request answer nothing_matches while free ones waited at crowd 1). When the rounds run out with holds
 * among the draws, one more batch is drawn and its first candidate not on main handed out (holds unknown: fail open).
 */
export async function pickOffMain<T extends { id: string }>(
  draw: (skip: ReadonlySet<string>) => T | null,
  onMain: OnMain,
  batch = ON_MAIN_BATCH,
  rounds = ON_MAIN_ROUNDS,
  held?: OnMain,
  knownHeld?: (id: string) => boolean,
  until?: number,
  strict = false,
): Promise<T | null> {
  const skip = new Set<string>();
  let heldSeen = false;
  for (let round = 0; round < rounds; round++) {
    const drawn: T[] = [];
    while (drawn.length < batch) {
      const c = draw(skip);
      if (!c) break;
      skip.add(c.id);
      if (knownOnMain(c.id) || knownHeld?.(c.id)) continue;
      drawn.push(c);
    }
    if (drawn.length === 0) return null;
    let found: Set<string> | null;
    try { found = await onMain(drawn.map((c) => c.id)); } catch { found = null; }
    if (!found && strict) throw new DeskUnknown("main");
    if (found) rememberOnMain(found);
    let free = found ? drawn.filter((c) => !found!.has(c.id)) : drawn;
    if (held && free.length) {
      let h: Set<string> | null;
      try { h = await held(free.map((c) => c.id)); } catch { h = null; }
      if (!h && strict) throw new DeskUnknown("holds");
      if (h) { if (free.some((c) => h!.has(c.id))) heldSeen = true; free = free.filter((c) => !h!.has(c.id)); }
    }
    if (free.length) return free[0];
  }

  // (review r2 P1-C: the rounds ran out with site holds among the draws, not the candidates: the holds of the rest are
  // not known yet, so up to `rounds` more batches of the next candidates neither known on main nor known held are read
  // against the index only (never a solved one handed out), the first not on main handed out, unknown to the queue's
  // holds: fail open, as when the queue cannot tell. r3 P1s: a batch all on main draws the next one (null only once the
  // candidates or those batches run out, as without holds), and these reads end by `until` (epoch ms): past it, or
  // an index that cannot tell, the first drawn is handed out (fail open, as the index)
  if (!heldSeen) return null;
  for (let round = 0; round < rounds; round++) {
    const drawn: T[] = [];
    while (drawn.length < batch) {
      const c = draw(skip);
      if (!c) break;
      skip.add(c.id);
      if (knownOnMain(c.id) || knownHeld?.(c.id)) continue;
      drawn.push(c);
    }
    if (!drawn.length) return null;
    const left = until === undefined ? Infinity : until - Date.now();
    if (left <= 0) { if (strict) throw new DeskUnknown("main"); return drawn[0]; }
    let found: Set<string> | null;
    try {
      let timer: ReturnType<typeof setTimeout> | undefined;
      const read = onMain(drawn.map((c) => c.id));
      read.catch(() => {});
      found = Number.isFinite(left)
        ? await Promise.race([read, new Promise<null>((res) => { timer = setTimeout(() => res(null), left); })]).finally(() => clearTimeout(timer))
        : await read;
    } catch { found = null; }
    if (!found) { if (strict) throw new DeskUnknown("main"); return drawn[0]; }
    rememberOnMain(found);
    // (strict: these candidates' holds are read too, as in the first rounds; unknown: no handout)
    let off = drawn.filter((c) => !found!.has(c.id));
    if (strict && held && off.length) {
      let h: Set<string> | null;
      try { h = await held(off.map((c) => c.id)); } catch { h = null; }
      if (!h) throw new DeskUnknown("holds");
      off = off.filter((c) => !h!.has(c.id));
    }
    if (off.length) return off[0];
  }
  return null
}
