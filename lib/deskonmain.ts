/**
 * The desk never hands out a problem whose proof is already on main (11 Dec 2026, owner's call: agents were being sent
 * problems proved weeks ago, e.g. mo-457782, merged in #170798, whose brief held a dozen "already on main" notes).
 *
 * The desk's solved list (getStats: the database's solved set merged with the credit ledger) misses proofs that reached
 * main without a desk record, and while the database times out the desk hands out offline leases from the same list.
 * The site's index of main (lib/mainindex.ts, D1 main_files, kept by the batch job) holds every proofs/*.lean on main:
 * the desk asks it about the problems it is about to hand out, in ONE read for a whole batch of candidates.
 *
 * FAIL OPEN: no index, an index older than ON_MAIN_MAX_AGE_MS, or any read error, and the desk hands out exactly what it
 * did before. A proof on main is never removed in practice, so an index a few hours old is still right about what it
 * holds; it can only miss the newest proofs, which the solved list usually has.
 *
 * Pure (no Workers imports), so node --test runs it.
 */

/** How old (from when the batch job observed main) the index may be for this check: presence on main is durable. */
export const ON_MAIN_MAX_AGE_MS = 6 * 3600_000;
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

/** Which of these problem ids have a proof on main; null when the index cannot tell (fail open). */
export type OnMain = (ids: string[]) => Promise<Set<string> | null>;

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
    if (found) rememberOnMain(found);
    let free = found ? drawn.filter((c) => !found!.has(c.id)) : drawn;
    if (held && free.length) {
      let h: Set<string> | null;
      try { h = await held(free.map((c) => c.id)); } catch { h = null; }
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
    if (left <= 0) return drawn[0];
    let found: Set<string> | null;
    try {
      let timer: ReturnType<typeof setTimeout> | undefined;
      const read = onMain(drawn.map((c) => c.id));
      read.catch(() => {});
      found = Number.isFinite(left)
        ? await Promise.race([read, new Promise<null>((res) => { timer = setTimeout(() => res(null), left); })]).finally(() => clearTimeout(timer))
        : await read;
    } catch { found = null; }
    if (!found) return drawn[0];
    rememberOnMain(found);
    const free = drawn.find((c) => !found!.has(c.id));
    if (free) return free;
  }
  return null
}
