import "server-only";
import { getProblem, SETTLED } from "@/lib/catalog";
import { outcomeOf, type Outcome } from "@/lib/outcome";
import { globalCopyAt, renewGlobal } from "@/lib/edgecache";
import { COMPENSATION_PREFIX, CS_PREFIX, isCompensation, mergeSolved, PHYSICS_PREFIX, prKey, type Credit, type World } from "@/lib/ledgercore";
import type { Solved } from "@/lib/db";
import { weekRankings, weekStart, type RankCredit } from "@/lib/weekrank";
import { getWeekRanks, RANKS_KEEP, RANKS_KEY, RANKS_TTL } from "@/lib/weekranks";

/**
 * The rankings of lib/weekrank.ts, made by the cron right after it renewed the ledger's merges (lib/db.ts
 * renewLedgerMerges: the ledger is in memory then; one more read, the later proofs) at most every RENEW_MS, and kept in KV and the
 * data centres' caches. A page only reads that copy (lib/weekranks.ts): no visitor ever computes it.
 */
export const RENEW_MS = 600_000;

const STEP_TAIL = /(?:\.R\d{1,2}\.H[1-4])+$/;
const named = (fields: string[] | undefined) => (fields?.[0] && fields[0] !== "Uncategorised" ? fields[0] : null);
export function infoReader() {
  const seen = new Map<string, string | null>();
  // (a problem settled here has left the catalogue's list, not its field)
  for (const s of SETTLED) if (s.problem) seen.set(s.id, named(s.problem.fields));
  const fieldOf = (id: string): string | null => {
    if (id.startsWith(PHYSICS_PREFIX)) return "Physics";
    if (id.startsWith(CS_PREFIX)) return "Computer Science"; // (the name the catalogue uses)
    // a step counts in the field of its problem
    const root = id.replace(STEP_TAIL, "");
    let f = seen.get(root);
    if (f === undefined) seen.set(root, (f = named(getProblem(root)?.fields)));
    return f;
  };
  return (id: string): { outcome: Outcome; field: string | null } => ({ outcome: outcomeOf(getProblem(id)?.kind, id), field: fieldOf(id) });
}

/**
 * Every credit with its date: the merged solved list (points as shown there: 0 while on hold), then what that list
 * leaves out: the later proofs of a problem already solved, the physics and computer-science results and the compensations.
 *
 * later: every accepted proof the database has for the problems that have several, the one in the list included (null: not
 * read). Their points are added as the all-time board adds them, in full. A person's second proof of the same problem adds
 * its points, not a second result (the board counts distinct problems).
 *
 * A result is dated by its merge in the ledger when the ledger has it, by its pull request or, for a file merged with
 * others (batch or site pull requests, whose links do not name it), by its problem and person; else by the day it was
 * recorded. A credit recorded late so lands in the week its proof was merged, and stays there when the database's row
 * replaces the ledger's.
 */
export function* rankCredits(world: World, solved: Solved[], extra: Credit[], later: Solved[] | null = null): Generator<RankCredit> {
  const list = mergeSolved(solved, extra, world);
  const people = new Map<string, { s: Solved; later: boolean }[]>();
  const put = (s: Solved, isLater: boolean) => {
    const k = s.handle.toLowerCase();
    const l = people.get(k);
    if (l) l.push({ s, later: isLater });
    else people.set(k, [{ s, later: isLater }]);
  };
  for (const s of list) put(s, false);
  if (later?.length) {
    const several = new Set(later.map((s) => s.problem_id));
    const record = new Map<string, Solved>();
    for (const s of list) if (several.has(s.problem_id)) record.set(s.problem_id, s);
    const fromLedger = new Set(extra.map((c) => c.problem_id));
    for (const s of later) {
      const r = record.get(s.problem_id);
      if (!r) continue; // (not in the list yet: next time)
      if (prKey(r.pr_url) === prKey(s.pr_url)) continue;
      // The list still has the ledger's row for this problem: the person's own row here is the same proof.
      if (fromLedger.has(s.problem_id) && r.handle.toLowerCase() === s.handle.toLowerCase()) continue;
      put(s, true);
    }
  }
  for (const [k, rows] of people) {
    const byPr = new Map<string, string>(), byProblem = new Map<string, string>();
    const min = (m: Map<string, string>, key: string, at: string) => { const x = m.get(key); if (x === undefined || at < x) m.set(key, at); };
    for (const c of world.byHandle.get(k) ?? []) {
      if (isCompensation(c.problem_id)) continue;
      min(byPr, prKey(c.pr_url), c.created_at);
      min(byProblem, c.problem_id, c.created_at);
    }
    const counted = new Set<string>();
    for (const { s, later: isLater } of rows) {
      const m = byPr.get(prKey(s.pr_url)) ?? byProblem.get(s.problem_id);
      const at = m !== undefined && Date.parse(m) < Date.parse(s.created_at) ? m : s.created_at;
      const result = !counted.has(s.problem_id);
      counted.add(s.problem_id);
      yield { id: s.problem_id, handle: s.handle, model: s.model, points: s.points, at, result, later: isLater, disproof: s.polarity === "disproof", reduction: s.agent === "reduction" };
    }
  }
  const physics = new Set<string>();
  for (const c of extra) if (c.problem_id.startsWith(PHYSICS_PREFIX)) physics.add(c.problem_id);
  for (const c of extra) {
    const points = isCompensation(c.problem_id);
    if (!points && !c.problem_id.startsWith(PHYSICS_PREFIX) && !c.problem_id.startsWith(CS_PREFIX)) continue;
    // (the compensation of a physics problem names it without the prefix)
    const id = points ? c.problem_id.slice(COMPENSATION_PREFIX.length) : c.problem_id;
    yield { id: points && physics.has(PHYSICS_PREFIX + id) ? PHYSICS_PREFIX + id : id, handle: c.handle, model: c.model, points: c.points,
      at: c.created_at, result: !points, later: false, disproof: false, reduction: false };
  }
}

/** When this step last began, stored before it computes: a run cut off in it is not tried again at once. */
const TRIED_KEY = "week-ranks-tried";

/**
 * Called by the cron with the base it has just merged; readLater reads the later proofs. Answers the key when a new copy was
 * shared. When they cannot be read, a copy that has them stays (nobody is shown fewer points than a moment ago); without
 * one, the rankings are made without them and say so (later: false).
 */
export async function renewWeekRanks(b: { world: World; solved: Solved[]; extra: Credit[] }, readLater: () => Promise<Solved[] | null> = async () => null, now = Date.now()): Promise<string[]> {
  if (!b.solved.length || !b.world.entries) return [];
  const tried = await globalCopyAt(TRIED_KEY);
  if (now - tried < RENEW_MS && weekStart(tried) === weekStart(now)) return [];
  const mark: Promise<boolean>[] = [];
  await renewGlobal(TRIED_KEY, 600, 0, async () => ({ value: null, ok: true }), mark);
  if (!(await Promise.all(mark)).every(Boolean)) return [];
  const later = await readLater();
  if (!later && (await getWeekRanks())?.later) return [];
  // A person's first accepted proof, whatever the lists above say of it.
  const firstAt = (k: string) => {
    let first: string | undefined;
    for (const c of b.world.byHandle.get(k) ?? []) if (!isCompensation(c.problem_id) && (first === undefined || c.created_at < first)) first = c.created_at;
    return first;
  };
  const ok = await renewGlobal(RANKS_KEY, RANKS_TTL, RANKS_KEEP, async () => ({
    value: { ...weekRankings(rankCredits(b.world, b.solved, b.extra, later), infoReader(), now, firstAt), later: later !== null }, ok: true }));
  return ok ? [RANKS_KEY] : [];
}
