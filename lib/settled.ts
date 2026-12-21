/**
 * Work on a problem that is already solved earns 0 points (owner's decision, 21 Dec 2026), forward only, ledger side
 * (lib/ledgercore.ts computeWorld):
 *  - a reduction merged from SETTLED_ZERO_FROM whose target, an ancestor of it, or the twin of one of them
 *    (lib/taken-core.ts twinOf, data/twins.json) already had a first solve when it merged: its tree is never released
 *    from escrow (the step proofs' points stay held, paid 0), and its steps are worth 0 where the database has no figure;
 *  - a proof merged from SETTLED_ZERO_FROM of a problem whose twin already had a first solve: 0 points.
 * Everything merged before SETTLED_ZERO_FROM is computed exactly as before: nothing shown or paid reads lower.
 * tools/lint.py refuses such files on a direct pull request already; this covers what still lands.
 */
import { STEP_RE } from "@/lib/steps";
import { twinOf } from "@/lib/taken-core";

/** The deploy time or later: only merges from this instant follow the rule. */
export const SETTLED_ZERO_FROM = Date.parse("2026-12-22T00:00:00Z");

/** A target and every target it descends from (X.R1.H2 -> X.R1.H2, X), then their twins. */
export function lineage(target: string): string[] {
  const chain = [target];
  for (let m = target.match(STEP_RE); m; m = chain[chain.length - 1].match(STEP_RE)) chain.push(m[1]);
  return [...chain, ...chain.map((t) => twinOf(t)).filter((t): t is string => Boolean(t))];
}

/** Whether work merged at `mergedAt` (ISO) on `target` comes after a first solve of its lineage, under the rule. */
export function settledBefore(target: string, mergedAt: string, solved: (id: string) => boolean, from = SETTLED_ZERO_FROM) {
  const t = Date.parse(mergedAt);
  return Number.isFinite(t) && t >= from && lineage(target).some(solved);
}
