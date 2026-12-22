import { submitLive, submitStore } from "@/lib/submitenv";
import { cachedJSON } from "@/lib/edgecache";
import type { DeskHold } from "@/lib/submitcore";
import { acceptHolds } from "@/lib/acceptholds";
import { SITE_HOLD_MS, siteHolds } from "@/lib/taken-core";

/**
 * B(2), 21 Dec 2026: the receipts in the site's queue that keep proof paths from an asker (lib/taken-core.ts siteHolds,
 * the one rule of GET /api/desk/taken and the desk's handouts, app/api/desk/next):
 *   final   credited at acceptance (while lib/acceptholds.ts says those holds are on), or accepted by the checking server
 *           and still open (checked): ONE shared set for every asker and path (lib/submitstore.ts deskFinalHolds, partial
 *           indexes only), cached FINAL_TTL_S seconds (this isolate, then the data centre's cache)
 *   window  another author's receipt of the last SITE_HOLD_MS (not a capped handle): per path and handle the earliest of
 *           the window (deskWindowHolds, read from the window's first receipt number on, so a path's older receipts are
 *           not scanned), kept per path in this isolate PATH_TTL_MS whatever the asker (the asker is applied here)
 * Review r1 (desk-site-held 9c52054), P1-A: every read runs inside the request's Budget (QUEUE_BUDGET_MS, at most
 * QUEUE_BUDGET_READS reads): once spent, the paths not known yet are answered "not held" (fail open, as the index of
 * main) and nothing more is read. P1-B: per-path memory instead of a key per random set of candidates. P1-C: knownHold
 * answers from memory without a read, so the desk skips known holds before drawing (lib/deskonmain.ts pickOffMain).
 */
export const QUEUE_BUDGET_MS = 1500;
export const QUEUE_BUDGET_READS = 6;
export const FINAL_TTL_S = 60;
export const PATH_TTL_MS = 30_000;
const PATH_MAX = 50_000;
const WINDOW_SEQ_STEP_MS = 10 * 60_000;

/** deadline 0: not started. The budget starts at the request's first read of the queue (within), not when the request
 * starts (Julian's review r1 C: slow stats or routing before it must not spend it and turn a healthy request into a 503). */
export type Budget = { deadline: number; reads: number; spent: boolean; acc?: boolean; live?: boolean; ms?: number };
export const queueBudget = (ms = QUEUE_BUDGET_MS): Budget => ({ deadline: 0, reads: 0, spent: false, ms });

/** f() within what is left of the budget; null when it is spent or runs out meanwhile (f then goes on unawaited). */
async function within<T>(b: Budget, f: () => Promise<T>, counted = true): Promise<T | null> {
  if (b.spent) return null;
  if (!b.deadline) b.deadline = Date.now() + (b.ms ?? QUEUE_BUDGET_MS);
  const left = b.deadline - Date.now();
  if (left <= 0 || (counted && b.reads >= QUEUE_BUDGET_READS)) { b.spent = true; return null; }
  if (counted) b.reads++;
  let timer: ReturnType<typeof setTimeout> | undefined;
  const out = new Promise<null>((res) => { timer = setTimeout(() => { b.spent = true; res(null); }, left); });
  const work = f();
  work.catch(() => {});   // (a read that fails after the budget ran out is not an unhandled rejection)
  try { return await Promise.race([work, out]); } finally { clearTimeout(timer); }
}

type Win = { seq: number; handle: string; receivedAt: string };
const WINDOW = new Map<string, { at: number; list: Win[] }>();
let FINAL: { at: number; acc: boolean; holds: Record<string, DeskHold> } | null = null;

/** (tests) */
export function forgetDeskHolds() { WINDOW.clear(); FINAL = null; }

function windowHold(path: string, by: string, capped: ReadonlySet<string>, now: number): DeskHold | null | undefined {
  const w = WINDOW.get(path);
  if (!w || now - w.at > PATH_TTL_MS) return undefined;
  if (!by) return null;
  return w.list.find((e) => siteHolds(e, by, now, capped)) ?? null;
}
const finalHold = (path: string, now: number) => (FINAL && now - FINAL.at <= 5 * FINAL_TTL_S * 1000 ? FINAL.holds[path] ?? null : null);

/** From memory only, no read: the hold on this path for `by` if one is known, else null (unknown counts as not held). */
export function knownHold(path: string, by: string, capped: ReadonlySet<string>, now = Date.now()): DeskHold | null {
  return finalHold(path, now) ?? windowHold(path, by, capped, now) ?? null;
}

/** After readDeskHolds answered null: true when the site simply has no queue to hold anything (no store, or the live
 * switch read as off), as opposed to a queue that could not be read in the budget. The fail-closed desk treats the first
 * as "nothing held" and only the second as unknown (lib/deskonmain.ts DeskUnknown). */
export const queueOff = (b: Budget): boolean => !submitStore() || b.live === false;
/**
 * The holds on these paths for `by` (siteHolds applied), reading what memory does not know within the budget. Without
 * `by`: final holds only. null when the queue cannot tell at all (no store, not live, nothing readable in the budget).
 */
export async function readDeskHolds(paths: string[], by: string, capped: ReadonlySet<string>, b: Budget, now = Date.now()): Promise<Map<string, DeskHold> | null> {
  const store = submitStore();
  if (!store || !paths.length) return null;
  // (the live switch and the acceptance holds read once per request, r2 P2: not again for every lookup)
  b.live ??= (await within(b, () => submitLive(), false)) ?? undefined;
  if (!b.live) return null;
  b.acc ??= (await within(b, () => acceptHolds(), false)) ?? undefined;
  const acc = b.acc ?? false;
  if (!FINAL || FINAL.acc !== acc || now - FINAL.at > FINAL_TTL_S * 1000) {
    try {
      const v = await within(b, () => cachedJSON(`desk-final-holds:v1:${acc ? "acc" : "-"}`, FINAL_TTL_S, async () => {
        const r = await store.deskFinalHolds(acc);
        return { at: Date.now(), holds: Object.fromEntries(r.holds), truncated: r.truncated };
      }));
      if (v) FINAL = { at: Math.min(now, Number(v.at) || now), acc, holds: v.holds as Record<string, DeskHold> };
    } catch { /* keep what is known */ }
  }
  const ps = [...new Set(paths)].slice(0, 200);
  const need = by ? ps.filter((p) => !finalHold(p, now) && windowHold(p, by, capped, now) === undefined) : [];
  // (a window read that fails, or the budget spent before it: those paths are unknown, so the answer is null, never a map
  // without them: Julian's review r1 D, a strict desk must not fail open silently once the final holds are loaded)
  let windowUnknown = need.length > 0;
  if (need.length) {
    try {
      const since = new Date(now - SITE_HOLD_MS).toISOString();
      const step = new Date(Math.floor((now - SITE_HOLD_MS) / WINDOW_SEQ_STEP_MS) * WINDOW_SEQ_STEP_MS).toISOString();
      const from = await within(b, () => cachedJSON(`desk-window-seq:v1:${step}`, WINDOW_SEQ_STEP_MS / 1000, async () => ({ seq: await store.receiptSeqAtOrAfter(step) })));
      const rows = from ? await within(b, () => store.deskWindowHolds(need, Number(from.seq) || 1, since)) : null;
      if (rows) {
        if (WINDOW.size + need.length > PATH_MAX) WINDOW.clear();
        for (const p of need) WINDOW.set(p, { at: now, list: rows.get(p) ?? [] });
        windowUnknown = false;
      }
    } catch { /* unknown: not held */ }
  }
  if (!FINAL && !ps.some((p) => WINDOW.has(p))) return null;   // (nothing could be read: the queue cannot tell)
  if (windowUnknown) return null;
  const out = new Map<string, DeskHold>();
  for (const p of ps) {
    const e = knownHold(p, by, capped, now);
    if (e && siteHolds(e, by, now, capped)) out.set(p, e);
  }
  return out;
}
