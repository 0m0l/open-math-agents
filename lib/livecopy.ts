/**
 * What /live, /calendar and the tabs for countries and tokens show of the merged solved list, counted once (24 Dec 2026). Each of these pages read the whole
 * list (87,000 rows) or, when the shared copy of it was over 5 minutes old, built the whole ledger while its visitor waited:
 * about 300 MB in a Worker that may hold 128 (503, "error code: 1102"). With LIVE_COPY "1" the minute job (lib/db.ts
 * renewLedgerMerges) makes this small copy from the list it has in hand, and the pages only read the last one, whatever its
 * age, and say how old it is. The labs have a copy of their own (lib/labsmake.ts). Pure; read with getLiveCopy (lib/db.ts). Tests: tests/live-copy.test.mjs.
 */
import type { Outcome } from "@/lib/outcome";
import { personCounts, type PersonCounts, type SolvedLite } from "@/lib/rankcore";

export type LiveCopy = {
  at: number;
  /** Proofs of record accepted in the 24 hours before `at`, by what each one is. */
  day: Record<Outcome, number>;
  /** Proofs of record accepted each day (UTC), the last DAYS days. */
  days: Record<string, number>;
  /** What /live/countries adds up by country: each person's own counts. */
  people: PersonCounts[];
  /** The models named by the proofs (/live/tokens). */
  models: string[];
};
/** Days counted: as many as /calendar shows. */
export const DAYS = 120;
/** Past this age a page says when the figures were counted (the minute job makes them again about every two minutes). */
export const OLD_MS = 600_000;
const DAY = 86_400_000;

export function liveCopyOf(solved: Iterable<SolvedLite>, infoOf: (id: string) => { outcome: Outcome }, now = Date.now()): LiveCopy {
  const outcome = (id: string) => infoOf(id).outcome;
  const day: Record<Outcome, number> = { open: 0, pending: 0, misstated: 0, known: 0, warmup: 0, step: 0 };
  const days: Record<string, number> = {}, from = new Date(now - DAYS * DAY).toISOString().slice(0, 10), models = new Set<string>();
  for (const s of solved) {
    const d = s.created_at.slice(0, 10), m = s.model?.trim();
    if (d >= from) days[d] = (days[d] ?? 0) + 1;
    if (Date.parse(s.created_at) > now - DAY) day[outcome(s.problem_id)]++;
    if (m && !/^(?:sk-|ghp_|github_pat_|hf_|unknown$)/i.test(m)) models.add(m.toLowerCase());
  }
  return { at: now, day, days, people: personCounts(solved, outcome, now), models: [...models] };
}

export const isLiveCopy = (v: unknown) => {
  const c = v as LiveCopy | null;
  return !!c && Number.isFinite(c.at) && !!c.day && !!c.days && Array.isArray(c.people) && Array.isArray(c.models);
};

/** "HH:MM UTC, 14 min ago" once the copy is old, else null. */
export function oldCopy(at: number, now = Date.now()): string | null {
  const min = Math.round((now - at) / 60_000);
  if (now - at < OLD_MS) return null;
  const iso = new Date(at).toISOString(), day = iso.slice(0, 10) === new Date(now).toISOString().slice(0, 10) ? "" : `${iso.slice(0, 10)} `;
  return `${day}${iso.slice(11, 16)} UTC, ${min < 90 ? `${min} min` : `${Math.round(min / 60)} h`} ago`;
}

/** The last day the copy can speak of: its own, or the one before when it is old and that day has ended since (it lacks the
 * day's last hours, and says nothing of the days after: a page shows those as not known, never as 0). */
export function lastDay(at: number, now = Date.now()): string {
  const own = new Date(at).toISOString().slice(0, 10);
  return own === new Date(now).toISOString().slice(0, 10) || now - at < 2 * OLD_MS ? own : new Date(at - DAY).toISOString().slice(0, 10);
}
