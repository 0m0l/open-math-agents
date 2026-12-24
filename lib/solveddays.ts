import "server-only";
import { cachedJSON, sharedCopy } from "@/lib/edgecache";
import { getLiveCopy, getSolvedWhole, liveCopyOn } from "@/lib/db";
import { lastDay } from "@/lib/livecopy";

const KEY = "live-days:v2", TTL = 600, KEEP = 600;
/** Days counted: as many as /calendar shows. */
const DAYS = 120;
/**
 * Proofs accepted each day (UTC), from the same list as /solved and the 24-hour figure: each problem or step once, on the
 * day of its proof of record. For /live and /calendar, one copy for the whole network, made again every ten minutes at
 * most. Throws when the list cannot be read in full: no day is then called 0, or counted in part.
 */
export const solvedByDay = (): Promise<Record<string, number>> => cachedJSON(KEY, TTL, async () => {
  const out: Record<string, number> = {}, from = new Date(Date.now() - DAYS * 86_400_000).toISOString().slice(0, 10), list = await getSolvedWhole();
  if (!list) throw new Error("solved list not read in full");
  for (const s of list) { const d = s.created_at.slice(0, 10); if (d >= from) out[d] = (out[d] ?? 0) + 1; }
  return out;
}, { global: true, keepFor: KEEP });

/** The same with the last day it can speak of (a later day is not known, never 0) and when it was counted. With LIVE_COPY it comes from
 * the minute job's small copy (lib/livecopy.ts), whatever its age, and no page reads the solved list for it. */
export async function solvedDays(): Promise<{ days: Record<string, number>; last: string; at: number | null }> {
  if (!liveCopyOn()) return { days: await solvedByDay(), last: "9999", at: null };
  const c = await getLiveCopy();
  if (!c) throw new Error("no live copy yet");
  return { days: c.days, last: lastDay(c.at), at: c.at };
}

/** The copy that /live and /calendar make, at most 20 minutes old, or null. For the home page: it only reads this small copy and
 * never loads the whole solved list for one number. */
export async function solvedByDayKept(): Promise<Record<string, number> | null> {
  if (liveCopyOn()) {
    const live = await getLiveCopy(false); // (the home page never parses the solved list)
    return live && Date.now() - live.at < (TTL + KEEP) * 1000 ? live.days : null;
  }
  const c = await sharedCopy<Record<string, number>>(KEY, TTL + KEEP);
  return !c ? null : "value" in c ? c.value : (JSON.parse(c.text) as { value: Record<string, number> }).value;
}
