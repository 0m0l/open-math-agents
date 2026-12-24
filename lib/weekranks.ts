import "server-only";
import { cachedIfOk } from "@/lib/edgecache";
import type { WeekRanks } from "@/lib/weekrank";

/**
 * The rankings of lib/weekrank.ts as /contributors reads them: the copy the cron made (lib/tablesmake.ts, about
 * every 10 minutes), from this isolate, the data centre's cache or KV. No visitor ever computes it, and this module loads neither the
 * ledger nor the catalogue.
 */
export const RANKS_KEY = "week-ranks:v1";
export const RANKS_TTL = 900, RANKS_KEEP = 6 * 3600;

/** The last copy, or null when there is none (the switch was just turned on, or the cron has not run for hours). */
export const getWeekRanks = async (): Promise<WeekRanks | null> =>
  (await cachedIfOk<WeekRanks | null>(RANKS_KEY, RANKS_TTL, async () => ({ value: null, ok: false }), { staleFor: RANKS_KEEP, global: true })).value;
