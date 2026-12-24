import "server-only";
import type { Solved } from "@/lib/db";
import { labStats, type LabsReport } from "@/lib/labstats";
import { infoReader } from "@/lib/weekranksmake";

/** The labs report (lib/labstats.ts) of the merged solved list. For the minute job alone (lib/db.ts renewLedgerMerges). */
export function labsReportOf(solved: Solved[], now = Date.now()): LabsReport {
  const info = infoReader();
  // (labStats asks for the outcome of a row, then for its field: one look-up for both)
  let id: string | null = null, got: ReturnType<typeof info> | null = null;
  const of = (x: string) => { if (x !== id || !got) { got = info(x); id = x; } return got; };
  return labStats(solved, (x) => of(x).outcome, now, (x) => of(x).field);
}
