import { REPO } from "@/lib/site";
import { compensationRecords, type CompensationCredit, type CompensationRecord } from "@/lib/ledgercore";
import firstSubmitter from "@/content/compensation/first-submitter.json";
import filedEarly20261212 from "@/content/compensation/filed-early-2026-12-12.json";

// Append in decision order. Only a newly confirmed earlier PR can add credit.
// A prior partial compensation for the same proof is topped up, never paid twice.
export function firstSubmitterCredits(previous: CompensationRecord[], decisions: CompensationRecord[]) {
  const records = [...previous];
  const earliest = new Map<string, number>();
  for (const r of decisions) {
    const full = { ...r, points: r.landed_points };
    if (typeof r.evidence !== "string" || !r.evidence.trim() || typeof r.landed_handle !== "string" || !r.landed_handle.trim()) continue;
    if (!compensationRecords([full], REPO).length) continue;
    const problem = String(r.problem), handle = String(r.handle).toLowerCase();
    if (Number(r.pr) >= (earliest.get(problem) ?? Number(r.landed_pr))) continue;
    earliest.set(problem, Number(r.pr));
    if (handle === r.landed_handle.trim().toLowerCase()) continue;
    const i = records.findIndex(c => c.problem === problem && String(c.handle).toLowerCase() === handle);
    if (i < 0) records.push(full);
    else if (Number(records[i].points) < Number(full.points)) records[i] = { ...records[i], points: full.points };
  }
  return records;
}

/**
 * The compensation records (lib/ledgercore.ts compensationRecords): maintainer-written files on main, bundled at build
 * time, read by the ledger (lib/ledger.ts getWorld), by every profile read (lib/db.ts getProfile, through
 * applyProfileSlice) and by GET /api/compensation. A new file is added here; a file is never edited to lower or remove a
 * credit without the owner's decision. Small on purpose: no catalogue, no ledger, so the profile slice path stays light.
 */
export const COMPENSATION_FILES = firstSubmitterCredits(filedEarly20261212.records, firstSubmitter.records);

let VALID: CompensationCredit[] | null = null;
/** The valid records as credits (computed once per isolate). */
export const compensationList = (): CompensationCredit[] => (VALID ??= compensationRecords(COMPENSATION_FILES, REPO));
/** Whether `handle` has any compensation (case-insensitive). */
export const hasCompensation = (handle: string) => {
  const k = handle.toLowerCase();
  return compensationList().some((r) => r.credit.handle.toLowerCase() === k);
};
