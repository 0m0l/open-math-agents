import { getProblem } from "@/lib/catalog";
import { outcomeOf } from "@/lib/outcome";
import { parseStep } from "@/lib/steps";
import { encodeBadges, type BadgeCopy, type BadgeInput } from "@/lib/badges";

/** What each problem or step counts as, for the badges and the charts: a step takes its problem's field and source. */
export const info = (id: string) => {
  const own = getProblem(id);
  let home = own, up: string | undefined = id;
  // A step's id names its parent (X.R1.H2 -> X; lib/steps.ts): no need for the list of every step (59k rows, 28 MB on
  // 11 Dec), whose copy per render made /a/<handle> exceed the Worker's 128 MB (Error 1102).
  for (let i = 0; !home && i < 4 && (up = parseStep(up!)?.parent); i++) home = getProblem(up);
  return { outcome: outcomeOf(own?.kind, id), fields: home?.fields ?? [], source: home ? home.source : null };
};

const usable = (r: BadgeInput["records"][number] | null) => !!r && typeof r.problem_id === "string" && typeof r.handle === "string"
  && typeof r.created_at === "string" && !Number.isNaN(Date.parse(r.created_at))
  && (r.contributors == null || (Array.isArray(r.contributors) && r.contributors.every((c) => typeof c === "string")));

/** The badge copy of a merged solved list (lib/db.ts renewLedgerMerges, lib/tablesmake.ts). A row the badges cannot count (no date,
 * no name) is left out, with one line in the log for all of them: it does not cost everyone else the copy. */
export function badgeCopyOf(records: Iterable<BadgeInput["records"][number]>): BadgeCopy {
  let rows = 0, first = "";
  function* good() {
    for (const r of records) if (usable(r)) yield r; else if (!rows++) first = String(r?.problem_id).slice(0, 120);
  }
  const copy = encodeBadges(good(), info);
  if (rows) console.error({ event: "badge_copy_rows_skipped", rows, first });
  return copy;
}
