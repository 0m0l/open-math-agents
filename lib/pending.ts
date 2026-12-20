import { getPrList, type PrList, type PublishedPr } from "@/lib/submissions";
import { kindOf, recentQueue } from "@/lib/queueplace";
import { status, utc } from "@/lib/track";

// Reuse the tracker's cached snapshot. Only exact IDs are looked up, never batch titles or parent IDs.
const indexes = new WeakMap<PrList, Map<string, PublishedPr[]>>();

export async function getRelatedPrs() {
  // A retired math PR list is empty. Reserve null for failures of an active feed.
  if (process.env.OMA_HETZNER_ORIGIN) return { asOf: null, byId: new Map<string, PublishedPr[]>() };
  const list = await getPrList();
  if (!list || !recentQueue(list)) return null;

  let byId = indexes.get(list);
  if (!byId) {
    byId = new Map<string, PublishedPr[]>();
    // As in openStates, the last published row wins, including a later rejection.
    const unique = new Map<number, PublishedPr>();
    for (const row of list.prs) unique.set(row.pr, row);
    for (const row of unique.values()) {
      if (row.st === "rejected" || (row.f && !row.f.endsWith(`/${row.id}.lean`))) continue;
      const bucket = byId.get(row.id);
      if (bucket) bucket.push(row);
      else byId.set(row.id, [row]);
    }
    indexes.set(list, byId);
  }
  return { asOf: utc(list.at), byId };
}

export function submissionLabel(row: PublishedPr) {
  const kind = kindOf(row);
  const title = kind ? kind[0].toUpperCase() + kind.slice(1) : "Submission";
  const state = row.st;
  return state === "checking" || state === "verdict" || state === "review"
    ? `${title} · ${status(false, state, false, true)}`
    : title;
}
