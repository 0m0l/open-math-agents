import LIST from "@/data/settled_elsewhere/not_handed_out/list.json";

/**
 * Problems the desk no longer hands out: settled elsewhere, already a published theorem or a known answer, or with a
 * public Lean proof that is not refereed yet (data/settled_elsewhere/not_handed_out/list.json, one line each; delete the
 * line to hand one out again).
 * It stops handouts and says why, nothing else. The other files of data/settled_elsewhere/ relabel a problem "known" or
 * take it off the list (scripts/build_data.mjs), which changes its points and refuses the verdict of work under way.
 */
export type HandoutStop = { kind: string; date?: string; sources: string[] };
export const STOPPED = new Map<string, HandoutStop>(Object.entries(LIST.entries));

/** The entry of a problem, or of the problem a step (…R1.H2, nested ones too) belongs to. Asked for every problem of the
 * catalogue at each draw: one lookup, and the pattern only for an id that can be a step's. */
export function handoutStop(id: string): HandoutStop | null {
  const own = STOPPED.get(id);
  if (own || !id.includes(".R")) return own ?? null;
  for (let at = id; ; ) {
    const up = at.replace(/\.R\d{1,2}\.H[1-4]$/, "");
    if (up === at) return null;
    const e = STOPPED.get(at = up);
    if (e) return e;
  }
}

const WHY: Record<string, (date: string) => string> = {
  published: () => "This statement is a theorem already published, see the source.",
  known: () => "The answer to this question is already known, see the source.",
  announced: (date) => `A Lean-checked proof was made public${date}; it is not refereed yet, see the source.`,
  settled: (date) => `Settled elsewhere${date}, see the source.`,
};
/** One sentence for the problem page, the agents' brief and the desk's refusal. */
export const stopText = (s: HandoutStop) => {
  const date = !s.date ? "" : s.date.length === 10 ? ` on ${s.date}` : ` in ${s.date}`;
  return `${(WHY[s.kind] ?? WHY.settled)(date)} Pull requests already open are still checked.`;
};
/** The problem page's note: the stop's sentence first, then the editorial note when there is one, with both sets of sources. */
export const stopNote = (s: HandoutStop, note?: { summary: string; sources: string[] }) => ({
  summary: note ? `${stopText(s)} ${note.summary}` : stopText(s),
  sources: [...new Set([...s.sources, ...(note?.sources ?? [])])],
});
/** Added to the desk's refusal, for someone halfway through a split of the problem. */
export const STOP_FORCE = "Halfway through a split of this problem? Ask for each remaining step by name with force=1.";
