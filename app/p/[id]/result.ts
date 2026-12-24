import { outcomeBadge, outcomeOf, outcomeText } from "@/lib/outcome";
import type { Problem } from "@/lib/catalog";
import { N } from "@/lib/i18n";

// An announcement can move a catalogue entry to "known" without verifying the claim.
export function displayKind(p: Pick<Problem, "kind" | "claim"> | undefined) {
  return p?.kind === "known" && p.claim && !p.claim.silent ? "open" : p?.kind;
}

export function pageResult(kind: Problem["kind"] | undefined, id: string, polarity: string) {
  const outcome = outcomeOf(kind, id);
  const label = outcomeBadge(kind, polarity, id);
  const explanation = outcome === "open"
    ? N("Left to Solve counts this result as settling the problem after review of the statement and prior work.")
    : outcomeText(outcome).explain;
  return { outcome, label, explanation };
}
