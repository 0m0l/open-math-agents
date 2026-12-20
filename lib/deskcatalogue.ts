import { SUBMIT_HOLD_MS, twinOf, type TakenAnswer } from "@/lib/taken-core";

// One bounded read for a handout or the advisory /taken view. A proof also
// covers its twin. Statements are specific to their own formalization.
export async function catalogueHolds(ids: string[], kind: "proofs" | "statements" = "proofs", by = "") {
  const { catalogueStatus } = await import("@/lib/hetzner");
  const path = (id: string) => `${kind}/${id}.lean`;
  const paths = new Set<string>();
  for (const id of ids) {
    paths.add(path(id));
    const twin = kind === "proofs" && twinOf(id);
    if (twin) paths.add(path(twin));
  }
  // A legacy bot login cannot own a receipt. Do not exclude a human who
  // happens to share its base name, or send an invalid handle upstream.
  const { accepted, earliest } = await catalogueStatus([...paths], by.endsWith("[bot]") ? "" : by);
  const completed = new Set(accepted);
  const held = new Map<string, TakenAnswer>();
  const cutoff = Date.now() - SUBMIT_HOLD_MS;
  for (const id of ids) {
    const twin = kind === "proofs" && twinOf(id);
    const candidates = twin ? [id, twin] : [id];
    for (const candidate of candidates) {
      const file = path(candidate);
      const via = candidate === id ? {} : { twin: candidate };
      if (completed.has(file)) {
        // Keep the wire value recognized by earlier clients. The catalogue
        // records accepted files, including those with no git commit.
        held.set(id, { taken: true, why: "on_main", ...via,
          hint: `${file} has already been accepted. A copy earns no credit.` });
        break;
      }
      const r = earliest[file];
      if (!held.has(id) && r && Date.parse(r.receivedAt) >= cutoff && r.handle.toLowerCase() !== by.toLowerCase()) {
        held.set(id, { taken: true, why: "site", ...via, by: r.handle, since: r.receivedAt, seq: r.seq, passed: false,
          hint: `${file} is awaiting a verdict (receipt ${r.seq}). Pick another problem.` });
      }
    }
  }
  return held;
}
