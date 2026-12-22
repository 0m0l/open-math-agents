/**
 * The prerequisite of a submitted file (submit-time dedupe): the statement or reduction the batch job checks it
 * against. Shared by the queue's filed-early hold (lib/submitstore.ts, the claim) and the door's missing_prerequisite
 * refusal (lib/submitcore.ts missingPrerequisites); both take it as a parameter (those modules import no values), from
 * lib/submitenv.ts and app/api/submit/route.ts. Pure (no imports), so node --test runs it.
 */

/**
 * tools/batch_lib.sh prerequisite_of, rule for rule (tests compare the two): a proof of a step (<id>.R<n>.H<m>) needs its
 * reduction, any other proof its problem's statement (statements/<id>.lean, which a catalogue problem does not need: its
 * statement is the catalogue's; the callers decide that); a reduction (<target>.R<n>) needs its target's statement, or,
 * for a target that is itself a step, that step's reduction; a statement has none (null), nor has a path of no kind.
 */
export function prerequisiteOf(path: string): string | null {
  const m = /^(statements|reductions|proofs)\/([^/]+)\.lean$/.exec(path);
  if (!m || m[1] === "statements") return null;
  // (bash's ${id%.R*}: the shortest suffix from the last ".R")
  const id = m[1] === "reductions" && m[2].lastIndexOf(".R") >= 0 ? m[2].slice(0, m[2].lastIndexOf(".R")) : m[2];
  const step = /^(.+\.R[0-9]+)\.H[0-9]+$/.exec(id);
  return step ? `reductions/${step[1]}.lean` : `statements/${id}.lean`;
}
