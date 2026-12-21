import { siteHolds, SUBMIT_HOLD_MS, twinOf, type TakenAnswer } from "@/lib/taken-core";

function filingOK({ seq, handle, receivedAt }: { seq: number; handle: string; receivedAt: string }) {
  return Number.isSafeInteger(seq) && seq > 0 && typeof handle === "string" &&
    /^[a-z0-9][a-z0-9-]{0,38}$/i.test(handle) && typeof receivedAt === "string" && Number.isFinite(Date.parse(receivedAt));
}

// Shared by every shortlist, redraw and named check of one request. A failed
// read propagates to guarded() (503) or /taken (503, no-store).
export function deskBudget() { return { reads: 0, deadline: 0 }; }

// One bounded read for a handout or the advisory /taken view. A proof also
// covers its twin. Statements are specific to their own formalization.
// An anonymous Desk request ("") sees final results only. Public MCP tools
// have no author filter (null) and must omit pending work from their picks.
export async function catalogueHolds(ids: string[], kind: "proofs" | "statements" = "proofs", by: string | null = null, budget = deskBudget()) {
  if (!budget.deadline) budget.deadline = Date.now() + 1500;
  const left = budget.deadline - Date.now();
  if (left <= 0 || ++budget.reads > 6) throw Error("desk lookup budget");
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    return await Promise.race([
      readHolds(ids, kind, by, left),
      new Promise<never>((_, reject) => { timer = setTimeout(() => reject(Error("desk timeout")), left); }),
    ]);
  } finally { clearTimeout(timer); }
}

async function readHolds(ids: string[], kind: "proofs" | "statements", reader: string | null, timeout: number) {
  const { catalogueStatus } = await import("@/lib/hetzner");
  const path = (id: string) => `${kind}/${id}.lean`;
  const targets = ids.map(id => {
    const twin = kind === "proofs" && twinOf(id);
    return twin ? [id, twin] : [id];
  });
  const paths = [...new Set(targets.flat())].map(path);
  // A legacy bot login cannot own a receipt. Do not exclude a human who
  // happens to share its base name, or send an invalid handle upstream.
  const by = reader ?? "";
  const proof = kind === "proofs";
  const pending = proof && reader !== "";
  const { accepted, earliest, window, deskReady } = await catalogueStatus(paths, by.endsWith("[bot]") ? "" : by, proof, timeout);
  if (deskReady !== true) throw Error("desk catalogue unavailable");
  const rows = proof ? window : earliest;
  if (!Array.isArray(accepted) || !accepted.every(p => typeof p === "string") ||
      !rows || typeof rows !== "object" || Array.isArray(rows) ||
      !(proof ? Object.values(window!).every(group => Array.isArray(group) && group.every(filingOK))
        : Object.values(earliest!).every(filingOK))) throw Error("incomplete catalogue response");
  const capped = pending && Object.keys(window!).length
    ? await (await import("@/lib/pendingprs")).deskSubmissionCaps() : new Set<string>();
  const completed = new Set(accepted);
  const held = new Map<string, TakenAnswer>();
  const now = Date.now();
  for (const candidates of targets) {
    const id = candidates[0];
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
      // Only a published catalogue entry can be final. A pending worker
      // vote never gets the verified legacy accepted/checked treatment.
      const r = proof ? (pending ? window![file]?.find(({ handle, receivedAt }) =>
        siteHolds({ handle, receivedAt }, by, now, capped)) : undefined) : earliest![file];
      if (!held.has(id) && r && (proof || (Date.parse(r.receivedAt) >= now - SUBMIT_HOLD_MS &&
          r.handle.toLowerCase() !== by.toLowerCase()))) {
        held.set(id, { taken: true, why: "site", ...via, by: r.handle, since: r.receivedAt, seq: r.seq, passed: false,
          hint: `${file} is awaiting a verdict (receipt ${r.seq}). Pick another problem.` });
      }
    }
  }
  return held;
}
