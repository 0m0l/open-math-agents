// GET /api/pending?view=earliest (app/api/pending/route.ts): which open pull request of the merger's list is the earliest
// one, from another author, still in the running for each submitted file (the filing order of tools/site_batch.sh,
// tools/batch_pr.sh and tools/oma.sh: that one goes first). Pure, no imports, so the rule is tested on its own
// (tests/earliest-pr.test.mjs).

/** The fields of a published pull request row (lib/submissions.ts PublishedPr) that the match reads. */
export type EarliestRow = { pr: number; id: string; by: string; since: string; st?: string; f?: string; kind?: string };
export type Earliest = Record<string, { pr: number; by: string; since: string }>;

/** The folder a pull request of that kind adds its file to (a disproof and a hypothesis step are proofs/ files). */
const KIND_DIR: Record<string, string> = {
  proof: "proofs", disproof: "proofs", step: "proofs", statement: "statements", reduction: "reductions",
};

/**
 * For each path (proofs|reductions|statements/<id>.lean), the earliest (lowest number) open pull request not rejected
 * and not by `by` (case-insensitive) that has that file: matched by its file (f) when the merger publishes one; else by
 * its title, the problem id (case-insensitively), and only in the folder its kind names when the merger publishes a
 * kind. Before the kind was read (#310271, 19 Dec 2026), a statement pull request held the proof of the same problem
 * too: an open statements/<id>.lean pull request, already a duplicate of main, was the "earlier open pull request" of
 * every later proofs/<id>.lean receipt, which the site's claim job then deferred until its week rule rejected it. A row
 * with neither file nor kind (an older merger) matches every folder, as before.
 */
export function earliestOpenPrs(prs: readonly EarliestRow[], paths: readonly string[], by: string): Earliest {
  const me = by.toLowerCase();
  const byPath = new Set<string>(), byId = new Map<string, string[]>();
  for (const x of paths) {
    byPath.add(x);
    const id = x.slice(x.indexOf("/") + 1, -5).toLowerCase();
    byId.set(id, [...(byId.get(id) ?? []), x]);
  }
  const earliest: Earliest = {};
  for (const p of prs) {
    if (p.st === "rejected" || (p.by ?? "").toLowerCase() === me) continue;
    let hits: string[];
    if (typeof p.f === "string") hits = byPath.has(p.f) ? [p.f] : [];
    else {
      hits = byId.get(String(p.id).toLowerCase()) ?? [];
      const dir = typeof p.kind === "string" ? KIND_DIR[p.kind] : undefined;
      if (dir) hits = hits.filter((x) => x.slice(0, x.indexOf("/")) === dir);
    }
    for (const x of hits) {
      const e = earliest[x];
      if (!e || p.pr < e.pr) earliest[x] = { pr: p.pr, by: p.by, since: p.since };
    }
  }
  return earliest;
}
