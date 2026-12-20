import { reductionHypotheses } from "@/lib/auditstatic";
import "server-only";
import { getProblem } from "@/lib/catalog";
import { getSteps, type Step } from "@/lib/db";
import { cachedJSON } from "@/lib/edgecache";
import { points } from "@/lib/points";
import { REPO, REPO_URL, SITE } from "@/lib/site";
import { parseStep, reductionNamespace, reductionModule } from "@/lib/steps";

/**
 * A step of a reduction, found even when the database cannot say: its subtree read (statements included), else the
 * shared list of every step (no statements, kept in KV with long-lived stale copies), else the published reduction
 * itself. The profile database may still be catching up with a newly accepted file.
 * Returns null only when the reduction file is known not to exist or has no such hypothesis.
 */
export type StepFound = { step: Step; subtree: Step[]; source: "db" | "list" | "file" };

type RedFile = { ok: true; src: string; sha256?: string } | { ok: false; missing: boolean };

const MISSING = "reduction_file_missing";

/** Keep published sources for an hour. A cached GitHub response cannot stand in for a verified catalogue entry. */
export async function reductionFile(reductionId: string): Promise<RedFile> {
  try {
    if (process.env.OMA_HETZNER_ORIGIN) {
      const { content, sha256 } = await cachedJSON(`catalogue-reduction?${reductionId}`, 3600, async () => {
        const { catalogueSource } = await import("@/lib/hetzner");
        const source = await catalogueSource(`reductions/${reductionId}.lean`);
        if (source === null) throw new Error(MISSING);
        return source;
      });
      return { ok: true, src: content, sha256 };
    }
    const src = await cachedJSON<string>(`redfile?${reductionId}`, 3600, async () => {
      const res = await fetch(`https://raw.githubusercontent.com/${REPO}/main/reductions/${encodeURIComponent(reductionId)}.lean`, {
        signal: AbortSignal.timeout(4000),
      });
      if (res.status === 404) throw new Error(MISSING);
      if (!res.ok) throw new Error(`github raw ${res.status}`);
      return res.text();
    });
    return { ok: true, src };
  } catch (e) {
    const missing = e instanceof Error && e.message === MISSING;
    if (!missing) console.error("reductionFile", reductionId, e);
    return { ok: false, missing };
  }
}

/** The catalogue problem at the top of a chain of steps (X.R1.H2.R1.H1 → X), if there is one. */
export function rootProblem(id: string) {
  let top = id;
  while (!getProblem(top) && parseStep(top)) top = parseStep(top)!.parent;
  return getProblem(top);
}

/** Points of a target (problem or step), as the verdict route freezes them into a reduction's steps. */
function pointsOf(target: string, list: Step[]): number {
  const p = getProblem(target);
  if (p) return points(p);
  const s = list.find((x) => x.id === target);
  if (s) return s.points;
  const up = parseStep(target);
  return up ? pointsOf(up.parent, list) : 1;
}

// Per shared list: each id's first position and each parent's children (built once per list, not per request: 16 Dec,
// sorting the ~60k steps on every step lookup was a large part of /api/problems/<step>'s CPU).
type StepIndex = { first: Map<string, number>; children: Map<string, number[]> };
const STEP_INDEX = new WeakMap<Step[], StepIndex>();
function stepIndex(all: Step[]): StepIndex {
  let ix = STEP_INDEX.get(all);
  if (!ix || ix.first.size === 0 && all.length) {
    const first = new Map<string, number>(), children = new Map<string, number[]>();
    for (let i = 0; i < all.length; i++) {
      const s = all[i];
      if (!first.has(s.id)) first.set(s.id, i);
      const c = children.get(s.parent);
      if (c) c.push(i);
      else children.set(s.parent, [i]);
    }
    ix = { first, children };
    STEP_INDEX.set(all, ix);
  }
  return ix;
}
/** The step listed under id (first match) and every step below it, shortest id first (ties in list order): the same
 * result as filtering the list sorted by id length, without sorting it. */
export function subtreeOf(all: Step[], id: string): { listed: Step | undefined; tree: Step[] } {
  const { first, children } = stepIndex(all);
  const at = first.get(id);
  const seen = new Set<string>([id]);
  const found: number[] = [];
  for (let q = [id]; q.length; ) {
    const next: string[] = [];
    for (const p of q) for (const i of children.get(p) ?? []) {
      found.push(i);
      if (!seen.has(all[i].id)) { seen.add(all[i].id); next.push(all[i].id); }
    }
    q = next;
  }
  found.sort((a, b) => all[a].id.length - all[b].id.length || a - b);
  return { listed: at === undefined ? undefined : all[at], tree: found.map((i) => all[i]) };
}

export async function findStep(id: string): Promise<StepFound | null> {
  const st = parseStep(id);
  if (!st || !rootProblem(id)) return null;
  const subtree = await getSteps(id);
  const own = subtree.find((s) => s.id === id);
  if (own) return { step: own, subtree, source: "db" };

  // Every step, without statements (one shared read, kept in KV): the subtree below id comes from it too.
  const all = await getSteps();
  const { listed, tree } = subtreeOf(all, id);

  const file = await reductionFile(st.reduction);
  const statement = file.ok ? reductionHypotheses(file.src, reductionNamespace(st.reduction))[st.k - 1] : undefined;
  if (listed) return { step: { ...listed, statement: listed.statement || statement || "" }, subtree: [listed, ...tree], source: "list" };
  if (file.ok && statement === undefined) return null; // the reduction exists but has no such hypothesis
  if (!file.ok && file.missing) return null;
  // On a transient outage link the catalogue lookup. A verified file links straight to its immutable bytes.
  const site = SITE.replace(/\/$/, "");
  const reductionUrl = file.ok && file.sha256 ? `${site}/api/files/${file.sha256}`
    : process.env.OMA_HETZNER_ORIGIN ? `${site}/api/catalogue?path=${encodeURIComponent(`reductions/${st.reduction}.lean`)}`
    : `${REPO_URL}/blob/main/reductions/${encodeURIComponent(st.reduction)}.lean`;
  const step: Step = {
    id, reduction: st.reduction, parent: st.parent, k: st.k, statement: statement ?? "", module: reductionModule(st.reduction),
    points: pointsOf(st.parent, all), created_at: "", solved: false,
    reduction_pr: reductionUrl, reduction_by: "",
  };
  return { step, subtree: [step, ...tree], source: "file" };
}
