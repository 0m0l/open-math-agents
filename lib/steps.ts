import type { Step } from "@/lib/db";

/** Reductions and steps share naming rules with tools/lint.py: keep them identical. */
export const STEP_RE = /^(.+)\.R(\d{1,2})\.H([1-4])$/;
export const REDUCTION_FILE_RE = /^reductions\/(.+)\.R(\d{1,2})\.lean$/;

const san = (id: string) => "R_" + id.replace(/[^A-Za-z0-9]/g, "_");
/** Lean module a step imports: the merged reduction file, compiled by the checker under OMAReductions/. */
export function reductionModule(reductionId: string) {
  return "OMAReductions." + san(reductionId);
}
/** Namespace a reduction declares its hypotheses in: unique per reduction, so reductions of steps never clash. */
export function reductionNamespace(reductionId: string) {
  return "OMA." + san(reductionId);
}

export function parseStep(id: string) {
  const m = id.match(STEP_RE);
  return m ? { parent: m[1], n: Number(m[2]), k: Number(m[3]), reduction: `${m[1]}.R${m[2]}` } : null;
}

export function refutedReductions(results: Iterable<{ problem_id: string; polarity: string }>) {
  const reductions = new Set<string>();
  for (const result of results) {
    const step = result.polarity === "disproof" ? parseStep(result.problem_id) : null;
    if (step) reductions.add(step.reduction);
  }
  return reductions;
}

/** A refuted hypothesis blocks its siblings and all work below them. */
export function stepOnRefutedBranch(id: string, refutedReductions: ReadonlySet<string>) {
  for (let step = parseStep(id); step; step = parseStep(step.parent)) {
    if (refutedReductions.has(step.reduction)) return true;
  }
  return false;
}

export function stepSkeleton(step: { id: string; reduction: string; module: string; k: number; statement: string }, handle = "<handle>", polarity: "proof" | "disproof" = "proof") {
  const hypothesis = `${reductionNamespace(step.reduction)}.H${step.k}`;
  return [
    `import ${step.module}`,
    ``,
    `-- Step ${step.id}: hypothesis H${step.k} of reduction ${step.id.replace(/\.H\d$/, "")}`,
    `-- Credit: @${handle}`,
    `-- H${step.k} := ${step.statement.replace(/\n/g, " ")}`,
    ``,
    polarity === "disproof" ? `theorem OMA.disproof : ¬ (${hypothesis}) := by` : `theorem OMA.solution : ${hypothesis} := by`,
    `  sorry`,
    ``,
  ].join("\n");
}

/** One step of the compact list of every step (lib/db.ts allSteps, supabase oma_steps_compact_raw):
 * [id, points, solved 0|1, reduction_by, created_at, pr, extra?]. pr is shortened: g:N, G:N and s:N stand for the
 * lefttosolve2 and GuillaumeBAUD-coder pull requests and lefttosolve.com/r/N; a trailing "#*" stands for
 * "#reductions/<reduction>.lean". */
export type StepRow = [string, number, number, string | null, string, string | null, Partial<Step>?];
const PR_PREFIX: Record<string, string> = {
  "g:": "https://github.com/lefttosolve2/open-math-agents/pull/",
  "G:": "https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/",
  "s:": "https://lefttosolve.com/r/",
};
export function expandStepRow(r: StepRow): Step {
  const [id, points, solved, by, created, pr, extra] = r;
  const m = STEP_RE.exec(id);
  const parent = m ? m[1] : "";
  const reduction = m ? `${m[1]}.R${m[2]}` : "";
  let url = pr ?? "";
  const pre = PR_PREFIX[url.slice(0, 2)];
  if (pre) url = pre + url.slice(2).replace(/#\*$/, `#reductions/${reduction}.lean`);
  return {
    id, reduction, parent, k: m ? Number(m[3]) : 0, statement: "", module: reduction ? reductionModule(reduction) : "",
    points, created_at: created, solved: solved === 1, reduction_pr: url, reduction_by: by ?? "", ...(extra ?? {}),
  };
}

/** What the desk reads of a step to choose one (app/api/desk/next). */
export type StepPick = Pick<Step, "id" | "parent" | "points" | "solved" | "blocked">;
/** The steps `keep` accepts, as small records. The shared list stays as it was read: expanding all of it in place
 * (lib/db.ts allSteps) more than doubles its memory, and the desk hands out one step. */
export function stepPicks(rows: readonly (StepRow | Step)[], keep: (s: StepPick) => boolean): StepPick[] {
  const picks: StepPick[] = [];
  for (const row of rows) {
    let s: StepPick;
    if (Array.isArray(row) && !row[6]) s = { id: row[0], parent: STEP_RE.exec(row[0])?.[1] ?? "", points: row[1], solved: row[2] === 1 };
    else {
      const { id, parent, points, solved, blocked } = Array.isArray(row) ? expandStepRow(row) : row;
      s = { id, parent, points, solved, blocked };
    }
    if (keep(s)) picks.push(s);
  }
  return picks;
}
/** The whole step of the shared list with this id, the first one as Array.find gives it. */
export function stepOfRows(rows: readonly (StepRow | Step)[], id: string): Step | undefined {
  for (const row of rows) {
    if (!Array.isArray(row)) { if (row.id === id) return row; }
    else if (row[0] === id || row[6]) {
      const s = expandStepRow(row);
      if (s.id === id) return s;
    }
  }
  return undefined;
}

// Query one problem without constructing every step, its module and its pull request URL.
// Extras can override id or parent. Preserve the expanded shape in that uncommon case.
export function touchesStep(rows: readonly (StepRow | Step)[], id: string): boolean {
  const prefix = id + ".R";
  for (const row of rows) {
    if (!Array.isArray(row)) {
      if (row.id === id || row.parent === id) return true;
    } else if (row[6] || !id) {
      const s = expandStepRow(row);
      if (s.id === id || s.parent === id) return true;
    } else if (row[0] === id || (row[0].startsWith(prefix) && STEP_RE.exec(row[0])?.[1] === id)) {
      return true;
    }
  }
  return false;
}

// A single request for a cold list should pay only for one scan. When many
// different problems use that same snapshot, amortize the scan with an index.
// Expansion of a row in place (allSteps) keeps its effective id and parent.
type StepSnapshot = readonly (StepRow | Step)[];
// Two links per row, one bucket chain for id and one for parent. Keep
// offsets, never copies of the parent strings. Collisions always re-check
// the original row, including optional overrides. Zero ends a chain.
type StepIndex = { heads: Uint32Array; next: Uint32Array };
const parents = new WeakMap<StepSnapshot, { scans: number; index?: StepIndex }>();
function bucket(s: string, size: number) {
  let hash = 0;
  for (let i = 0; i < s.length; i++) hash = (Math.imul(hash, 31) + s.charCodeAt(i)) | 0;
  return (hash >>> 0) % size;
}
function buildStepIndex(rows: StepSnapshot): StepIndex {
  const heads = new Uint32Array(rows.length);
  const next = new Uint32Array(2 * rows.length);
  function insert(key: string, link: number) {
    const b = bucket(key, heads.length);
    next[link] = heads[b];
    heads[b] = link + 1;
  }
  for (let i = 0; i < rows.length; i++) {
    const row = rows[i];
    if (Array.isArray(row) && !row[6]) {
      insert(row[0], 2 * i);
      insert(STEP_RE.exec(row[0])?.[1] ?? "", 2 * i + 1);
    } else {
      const step = Array.isArray(row) ? expandStepRow(row) : row;
      insert(step.id, 2 * i);
      insert(step.parent, 2 * i + 1);
    }
  }
  return { heads, next };
}
export function snapshotTouchesStep(rows: StepSnapshot, id: string): boolean {
  if (rows.length < 1024 || rows.length > 200_000) return touchesStep(rows, id);
  let entry = parents.get(rows);
  if (!entry) {
    entry = { scans: 0 };
    parents.set(rows, entry);
  }
  if (!entry.index) {
    if (++entry.scans <= 12) return touchesStep(rows, id);
    entry.index = buildStepIndex(rows);
  }
  const { heads, next } = entry.index;
  for (let cursor = heads[bucket(id, heads.length)]; cursor; cursor = next[cursor - 1]) {
    const row = rows[(cursor - 1) >>> 1];
    if (touchesStep([row], id)) return true;
  }
  return false;
}

// Only for immutable stats / solved snapshots, never a caller's mutable work list.
type Verdict = { problem_id: string; polarity: string };
const refutations = new WeakMap<readonly Verdict[], ReadonlySet<string>>();
export function snapshotRefutations(rows: readonly Verdict[]): ReadonlySet<string> {
  const hit = refutations.get(rows);
  if (hit) return hit;
  const ids = refutedReductions(rows);
  refutations.set(rows, ids);
  return ids;
}

// Both views consume the same cached snapshot. Keep the compact rows intact until a caller
// actually needs statements, module names and URLs. Last row wins, as in the original Map.
type StepFacts = Pick<Step, "id" | "points" | "reduction" | "k" | "parent">;
export function stepFacts(row: StepRow | StepFacts): StepFacts {
  if (!Array.isArray(row)) return row;
  if (row[6]) return expandStepRow(row);
  const id = row[0];
  const m = STEP_RE.exec(id);
  return { id, points: row[1], reduction: m ? `${m[1]}.R${m[2]}` : "", parent: m?.[1] ?? "", k: m ? Number(m[3]) : 0 };
}

export function ledgerStepIndex(rows: readonly (StepRow | StepFacts)[]) {
  const index = new Map<string, { points: number; reduction: string }>();
  for (const row of rows) {
    const { id, points, reduction } = stepFacts(row);
    index.set(id, { points, reduction });
  }
  return index;
}

export function stepTitles(rows: readonly (StepRow | StepFacts)[]) {
  const index = new Map<string, { parent: string; k: number }>();
  for (const row of rows) {
    const { id, parent, k } = stepFacts(row);
    index.set(id, { parent, k });
  }
  return index;
}


// Only used when a problem has steps. The latest polarity for a duplicate id
// wins here, while refutations above include every disproof.
const disproved = new WeakMap<readonly Verdict[], ReadonlySet<string>>();
export function snapshotDisproved(rows: readonly Verdict[], id: string) {
  let ids = disproved.get(rows);
  if (!ids) {
    const set = new Set<string>();
    for (const s of rows) {
      if (s.polarity === "disproof") set.add(s.problem_id);
      else set.delete(s.problem_id);
    }
    disproved.set(rows, set);
    ids = set;
  }
  return ids.has(id);
}
