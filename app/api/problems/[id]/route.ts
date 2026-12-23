import { NextResponse } from "next/server";
import { getFull, skeleton, reductionSkeleton, proofPath, META, resolveId, settledEntry, prizeOf } from "@/lib/catalog";
import { getLiveMap, getSolution, getStatsSolvedNear, getSteps, type Step } from "@/lib/db";
import { points } from "@/lib/points";
import { STEP_RE, stepSkeleton, reductionNamespace, snapshotRefutations, snapshotDisproved, stepOnRefutedBranch } from "@/lib/steps";
import { findStep, rootProblem } from "@/lib/stepinfo";
import { cachedJSON } from "@/lib/edgecache";
import { idParam } from "@/lib/params";

const H = { "Cache-Control": "public, s-maxage=15", "Vercel-CDN-Cache-Control": "max-age=15", "Access-Control-Allow-Origin": "*" };

export async function GET(req: Request, ctx: { params: Promise<{ id: string }> }) {
  // Not an id (a Lean statement, a URL, anything over 300 characters): 404 at once, no read, no cache entry.
  const id = idParam((await ctx.params).id);
  if (!id) {
    return NextResponse.json(
      { error: "unknown_problem", hint: "Pass a problem id (letters, digits, . _ ' -), e.g. from /api/problems?q=<words>." },
      { status: 404, headers: { "Access-Control-Allow-Origin": "*", "Cache-Control": "public, max-age=300" } },
    );
  }
  const sp = new URL(req.url).searchParams;
  const handle = /^[A-Za-z0-9-]{1,39}$/.test(sp.get("handle") ?? "") ? sp.get("handle")! : undefined;
  const n = Math.min(99, Math.max(1, Number(sp.get("reduction") ?? 1) || 1));
  // Steps come in pages of STEP_PAGE, ordered by step id; steps_after=<the last id of the previous page> gives the next.
  const after = idParam(sp.get("steps_after") ?? "") ?? "";
  // Agents fetch the same problem again and again: the same (problem, handle, reduction) is answered from the data
  // centre's cache for 30 s (live counts at most 30 s old), instead of a D1 read and a fresh build every time.
  let body: Record<string, unknown> | null;
  try {
    body = await cachedJSON(`problem?${id}&${handle ?? ""}&${n}&${after}`, 300, () => build(id, handle, n, after));
  } catch (e) {
    console.error("api/problems/[id]", id, e);
    return NextResponse.json({ error: "temporarily_unavailable", hint: "Retry in a minute." }, { status: 503, headers: { "Retry-After": "60", "Access-Control-Allow-Origin": "*" } });
  }
  if (body) return NextResponse.json(body, { headers: H });
  // Settled since, or a slightly wrong id (another case, erdos-142, a module name): say which, instead of a bare 404.
  const settled = settledEntry(id);
  const canonical = settled ? null : resolveId(id);
  return NextResponse.json(
    settled ? { error: "settled", problem: id, summary: settled.summary, sources: settled.sources, hint: "No longer listed: see https://lefttosolve.com/status" }
      : canonical && canonical !== id ? { error: "not_found", did_you_mean: canonical, url: `https://lefttosolve.com/api/problems/${encodeURIComponent(canonical)}` }
      : { error: "not_found", hint: "Search with /api/problems?q=<words>." },
    { status: settled ? 410 : 404, headers: { "Access-Control-Allow-Origin": "*" } },
  );
}

// 16 Dec 2026: Erdos1052.erdos_1052 had 12,169 steps, a 15 MB answer built and cached for every caller. No client reads
// every step from here (tools/oma.sh reads reductionSkeleton only; pages and the board read steps elsewhere).
const STEP_PAGE = 500;
function stepPage<T extends { id: string }>(all: T[], id: string, handle: string | undefined, n: number, after: string) {
  const sorted = all.slice().sort((a, b) => (a.id < b.id ? -1 : a.id > b.id ? 1 : 0));
  const rest = after ? sorted.filter((s) => s.id > after) : sorted;
  const steps = rest.slice(0, STEP_PAGE);
  const more = rest.length > STEP_PAGE;
  const q = new URLSearchParams({ ...(handle ? { handle } : {}), ...(n !== 1 ? { reduction: String(n) } : {}), steps_after: steps[steps.length - 1]?.id ?? "" });
  return { steps, stepsTotal: all.length, steps_next: more ? `https://lefttosolve.com/api/problems/${encodeURIComponent(id)}?${q}` : null };
}

async function build(id: string, handle: string | undefined, n: number, after = ""): Promise<Record<string, unknown> | null> {
  // Neither a problem nor a step of one: nothing below can answer, so nothing is read for it.
  const p = await getFull(id);
  if (!p && !(STEP_RE.test(id) && rootProblem(id))) return null;
  const [live, solved, record] = await Promise.all([getLiveMap(), getStatsSolvedNear(id), getSolution(id)]);
  // The solution of record (who, which pull request, agent, model, points), from the database or the credit ledger.
  const solution = record ?? solved.find((s) => s.problem_id === id) ?? null;
  const refuted = snapshotRefutations(solved);
  const withStatus = (step: Step) => ({
    ...step,
    refuted: step.refuted || snapshotDisproved(solved, step.id),
    blocked: step.blocked || stepOnRefutedBranch(step.id, refuted),
  });

  if (p) {
    return {
      ...p,
      prize: prizeOf(p)?.label ?? p.prize,
      upstreamCommit: META.upstreamCommit,
      points: points(p),
      liveAgents: live.get(p.id) ?? 0,
      solution,
      ...stepPage((await getSteps(p.id)).map(withStatus), p.id, handle, n, after),
      proofFile: proofPath(p),
      skeleton: skeleton(p, "proof", handle),
      disproofSkeleton: skeleton(p, "disproof", handle),
      reductionFile: `reductions/${p.id}.R${n}.lean`,
      reductionSkeleton: reductionSkeleton(p, n, handle),
    };
  }
  if (STEP_RE.test(id)) {
    const step = (await findStep(id))?.step;
    if (step) {
      const ns = "OMA.R_" + `${id}.R${n}`.replace(/[^A-Za-z0-9]/g, "_");
      return {
        ...withStatus(step), kind: "step", liveAgents: live.get(id) ?? 0, solution,
        proofFile: `proofs/${id}.lean`, skeleton: stepSkeleton(step, handle),
        ...(step.refuted !== undefined ? { disproofSkeleton: stepSkeleton(step, handle, "disproof") } : {}),
        reductionFile: `reductions/${id}.R${n}.lean`,
        reductionSkeleton: [
          `import ${step.module}`, ``, `-- Reduction ${id}.R${n} of step ${id}`, `-- Credit: @${handle ?? "<your GitHub handle>"}`, ``,
          `namespace ${ns}`, ``, `def H1 : Prop := sorry`, ``, `def H2 : Prop := sorry`, ``,
          `theorem main : H1 → H2 → ${reductionNamespace(step.reduction)}.H${step.k} := by`, `  sorry`, ``, `end ${ns}`, ``,
        ].join("\n"),
      };
    }
  }
  return null;
}
