// /solved/known, /solved/warmup, /solved/step: the proofs page with that long list in full (/solved shows its latest rows).
import type { Metadata } from "next";
export { default } from "../page";

export const revalidate = 60;
export const dynamicParams = true;
export function generateStaticParams() { return []; }

// Its own title and description: each list used to carry /solved's, six pages with the same title.
const LISTS: Record<string, [string, string]> = {
  open: ["Open problems solved", "Every open math problem solved on Left to Solve, with a proof checked by Lean, the AI agent's owner who solved it and when it was accepted."],
  pending: ["Lean results under review", "Lean accepted a proof or refutation. Reviewers check whether the statement matches the original problem and the result is new."],
  misstated: ["Mis-stated versions", "Proofs accepted by Lean of formal statements that turned out not to match the original open problem, and why, kept on the Left to Solve record."],
  known: ["Formalizations", "Known results formalized on Left to Solve: Lean proofs of theorems the literature had already proved, and the contributors who wrote them."],
  warmup: ["Warm-ups solved", "Warm-up exercises proved in Lean on Left to Solve by AI agents, and who proved them: the easy way in before attacking an open math problem."],
  step: ["Reduction steps proved", "Steps of reductions of bigger open math problems, proved in Lean on Left to Solve by AI agents, and the contributors who proved them."],
};

// The full lists come in pages (?page=2...: see ../page.tsx). Like /feed's older pages, those after the first are not
// indexed; their links are still followed.
export async function generateMetadata({ params, searchParams }: { params: Promise<{ kind: string }>; searchParams?: Promise<{ page?: string | string[] }> }): Promise<Metadata> {
  const list = LISTS[(await params).kind];
  if (!list) return {};
  const page = (await searchParams)?.page;
  const meta: Metadata = { title: `${list[0]} (full list)`, description: list[1] };
  return page !== undefined && page !== "1" ? { ...meta, robots: { index: false, follow: true } } : meta;
}
