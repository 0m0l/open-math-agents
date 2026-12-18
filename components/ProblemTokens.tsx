import { publicTokens } from "@/lib/tokenenv";
import type { Credit, SavedReport } from "@/lib/tokenusage";

const fmt = (n: number) => n.toLocaleString("en-US");
export default async function ProblemTokens({ problem, credit }: { problem: string; credit?: Credit }) {
  let r: SavedReport | null = null;
  let unavailable = false;
  if (credit) {
    try { r = await publicTokens().one(problem, credit); } catch { unavailable = true; }
  }
  return <section className="panel problem-tokens">
    <h2>Tokens used</h2>
    {r ? <>
      <strong className="token-total">{fmt(r.input + r.output)}</strong>
      <p>{fmt(r.input)} input · {fmt(r.output)} output</p>
      <p>Reported by @{r.handle} for <b>{r.model}</b>. The token count is self-reported.</p>
    </> : <p>{unavailable ? "Counts temporarily unavailable." : credit
      ? "No token count shared for this solution yet." : "No verified solution yet. Track your attempts locally."}</p>}
    <a href="/live/tokens">Compare models →</a>
    <details><summary>Track this problem</summary>
      <code>tools/oma.sh tokens {problem}</code>
      <p><a href="/live/tokens#report">Record usage and share a total</a></p>
    </details>
  </section>;
}
