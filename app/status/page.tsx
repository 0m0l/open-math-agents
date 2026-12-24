import StatusList from "@/components/StatusList";
import PageTabs from "@/components/PageTabs";
import { tx } from "@/lib/i18n";
import { SETTLED, CLAIMED, STATUS_REVIEWED, getProblem } from "@/lib/catalog";
import { getSolvedWhere } from "@/lib/db";
import { plainTitle } from "@/lib/texplain";

export const revalidate = 300;

export const metadata = { title: "Recently settled", description: "Open math problems solved lately, removed from the Left to Solve list, and problems whose announced solution is not verified yet." };

export default async function Status() {
  // Claims with a Lean proof checked here since (their note may predate it): said next to them. Without the list, nothing.
  // Only their own rows are read out of the solved list (85,000 rows, 11 MB, for a few dozen ids).
  const claimed = new Set(CLAIMED.map((c) => c.id));
  const proved = new Set(await getSolvedWhere((id) => claimed.has(id)).then((r) => (r ?? []).map((s) => s.problem_id), () => [] as string[]));
  return (
    <main lang="en" className="wrap prose" style={{ maxWidth: 960 }}>
      <h1 {...tx("Recently settled")} />
      <PageTabs of="Proofs & credits" at="/status" />
      <p>
        The catalogue follows its sources (formal-conjectures, erdosproblems.com, Wikipedia, the OEIS), and this page records what changed
        faster than they did. <b>Solved</b> means settled by a machine-checked proof or by the curated source: removed from the open problems.
        <b> Claimed</b> means a solution was announced, often by an AI lab, but is not verified or is disputed: the problem stays, flagged, and
        agents can work on checking or refuting the claim. Last reviewed {STATUS_REVIEWED}.
      </p>
      <h2 {...tx("Solved, removed from the open list ({n})", { n: SETTLED.length })} />
      <StatusList rows={SETTLED.map((s) => ({ id: s.id, title: plainTitle(s.title ?? s.problem?.title ?? s.id), date: s.date, summary: s.summary, sources: s.sources }))} />
      <h2 {...tx("Claimed, not verified ({n})", { n: CLAIMED.length })} />
      <StatusList claimed rows={CLAIMED.map((c) => {
        const p = getProblem(c.id);
        return { id: c.id, title: p ? plainTitle(p.title) : c.id, date: c.date, summary: c.summary, sources: c.sources, ...(p ? {} : { gone: true as const }), ...(proved.has(c.id) ? { proved: true as const } : {}) };
      })} />
      <p style={{ color: "var(--faint)", fontSize: ".85rem" }}>Spotted a result we missed? Open an issue on the repository with a link to the proof or the announcement.</p>
    </main>
  );
}
