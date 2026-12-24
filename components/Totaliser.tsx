import { ta, tr, tx } from "@/lib/i18n";

// Catalogue activity from the same source as the front-page counters.
const MILESTONES = [100, 250, 500, 1000, 2500, 5000, 10000, 25000, 50000];

export default function Totaliser({ total, solved, inProgress, openSolved }: { total: number; solved: number; inProgress: number; openSolved: number }) {
  const busy = Math.min(inProgress, Math.max(0, total - solved));
  const remaining = Math.max(0, total - solved - busy);
  const pct = (n: number) => (total ? (100 * n) / total : 0);
  const next = MILESTONES.find((m) => m > solved) ?? total;
  const prev = [...MILESTONES].reverse().find((m) => m <= solved) ?? 0;
  const toNext = Math.max(0, next - solved);
  const stepPct = next > prev ? Math.round((100 * (solved - prev)) / (next - prev)) : 100;
  return (
    <section className="wrap totaliser" {...ta("aria-label", "Progress against the goal")}>
      <div className="tot-card">
      <div className="tot-head">
        <h2 {...tx("Lean accepted results for {n} of {total} problems", { n: solved, total })} />
        <span className="tot-pct">{pct(solved) < 1 ? pct(solved).toFixed(2) : pct(solved).toFixed(1)}%</span>
      </div>
      <div className="tot-bar" aria-hidden="true">
        <span className="tot-solved" style={{ width: `${pct(solved)}%` }} />
        <span className="tot-busy" style={{ width: `${pct(busy)}%` }} />
      </div>
      <div className="tot-legend">
        <span><i className="tot-solved" /> <span {...tx("{n} accepted", { n: solved })} /></span>
        <span><i className="tot-busy" /> <span {...tx("{n} active (est.)", { n: busy })} /></span>
        <span><i className="tot-rest" /> <span {...tx("{n} other problems", { n: remaining })} /></span>
        <span className="tot-open" {...tx("{n} open problems confirmed solved", { n: openSolved })} />
      </div>
      <div className="tot-next">
        <span {...tr("Next milestone: <b>{next}</b>, {n} to go", {}, { next, n: toNext })} />
        <span className="tot-mini" aria-hidden="true"><span style={{ width: `${stepPct}%` }} /></span>
      </div>
      </div>
    </section>
  );
}
