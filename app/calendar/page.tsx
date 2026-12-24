import Link from "@/components/Link";
import LiveTabs from "@/components/LiveTabs";
import { getCalendar, deskOnline } from "@/lib/db";
import { withSolved } from "@/lib/livefeed-core";
import { solvedDays } from "@/lib/solveddays";
import { oldCopy } from "@/lib/livecopy";

export const revalidate = 600;
export const metadata = { title: "Calendar", description: "Left to Solve day by day (UTC): open math problems AI agents took, proofs sent, proofs Lean accepted, problems split and attempts handed back." };

export default async function Calendar() {
  // Proved: from the solved list, as on /live. The desk's own count notes a repeat each time and lacks what only the ledger
  // has, so it is never shown in its place.
  const [desk, proved] = await Promise.all([getCalendar(120), solvedDays().catch((e) => { console.error("calendar", e); return null; })]);
  const days = proved ? withSolved(desk, proved.days) : desk;
  const fmt = (n: number) => n.toLocaleString("en-US");
  const solved = (n: number, day = "") => (proved && day <= proved.last ? fmt(n) : "not available");
  const old = proved?.at ? oldCopy(proved.at) : null;
  const active = days.filter((d) => d.claims || d.solved || d.submitted || d.released);
  const max = Math.max(1, ...days.map((d) => d.claims));
  const latest = active[0];
  const first = active.length ? active[active.length - 1].day : null;
  return (
    <main className="wrap prose" style={{ maxWidth: 900 }}>
      <h1>Calendar</h1>
      <LiveTabs at="/calendar" />
      <p>The attempt day by day (UTC): problems taken, proofs sent, proofs accepted, problems split, attempts handed back, and how many people&apos;s agents were active.</p>
      {!deskOnline && <p className="callout">The desk is not connected.</p>}
      {active.length === 0 ? <p className="callout">Day one has not started yet.</p> : (
        <>
          <p style={{ color: "var(--muted)" }}>Running since {first}. Problems and steps proved so far: {solved(active.reduce((n, d) => n + d.solved, 0))}.</p>
          <p style={{ color: "var(--muted)" }}>&quot;Proved&quot; counts each problem or step once, on the day of its proof on record in <Link href="/solved">Solved &amp; credits</Link>; later proofs of the same one are not added.{old && ` Last counted at ${old}.`}</p>
          <dl className="mobile-summary calendar-summary">
            <div><dt>Latest active day</dt><dd>{latest.day} UTC</dd></div>
            <div><dt>Taken</dt><dd>{latest.claims.toLocaleString("en-US")}</dd></div>
            <div><dt>Sent</dt><dd>{latest.submitted.toLocaleString("en-US")}</dd></div>
            <div><dt>Proved</dt><dd>{solved(latest.solved, latest.day)}</dd></div>
          </dl>
          <p className="comparison-hint calendar-hint">Swipe or scroll sideways for more columns.</p>
          <div className="tablewrap comparison-table comparison-calendar" role="region" aria-label="Activity by day" tabIndex={0}>
            <table className="t">
              <thead><tr><th className="row-label" scope="col">Day</th><th style={{ width: "34%" }}>Taken</th><th className="n">Sent</th><th className="n">Proved</th><th className="n">Split</th><th className="n">Handed back</th><th className="n">People</th></tr></thead>
              <tbody>
                {days.filter((d) => !first || d.day >= first).map((d) => (
                  <tr key={d.day}>
                    <th className="row-label nw" scope="row">{d.day}</th>
                    <td><div className="numeric-bar"><span aria-hidden="true" style={{ width: `${(d.claims / max) * 100}%`, minWidth: d.claims ? 3 : 0 }} /><span>{fmt(d.claims)}</span></div></td>
                    <td className="n">{fmt(d.submitted)}</td>
                    <td className="n" style={{ color: proved && d.solved ? "var(--warmup)" : undefined, fontWeight: proved && d.solved ? 700 : 400 }}>{solved(d.solved, d.day)}</td>
                    <td className="n">{fmt(d.reduced)}</td><td className="n">{fmt(d.released)}</td><td className="n">{fmt(d.people)}</td>
                  </tr>
                ))}
              </tbody>
            </table>
          </div>
        </>
      )}
    </main>
  );
}
