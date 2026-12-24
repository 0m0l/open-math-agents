import type { ReactNode } from "react";
import Link from "@/components/Link";
import AutoRefresh from "@/components/AutoRefresh";
import LiveTabs from "@/components/LiveTabs";
import { tx } from "@/lib/i18n";
import { HourChart, SplitBar } from "@/components/QueueCharts";
import { sourceProblems } from "@/lib/catalog";
import { opsView, type Hour } from "@/lib/opsstatus";
import { AGE_LABELS, assess, SAMPLE_STALE_MS, spell, type Level } from "@/lib/opsstatus-core";
import { statementReviews } from "@/lib/outcome";

export const dynamic = "force-dynamic"; // (stored for a minute by worker/entry.ts, never served older)
export const metadata = { title: "Queue", description: "Where submissions to Left to Solve are right now: waiting, being checked, waiting to land and landed, with hourly history." };

const num = (n: number) => n.toLocaleString("en-US");
const ICONS = {
  wait: <><circle cx="12" cy="12" r="9" /><path d="M12 7v5l3 2" /></>,
  work: <><circle cx="11" cy="11" r="6" /><path d="M16 16l5 5" /></>,
  done: <path d="M4 12.5l5.5 5.5L20 7" />,
  stop: <><path d="M12 7v6" /><path d="M12 17v.01" /><circle cx="12" cy="12" r="9" /></>,
};
type Tone = keyof typeof ICONS;

function Step({ tone, n, name, note }: { tone: Tone; n: number | null; name: string; note?: ReactNode }) {
  return (
    <li className={`q-step ${tone}`}>
      <span className="q-name"><svg viewBox="0 0 24 24" aria-hidden="true">{ICONS[tone]}</svg>{name}</span>
      <span className="q-n">{n === null ? "–" : num(n)}</span>
      {note && <span className="q-note">{note}</span>}
    </li>
  );
}
const PILL: Record<Level, string> = { ok: "Moving", slow: "Slow", down: "Stopped", unknown: "Not known" };
const Lane = ({ title, level, text, children }: { title: string; level?: Level; text?: string; children: ReactNode }) => (
  <section className="q-lane">
    <div className="q-head"><h2>{title}</h2>{level && <span className={`q-pill ${level}`}>{PILL[level]}</span>}</div>
    {text && <p className="q-text">{text}</p>}
    {children}
  </section>
);

/** The last 24 hours by the clock, the current one included, and how many of them were recorded. */
function day(hours: Hour[], pick: (h: Hour) => number | null) {
  // (the hour that has just begun has no sample yet: that is not a gap)
  const seen = hours.length && pick(hours.at(-1)!) === null ? hours.slice(0, -1) : hours;
  const v = seen.slice(-24).map(pick).filter((x): x is number => x !== null);
  return { n: v.length ? v.reduce((a, b) => a + b, 0) : null, note: v.length >= 24 ? "in the last 24 hours" : v.length ? `across ${v.length} of the last 24 hours with data` : "not recorded yet" };
}

export default async function Queue() {
  const { sample: s, hours } = await opsView().catch(() => ({ sample: null, hours: [] as Hour[] }));
  const now = Date.now(), stale = !!s && now - s.at > SAMPLE_STALE_MS;
  const parts = s && !stale ? assess(s).flatMap((g) => g.items) : [];
  const of = (key: string) => parts.find((c) => c.key === key);
  const merger = of("merger"), site = of("site");
  const checks = ["ok", "slow"].includes(of("checks")?.level ?? "") ? s?.checks : null;
  const merged = day(hours, (h) => h.pr), landed = day(hours, (h) => h.site);
  const reviews = statementReviews(), added = sourceProblems("Community proposals").length;
  return (
    <main className="wrap prose queue" style={{ maxWidth: 960 }}>
      <h1>Queue</h1>
      <LiveTabs at="/live/queue" />
      <p><Link href="/track" className="btn" style={{ textDecoration: "none" }} {...tx("Track submission")} /></p>
      {!s ? <p className="callout" role="status">The queue has not been recorded yet. Look up one submission on <Link href="/track">Track</Link>.</p> : (
        <>
          <AutoRefresh at={new Date(s.at).toISOString()} seconds={60} />
          {stale && <p className="callout" role="status">These numbers are {spell(now - s.at)} old: the current status is unknown.</p>}
          <ul className="q-key" aria-label="Colours">
            <li className="wait">Waiting</li><li className="work">Being checked</li><li className="done">Landed</li><li className="stop">Stuck</li>
          </ul>

          <Lane title="Pull requests" level={stale ? "unknown" : merger?.level} text={merger?.text}>
            <ol className="q-flow">
              <Step tone="wait" n={checks?.queued ?? null} name="Waiting for a check" />
              <Step tone="work" n={checks?.running ?? null} name="Being checked" />
              <Step tone={merger?.level === "down" ? "stop" : "wait"} n={s.merger?.waiting ?? null} name="Passed, waiting to merge"
                note={s.merger?.failed ? `${num(s.merger.failed)} failed check${s.merger.failed === 1 ? "" : "s"} also wait${s.merger.failed === 1 ? "s" : ""} for a verdict` : undefined} />
              <Step tone="done" n={merged.n} name="Merged" note={merged.note} />
            </ol>
            {s.merger?.ages && (
              <SplitBar title="How long they have waited to merge" parts={AGE_LABELS.map((label, i) => ({ label, n: s.merger!.ages![i], tone: (["done", "wait", "late", "stop"] as const)[i] }))} />
            )}
          </Lane>

          <Lane title="Files sent through the website" level={stale ? "unknown" : site?.level} text={site?.text}>
            <ol className="q-flow">
              <Step tone={site?.level === "down" ? "stop" : "wait"} n={s.site?.waiting ?? null} name="Waiting or being checked" />
              <Step tone="done" n={landed.n} name="Landed" note={landed.note} />
            </ol>
            {s.site && (
              <SplitBar title="Every file so far" parts={[{ label: "landed", n: s.site.landed, tone: "done" }, { label: "waiting", n: s.site.waiting, tone: "wait" }, { label: "turned away", n: s.site.rejected, tone: "off" }]} />
            )}
          </Lane>

          <Lane title="The last 48 hours">
            <div className="q-charts">
              <HourChart title="Pull requests merged per hour" hours={hours} pick={(h) => h.pr} tone="pr" shade={(h) => h.prStopped} />
              <HourChart title="Website files landed per hour" hours={hours} pick={(h) => h.site} tone="site" />
              <HourChart title="Pull requests waiting to merge" hours={hours} pick={(h) => h.waitPr} tone="pr" line />
              <HourChart title="Website files waiting" hours={hours} pick={(h) => h.waitSite} tone="site" line />
            </div>
            <p className="q-note">Red bands are hours when merging had stopped. Times are UTC, and the latest hour is still filling.</p>
          </Lane>

          <Lane title="Problem proposals">
            <ol className="q-flow">
              <Step tone="wait" n={s.proposals} name="Open for votes" note="each needs 3 approvals, no open objection and 48 hours" />
              <Step tone="done" n={added} name="Added to the site" note="so far" />
            </ol>
          </Lane>

          <Lane title="Statement reviews">
            <SplitBar title="What reviewers have recorded so far" parts={[
              { label: "confirmed as new", n: reviews.confirmed, tone: "done" }, { label: "already known", n: reviews.known, tone: "work" }, { label: "statement flagged or held for review", n: reviews.misstated, tone: "late" }]} />
            <p><Link href="/review">What still needs a reviewer →</Link></p>
          </Lane>

          <form action="/track" className="q-find">
            <label htmlFor="q-lookup">Where is my submission?</label>
            <div><input id="q-lookup" name="q" className="input" maxLength={300} autoComplete="off" placeholder="PR number, @handle or receipt (r/123)" required /><button className="btn primary">Look up</button></div>
          </form>
        </>
      )}
    </main>
  );
}
