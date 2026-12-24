import type { ReactNode } from "react";
import Link from "@/components/Link";
import AutoRefresh from "@/components/AutoRefresh";
import LiveTabs from "@/components/LiveTabs";
import { HourChart, SplitBar } from "@/components/QueueCharts";
import { sourceProblems } from "@/lib/catalog";
import { opsView, type Hour } from "@/lib/opsstatus";
import { AGE_LABELS, assess, SAMPLE_STALE_MS, spell, type Level } from "@/lib/opsstatus-core";
import { statementReviews } from "@/lib/outcome";
import { N, num as count, own, ta, texts, tr, tx } from "@/lib/i18n";

export const dynamic = "force-dynamic"; // (stored for a minute by worker/entry.ts, never served older)
export const metadata = { title: "Queue", description: "Where submissions to Left to Solve are right now: waiting, being checked, waiting to land and landed, with hourly history." };

const ICONS = {
  wait: <><circle cx="12" cy="12" r="9" /><path d="M12 7v5l3 2" /></>,
  work: <><circle cx="11" cy="11" r="6" /><path d="M16 16l5 5" /></>,
  done: <path d="M4 12.5l5.5 5.5L20 7" />,
  stop: <><path d="M12 7v6" /><path d="M12 17v.01" /><circle cx="12" cy="12" r="9" /></>,
};
type Tone = keyof typeof ICONS;

/** What lib/opsstatus-core.ts says of the merger and of the website's files. */
const SAID = [
  N("Its saved state could not be read."), N("It last reported {dur} ago."), N("The list of passed checks could not be read."), N("The queue could not be read."), N("Website submissions are paused."),
  N("No merge since {time} ({dur}). {n} pull request that passed is waiting to merge, {n1} of {n2} slots busy."), N("No merge since {time} ({dur}). {n} pull requests that passed are waiting to merge, {n1} of {n2} slots busy."),
  N("No merge since {time} ({dur}). {n} pull requests that passed are waiting to merge, {n1} of {n2} slots busy. It says it is short of disk space."),
  N("No merge in its recent log. {n} pull request that passed is waiting to merge."), N("No merge in its recent log. {n} pull requests that passed are waiting to merge."),
  N("Last merge {time}. {n} pull request that passed is waiting to merge."), N("Last merge {time}. {n} pull requests that passed are waiting to merge."),
  N("Last merge {time}. {n} pull requests that passed are waiting to merge. It says it is short of disk space."),
  N("No file landed in the last two days. {n} files are waiting."), N("Last landing {time}. {n} files are waiting."),
];
type Note = ReturnType<typeof tx>;
function Step({ tone, n, name, note }: { tone: Tone; n: number | null; name: string; note?: Note }) {
  return (
    <li className={`q-step ${tone}`}>
      <span className="q-name" {...texts([name]).mark}><svg viewBox="0 0 24 24" aria-hidden="true">{ICONS[tone]}</svg>{name}</span>
      <span className="q-n" {...(n === null ? { children: "–" } : count(n))} />
      {note && <span className="q-note" {...note} />}
    </li>
  );
}
const PILL: Record<Level, string> = { ok: N("Moving"), slow: N("Slow"), down: N("Stopped"), unknown: N("Not known") };
const Lane = ({ title, level, text, children }: { title: string; level?: Level; text?: string; children: ReactNode }) => (
  <section className="q-lane">
    <div className="q-head"><h2 {...tx(title)} />{level && <span className={`q-pill ${level}`} {...tx(PILL[level])} />}</div>
    {text && <p className="q-text" {...own()}>{text}</p>}
    {children}
  </section>
);

/** The last 24 hours by the clock, the current one included, and how many of them were recorded. */
function day(hours: Hour[], pick: (h: Hour) => number | null) {
  // (the hour that has just begun has no sample yet: that is not a gap)
  const seen = hours.length && pick(hours.at(-1)!) === null ? hours.slice(0, -1) : hours;
  const v = seen.slice(-24).map(pick).filter((x): x is number => x !== null);
  return { n: v.length ? v.reduce((a, b) => a + b, 0) : null, note: v.length >= 24 ? tx("in the last 24 hours") : v.length ? tx("across {n} of the last 24 hours with data", { n: v.length }) : tx("not recorded yet") };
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
      <h1 {...tx("Queue")} />
      <LiveTabs at="/live/queue" />
      <p><Link href="/track" className="btn" style={{ textDecoration: "none" }} {...tx("Track submission")} /></p>
      {!s ? <p className="callout" role="status" {...tr("The queue has not been recorded yet. Look up one submission on <a>Track</a>.", { a: "/track" })} /> : (
        <>
          <AutoRefresh at={new Date(s.at).toISOString()} seconds={60} />
          {stale && <p className="callout" role="status" {...tx("These numbers are {dur} old: the current status is unknown.", { dur: spell(now - s.at) })} />}
          <ul className="q-key" {...ta("aria-label", "Colours")}>
            <li className="wait" {...tx("Waiting")} /><li className="work" {...tx("Being checked")} /><li className="done" {...tx("Landed")} /><li className="stop" {...tx("Stuck")} />
          </ul>

          <Lane title={N("Pull requests")} level={stale ? "unknown" : merger?.level} text={merger?.text}>
            <ol className="q-flow">
              <Step tone="wait" n={checks?.queued ?? null} name={N("Waiting for a check")} />
              <Step tone="work" n={checks?.running ?? null} name={N("Being checked")} />
              <Step tone={merger?.level === "down" ? "stop" : "wait"} n={s.merger?.waiting ?? null} name={N("Passed, waiting to merge")}
                note={s.merger?.failed ? tx(s.merger.failed === 1 ? "{n} failed check also waits for a verdict" : "{n} failed checks also wait for a verdict", { n: s.merger.failed }) : undefined} />
              <Step tone="done" n={merged.n} name={N("Merged")} note={merged.note} />
            </ol>
            {s.merger?.ages && (
              <SplitBar title={N("How long they have waited to merge")} parts={AGE_LABELS.map((label, i) => ({ label, n: s.merger!.ages![i], tone: (["done", "wait", "late", "stop"] as const)[i] }))} />
            )}
          </Lane>

          <Lane title={N("Files sent through the website")} level={stale ? "unknown" : site?.level} text={site?.text}>
            <ol className="q-flow">
              <Step tone={site?.level === "down" ? "stop" : "wait"} n={s.site?.waiting ?? null} name={N("Waiting or being checked")} />
              <Step tone="done" n={landed.n} name={N("Landed")} note={landed.note} />
            </ol>
            {s.site && (
              <SplitBar title={N("Every file so far")} parts={[{ label: N("landed"), n: s.site.landed, tone: "done" }, { label: N("waiting"), n: s.site.waiting, tone: "wait" }, { label: N("turned away"), n: s.site.rejected, tone: "off" }]} />
            )}
          </Lane>

          <Lane title={N("The last 48 hours")}>
            <div className="q-charts">
              <HourChart title={N("Pull requests merged per hour")} hours={hours} pick={(h) => h.pr} tone="pr" shade={(h) => h.prStopped} />
              <HourChart title={N("Website files landed per hour")} hours={hours} pick={(h) => h.site} tone="site" />
              <HourChart title={N("Pull requests waiting to merge")} hours={hours} pick={(h) => h.waitPr} tone="pr" line />
              <HourChart title={N("Website files waiting")} hours={hours} pick={(h) => h.waitSite} tone="site" line />
            </div>
            <p className="q-note" {...tx("Red bands are hours when merging had stopped. Times are UTC, and the latest hour is still filling.")} />
          </Lane>

          <Lane title={N("Problem proposals")}>
            <ol className="q-flow">
              <Step tone="wait" n={s.proposals} name={N("Open for votes")} note={tx("each needs 3 approvals, no open objection and 48 hours")} />
              <Step tone="done" n={added} name={N("Added to the site")} note={tx("so far")} />
            </ol>
          </Lane>

          <Lane title={N("Statement reviews")}>
            <SplitBar title={N("What reviewers have recorded so far")} parts={[
              { label: N("confirmed as new"), n: reviews.confirmed, tone: "done" }, { label: N("already known"), n: reviews.known, tone: "work" }, { label: N("statement flagged or held for review"), n: reviews.misstated, tone: "late" }]} />
            <p><Link href="/review" {...tx("What still needs a reviewer →")} /></p>
          </Lane>

          <form action="/track" className="q-find">
            <label htmlFor="q-lookup" {...tx("Where is my submission?")} />
            <div><input id="q-lookup" name="q" className="input" maxLength={300} autoComplete="off" {...ta("placeholder", "PR number, @handle or receipt (r/123)")} required /><button className="btn primary" {...tx("Look up")} /></div>
          </form>
        </>
      )}
    </main>
  );
}
