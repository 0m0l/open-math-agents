import type { ReactNode } from "react";
import Link from "@/components/Link";
import { dayT, N, num as count, ta, tx } from "@/lib/i18n";
import { ops, sentences } from "@/lib/opswords";
import AutoRefresh from "@/components/AutoRefresh";
import LiveTabs from "@/components/LiveTabs";
import { SplitBar } from "@/components/QueueCharts";
import type { Hour, OpsView } from "@/lib/opsstatus";
import { AGE_LABELS, downMinutes, LIMITS, SAMPLE_STALE_MS, spell, utc, type Day } from "@/lib/opsstatus-core";
import { about, drain, headOf, outages, paceOf, paceText, slower, type Mail, PART_TEXT, partsOf, trend, type Live, type Pace } from "@/lib/parts-core";

const Says = ({ text }: { text: string }) => sentences(text).map((x, i) => <span key={i}>{i > 0 && " "}<span {...ops(x)} /></span>);

/**
 * The state of the system, part by part (/live/status with STATUS_PARTS = "1"; docs/ops-status.md). Drawn on the server
 * from the last stored sample, like the page it stands in for: a visit reads nothing of its own.
 */
const NAMES = { merger: N("Merging pull requests"), site: N("Landing website files") };
const hhmm = (t: number) => new Date(t).toISOString().slice(11, 16);

function Bars({ days }: { days: Day[] }) {
  const stopped = days.reduce((a, d) => a + downMinutes(d), 0), seen = days.filter((d) => d.seen).length;
  return (
    <div className="st-bars">
      <div className="s-bars" role="img" {...ta("aria-label", seen === 1 ? "Stopped for about {stopped} minutes over the {n} day recorded" : "Stopped for about {stopped} minutes over the {n} days recorded", { stopped, n: seen })}>
        {days.map((d) => <i key={d.day} className={!d.seen ? "none" : downMinutes(d) >= 60 ? "down" : d.down ? "slow" : "ok"} {...ta("title", !d.seen ? "{day}: not recorded" : d.down ? "{day}: stopped for about {n} minutes" : "{day}: no stop seen", { day: d.day, n: downMinutes(d) })} />)}
      </div>
      <div className="s-ends"><span {...tx("{n} days ago", { n: days.length - 1 })} /><span {...(seen < days.length ? tx(seen === 1 ? "{n} day recorded" : "{n} days recorded", { n: seen }) : {})} /><span {...tx("today")} /></div>
    </div>
  );
}

function Speed({ title, pace }: { title: string; pace: Pace }) {
  const top = Math.max(pace.last ?? 0, pace.usual ?? 0) * 1.15 || 1, slow = slower(pace);
  return (
    <div className="st-speed">
      <h3 {...tx(title)} />
      <p className="st-n">{pace.last === null ? "–" : <span {...count(pace.last)} />}<small {...(pace.from === null || pace.last === null ? tx("last hour not recorded") : tx("from {from} to {to} UTC", { from: hhmm(pace.from), to: hhmm(pace.from + 3_600_000) }))} /></p>
      <div className={`st-meter${slow ? " slow" : ""}`} aria-hidden="true"><i style={{ width: `${((pace.last ?? 0) / top) * 100}%` }} />{pace.usual !== null && <b style={{ left: `${(pace.usual / top) * 100}%` }} />}</div>
      <p><span {...ops(paceText(pace))} />{pace.usual !== null && <>{" "}<span {...tx("Usual: {usual} an hour, the middle of the {n} hours before.", { usual: Math.round(pace.usual), n: pace.hours })} /></>}</p>
    </div>
  );
}

/** The line at the top: a part stopped or slow, or the parts that are not known, by name. Several stopped at once stay in English. */
function Head({ text, parts }: { text: string; parts: ReturnType<typeof partsOf> }) {
  const known = N("Everything read is working. Not known:"), one = parts.find((p) => text === `${p.name} stopped` || text === `${p.name}: needs a look`);
  if (one) return <span {...tx(text.endsWith("stopped") ? "{word} stopped" : "{word}: needs a look", { word: one.name })} />;
  if (!text.startsWith(known)) return <span {...ops(text)} />;
  return <><span {...tx(known)} /> {parts.filter((p) => p.level === "unknown").map((p, i) => <span key={p.key}>{i > 0 && ", "}<span {...ops(p.name)} /></span>)}</>;
}

const Box = ({ title, children }: { title: string; children: ReactNode }) => <section className="st-box"><h2 {...tx(title)} />{children}</section>;

export default function StatusParts({ view, now, desk, mail }: { view: OpsView; now: number; desk: Live; mail: Mail }) {
  const { sample: s, hours, days } = view, stale = !s || now - s.at > SAMPLE_STALE_MS;
  const parts = partsOf(s, now, { desk, mail }), head = headOf(parts);
  const stops = outages(view, now, NAMES);
  const files = s?.site ?? null, ages = s?.merger?.ages ?? null, waiting = s?.merger?.waiting ?? null;
  const pace = files ? drain(hours, files.waiting) : null, moved = files ? trend(hours, (h: Hour) => h.waitSite, files.waiting) : null;
  return (
    <main className="wrap prose st-page">
      <h1 {...tx("Status")} />
      <LiveTabs at="/live/status" />
      {s && <AutoRefresh at={new Date(s.at).toISOString()} seconds={300} />}
      <p className={`s-head ${head.level}`} role="status"><i aria-hidden="true" /><Head text={head.text} parts={parts} /></p>
      {stale && <p className="callout" {...(s ? tx("The last reading is {dur} old. The figures below are from then and say nothing about now.", { dur: spell(now - s.at) }) : tx("Nothing has been read yet, so most of this page is empty."))} />}

      <ul className="st-parts">
        {parts.map((p) => (
          <li key={p.key} className={p.level}>
            <div className="s-row"><b {...ops(p.name)} /><span className={`q-pill ${p.level}`} {...ops(PART_TEXT[p.level])} /></div>
            <small {...ops(p.what)} />
            <p><Says text={p.text} /></p>
            {days[p.key] && <Bars days={days[p.key]} />}
            <span className="st-age" {...(p.level === "off" || p.level === "on" ? {} : p.at === null ? tx("No reading") : p.key === "web" ? tx("Read at {time}", { time: utc(p.at, now) }) : tx("As of {time}, {dur} ago", { time: utc(p.at, now), dur: spell(now - p.at) }))} />
          </li>
        ))}
      </ul>

      <div className="st-two">
        <Box title={N("Speed now")}>
          <Speed title={N("Pull requests merged in the last full hour")} pace={paceOf(hours, (h) => h.pr, now)} />
          <Speed title={N("Website files landed in the last full hour")} pace={paceOf(hours, (h) => h.site, now)} />
        </Box>
        <Box title={N("Queue and waiting time")}>
          <div className="queue">
            <h3 {...tx("Pull requests that passed, waiting to merge")} />
            <p className="st-n">{waiting === null ? "–" : <span {...count(waiting)} />}<small {...(waiting === null ? tx("not read") : tx("as of {time} UTC", { time: hhmm(s!.merger!.savedAt) }))} /></p>
            {ages && <SplitBar title={N("How long they have waited")} parts={AGE_LABELS.map((label, i) => ({ label, n: ages[i], tone: (["done", "wait", "late", "stop"] as const)[i] }))} />}
            <h3 {...tx("Files sent through the site, waiting")} />
            <p className="st-n">{files ? <span {...count(files.waiting)} /> : "–"}<small {...(files ? tx("as of {time} UTC", { time: hhmm(s!.at) }) : tx("not read"))} /></p>
            {files && <p>{moved && <><span {...tx(moved.change === 0 ? "As many as {hours} hours before." : moved.change < 0 ? "{n} fewer than {hours} hours before." : "{n} more than {hours} hours before.", { n: Math.abs(moved.change), hours: moved.over })} />{" "}</>}
              <span {...(pace ? tx("At the pace of the last {hours} hours ({n} files decided an hour), the whole queue would take about {dur}. Files are not taken strictly in order, so one file can be faster or slower.", { hours: Math.round(pace.over), n: pace.perHour, dur: about(pace.hours).replace("about an hour", "1 hour").replace("about ", "") }) : tx("Its pace is not recorded for long enough yet, so no waiting time is given."))} /></p>}
            <p><Link href="/live/queue" {...tx("The queue in detail →")} /> · <Link href="/track" {...tx("Where is my submission? →")} /></p>
          </div>
        </Box>
      </div>

      <Box title={N("Recent outages")}>
        {stops.since === null ? <p {...tx("Nothing has been recorded yet.")} /> : stops.list.length === 0 ? <p {...tx("None since the record began on {day}.", { day: new Date(stops.since).toISOString().slice(0, 10) })} /> : (
          <ul className="st-stops">
            {stops.list.slice(0, 12).map((o) => (
              <li key={`${o.name} ${o.from}`} className={o.minutes === null ? "gap" : ""}>
                <time><span {...dayT(o.from)} />{o.day ? "" : `, ${hhmm(o.from)}–${o.to === null ? "" : hhmm(o.to)} UTC`}</time>
                <span><b {...tx(o.name)} />: <span {...(o.minutes === null ? tx("the state in these hours is not known") : tx(o.day ? "stopped for about {n} minutes in that day" : o.open ? "stopped for about {n} minutes in that time, in the hour now running" : "stopped for about {n} minutes in that time", { n: o.minutes }))} /></span>
              </li>
            ))}
          </ul>
        )}
        {stops.since !== null && <p className="q-note"><span {...tx("Recorded since {day}, {time} UTC, every five minutes; what came before is not known.", { day: new Date(stops.since).toISOString().slice(0, 10), time: hhmm(stops.since) })} /> <span {...tx("Counted as stopped: at least {a} passed pull requests waiting and none merged for {b} minutes, or at least {c} website files waiting and none landed for {d}.", { a: LIMITS.merger.waiting, b: LIMITS.merger.down, c: LIMITS.site.waiting, d: LIMITS.site.down })} /></p>}
      </Box>
      <p className="q-note" {...tx("Every figure is read by the site itself from its own records. A part whose reading is too old is shown as not known. Not covered yet: the batch checker, the physics merger, voting, cleanup and deploys.")} />
    </main>
  );
}
