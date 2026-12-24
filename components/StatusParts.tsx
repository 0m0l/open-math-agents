import type { ReactNode } from "react";
import Link from "@/components/Link";
import AutoRefresh from "@/components/AutoRefresh";
import LiveTabs from "@/components/LiveTabs";
import { SplitBar } from "@/components/QueueCharts";
import type { Hour, OpsView } from "@/lib/opsstatus";
import { AGE_LABELS, downMinutes, LIMITS, SAMPLE_STALE_MS, spell, utc, type Day } from "@/lib/opsstatus-core";
import { about, drain, headOf, outages, paceOf, paceText, slower, type Mail, PART_TEXT, partsOf, trend, type Live, type Pace } from "@/lib/parts-core";

/**
 * The state of the system, part by part (/live/status with STATUS_PARTS = "1"; docs/ops-status.md). Drawn on the server
 * from the last stored sample, like the page it stands in for: a visit reads nothing of its own.
 */
const num = (n: number) => n.toLocaleString("en-US");
const NAMES = { merger: "Merging pull requests", site: "Landing website files" };
const date = (t: number) => `${new Date(t).getUTCDate()} ${new Date(t).toLocaleString("en-GB", { month: "short", timeZone: "UTC" })}`;
const hhmm = (t: number) => new Date(t).toISOString().slice(11, 16);

function Bars({ days }: { days: Day[] }) {
  const stopped = days.reduce((a, d) => a + downMinutes(d), 0), seen = days.filter((d) => d.seen).length;
  return (
    <div className="st-bars">
      <div className="s-bars" role="img" aria-label={`Stopped for about ${stopped} minutes over the ${seen} day${seen === 1 ? "" : "s"} recorded`}>
        {days.map((d) => <i key={d.day} className={!d.seen ? "none" : downMinutes(d) >= 60 ? "down" : d.down ? "slow" : "ok"} title={`${d.day}: ${!d.seen ? "not recorded" : d.down ? `stopped for about ${downMinutes(d)} minutes` : "no stop seen"}`} />)}
      </div>
      <div className="s-ends"><span>{days.length - 1} days ago</span><span>{seen < days.length ? `${seen} day${seen === 1 ? "" : "s"} recorded` : ""}</span><span>today</span></div>
    </div>
  );
}

function Speed({ title, pace }: { title: string; pace: Pace }) {
  const top = Math.max(pace.last ?? 0, pace.usual ?? 0) * 1.15 || 1, slow = slower(pace);
  return (
    <div className="st-speed">
      <h3>{title}</h3>
      <p className="st-n">{pace.last === null ? "–" : num(pace.last)}<small>{pace.from === null || pace.last === null ? "last hour not recorded" : `from ${hhmm(pace.from)} to ${hhmm(pace.from + 3_600_000)} UTC`}</small></p>
      <div className={`st-meter${slow ? " slow" : ""}`} aria-hidden="true"><i style={{ width: `${((pace.last ?? 0) / top) * 100}%` }} />{pace.usual !== null && <b style={{ left: `${(pace.usual / top) * 100}%` }} />}</div>
      <p>{paceText(pace)}{pace.usual !== null && ` Usual: ${num(Math.round(pace.usual))} an hour, the middle of the ${pace.hours} hours before.`}</p>
    </div>
  );
}

const Box = ({ title, children }: { title: string; children: ReactNode }) => <section className="st-box"><h2>{title}</h2>{children}</section>;

export default function StatusParts({ view, now, desk, mail }: { view: OpsView; now: number; desk: Live; mail: Mail }) {
  const { sample: s, hours, days } = view, stale = !s || now - s.at > SAMPLE_STALE_MS;
  const parts = partsOf(s, now, { desk, mail }), head = headOf(parts);
  const stops = outages(view, now, NAMES);
  const files = s?.site ?? null, ages = s?.merger?.ages ?? null, waiting = s?.merger?.waiting ?? null;
  const pace = files ? drain(hours, files.waiting) : null, moved = files ? trend(hours, (h: Hour) => h.waitSite, files.waiting) : null;
  return (
    <main className="wrap prose st-page">
      <h1>Status</h1>
      <LiveTabs at="/live/status" />
      {s && <AutoRefresh at={new Date(s.at).toISOString()} seconds={300} />}
      <p className={`s-head ${head.level}`} role="status"><i aria-hidden="true" />{head.text}</p>
      {stale && <p className="callout">{s ? `The last reading is ${spell(now - s.at)} old. The figures below are from then and say nothing about now.` : "Nothing has been read yet, so most of this page is empty."}</p>}

      <ul className="st-parts">
        {parts.map((p) => (
          <li key={p.key} className={p.level}>
            <div className="s-row"><b>{p.name}</b><span className={`q-pill ${p.level}`}>{PART_TEXT[p.level]}</span></div>
            <small>{p.what}</small>
            <p>{p.text}</p>
            {days[p.key] && <Bars days={days[p.key]} />}
            <span className="st-age">{p.level === "off" || p.level === "on" ? "" : p.at === null ? "No reading" : p.key === "web" ? `Read at ${utc(p.at, now)}` : `As of ${utc(p.at, now)}, ${spell(now - p.at)} ago`}</span>
          </li>
        ))}
      </ul>

      <div className="st-two">
        <Box title="Speed now">
          <Speed title="Pull requests merged in the last full hour" pace={paceOf(hours, (h) => h.pr, now)} />
          <Speed title="Website files landed in the last full hour" pace={paceOf(hours, (h) => h.site, now)} />
        </Box>
        <Box title="Queue and waiting time">
          <div className="queue">
            <h3>Pull requests that passed, waiting to merge</h3>
            <p className="st-n">{waiting === null ? "–" : num(waiting)}<small>{waiting === null ? "not read" : `as of ${hhmm(s!.merger!.savedAt)} UTC`}</small></p>
            {ages && <SplitBar title="How long they have waited" parts={AGE_LABELS.map((label, i) => ({ label, n: ages[i], tone: (["done", "wait", "late", "stop"] as const)[i] }))} />}
            <h3>Files sent through the site, waiting</h3>
            <p className="st-n">{files ? num(files.waiting) : "–"}<small>{files ? `as of ${hhmm(s!.at)} UTC` : "not read"}</small></p>
            {files && <p>{moved && `${moved.change === 0 ? "As many as" : `${num(Math.abs(moved.change))} ${moved.change < 0 ? "fewer" : "more"} than`} ${moved.over} hours before. `}
              {pace ? `At the pace of the last ${Math.round(pace.over)} hours (${num(pace.perHour)} files decided an hour), the whole queue would take ${about(pace.hours)}. Files are not taken strictly in order, so one file can be faster or slower.` : "Its pace is not recorded for long enough yet, so no waiting time is given."}</p>}
            <p><Link href="/live/queue">The queue in detail →</Link> · <Link href="/track">Where is my submission? →</Link></p>
          </div>
        </Box>
      </div>

      <Box title="Recent outages">
        {stops.since === null ? <p>Nothing has been recorded yet.</p> : stops.list.length === 0 ? <p>None since the record began on {date(stops.since)}.</p> : (
          <ul className="st-stops">
            {stops.list.slice(0, 12).map((o) => (
              <li key={`${o.name} ${o.from}`} className={o.minutes === null ? "gap" : ""}>
                <time>{date(o.from)}{o.day ? "" : `, ${hhmm(o.from)} to ${o.to === null ? "" : hhmm(o.to)} UTC`}</time>
                <span><b>{o.name}</b>{o.minutes === null ? ": the state in these hours is not known" : ` stopped for about ${o.minutes} minutes in ${o.day ? "that day" : "that time"}`}{o.open && o.minutes !== null ? ", in the hour now running" : ""}</span>
              </li>
            ))}
          </ul>
        )}
        {stops.since !== null && <p className="q-note">Recorded since {date(stops.since)}, {hhmm(stops.since)} UTC, every five minutes; what came before is not known. {`Counted as stopped: at least ${LIMITS.merger.waiting} passed pull requests waiting and none merged for ${LIMITS.merger.down} minutes, or at least ${LIMITS.site.waiting} website files waiting and none landed for ${LIMITS.site.down}.`}</p>}
      </Box>
      <p className="q-note">Every figure is read by the site itself from its own records. A part whose reading is too old is shown as not known. Not covered yet: the batch checker, the physics merger, voting, cleanup and deploys.</p>
    </main>
  );
}
