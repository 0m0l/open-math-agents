import Link from "@/components/Link";
import AutoRefresh from "@/components/AutoRefresh";
import LiveTabs from "@/components/LiveTabs";
import StatusParts from "@/components/StatusParts";
import { getLiveCounts } from "@/lib/db";
import { mailSettings } from "@/lib/accountmail";
import { opsView, statusPartsOn, type OpsView } from "@/lib/opsstatus";
import { assess, downMinutes, headline, LEVEL_TEXT, LIMITS, SAMPLE_STALE_MS, spell, type Day } from "@/lib/opsstatus-core";
import { tx } from "@/lib/i18n";
import "../live.css";

export const dynamic = "force-dynamic"; // (stored for a minute by worker/entry.ts, never served older)
export const metadata = { title: "Status", description: "Whether the bots that check, merge and credit submissions to Left to Solve are working right now." };

function Bars({ days }: { days: Day[] }) {
  const stopped = days.reduce((a, d) => a + downMinutes(d), 0), seen = days.filter((d) => d.seen).length;
  return (
    <>
      <div className="s-bars" role="img" aria-label={`${stopped} minutes stopped in the ${seen} days recorded`}>
        {days.map((d) => <i key={d.day} className={!d.seen ? "none" : downMinutes(d) >= 60 ? "down" : d.down ? "slow" : "ok"} title={`${d.day}: ${!d.seen ? "not recorded" : d.down ? `stopped for about ${downMinutes(d)} minutes` : "no stop seen"}`} />)}
      </div>
      <div className="s-ends"><span {...tx("{n} days ago", { n: days.length - 1 })} /><span {...tx("today")} /></div>
    </>
  );
}

export default async function Status() {
  const parts = statusPartsOn();
  const [view, desk] = await Promise.all([opsView().catch((): OpsView => ({ sample: null, hours: [], days: {} })), parts ? getLiveCounts().catch(() => null) : null]);
  if (parts) return <StatusParts view={view} now={Date.now()} desk={desk} mail={mailSettings()} />;
  const { sample: s, days } = view;
  const now = Date.now(), stale = !!s && now - s.at > SAMPLE_STALE_MS;
  const groups = s ? assess(s) : [];
  const head = stale ? { level: "unknown" as const, text: `Not known: the last reading is ${spell(now - s!.at)} old` } : headline(groups);
  return (
    <main className="wrap prose" style={{ maxWidth: 960 }}>
      <h1 {...tx("Status")} />
      <LiveTabs at="/live/status" />
      {!s ? <p className="callout" role="status" {...tx("Nothing has been recorded yet.")} /> : (
        <>
          <AutoRefresh at={new Date(s.at).toISOString()} seconds={60} />
          <p className={`s-head ${head.level}`} role="status"><i aria-hidden="true" />{head.text}</p>
          {groups.map((g) => (
            <section key={g.title}>
              <h2>{g.title}</h2>
              <ul className="s-list">
                {g.items.map((c) => {
                  const level = stale ? "unknown" : c.level;
                  return (
                    <li key={c.key}>
                      <div className="s-row"><b>{c.name}</b><span className={`q-pill ${level}`}>{LEVEL_TEXT[level]}</span></div>
                      {!stale && <p>{c.text}</p>}
                      {days[c.key] && <Bars days={days[c.key]} />}
                    </li>
                  );
                })}
              </ul>
            </section>
          ))}
          <p className="q-note">Read every five minutes. {`A route counts as stopped when at least ${LIMITS.merger.waiting} pull requests that passed are waiting and none has merged for ${LIMITS.merger.down} minutes, or at least ${LIMITS.site.waiting} website files are waiting and none has landed for ${LIMITS.site.down}. `}
            Not covered yet: the batch checker, the physics merger, voting, cleanup and deploys. <Link href="/live/queue">See the queue →</Link></p>
        </>
      )}
    </main>
  );
}
