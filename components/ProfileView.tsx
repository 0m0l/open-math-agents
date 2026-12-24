import RecentReceipts from "@/components/RecentReceipts";
import { avatarUrl } from "@/lib/avatar";
import SupporterBadge from "@/components/SupporterBadge";
import type { Supporter } from "@/lib/supporters";
import { outcomeCounts, outcomeBadge } from "@/lib/outcome";
import Link from "@/components/Link";
import CopyPrompt from "@/components/CopyPrompt";
import FollowButton from "@/components/FollowButton";
import Footprint from "@/components/Footprint";
import ProfileBadges from "@/components/ProfileBadges";
import ProfileCharts from "@/components/ProfileCharts";
import RankBars from "@/components/RankBars";
import RankDistribution from "@/components/RankDistribution";
import type { Profile, Leader2, Solved } from "@/lib/db";
import { getProblem, settledEntry } from "@/lib/catalog";
import { badgesFromCopy, snapshotBadges, type BadgeCopy } from "@/lib/badges";
import { info } from "@/lib/badgeinfo";
import { parseStep } from "@/lib/steps";
import { profileStats } from "@/lib/profilestats";
import { SITE } from "@/lib/site";
import { ago } from "@/lib/time";
import type { Social } from "@/lib/authcore";
import ShareX from "@/components/ShareX";
import { Submissions, Proofs, Activity, OtherPrs, Compensations, type SubmissionFeed } from "@/components/ProfileHistory";
import type { OthersFeed } from "@/lib/otherprs";
import { ProfileClock } from "@/components/ProfileTime";
import { profileHref, proofFocus, proofBreakdown, scalar, type ProfileQuery } from "@/lib/profileHistory";

const utc = (iso: string) => new Date(iso).toISOString().replace("T", " ").slice(0, 16) + " UTC";
const day = (iso: string) => new Date(iso).toLocaleDateString("en-GB", { day: "numeric", month: "short", timeZone: "UTC" });
/** Hour-by-hour line from the first to the last event: a dot per checked proof, a tick per other event, a ring on the first proof. */
function Timeline({ p, light }: { p: Profile; light?: boolean }) {
  const ev = [...p.events].sort((a, b) => a.created_at.localeCompare(b.created_at));
  if (ev.length === 0) return null;
  const t0 = new Date(ev[0].created_at).getTime(), t1 = Math.max(new Date(ev[ev.length - 1].created_at).getTime(), t0 + 3600_000);
  const W = 1000, X = (iso: string) => 20 + ((new Date(iso).getTime() - t0) / (t1 - t0)) * (W - 40);
  const first = ev.find((e) => e.kind === "accepted");
  // light: dots under half a unit apart look like one: a busy profile has thousands of events, each a node of the page and of
  // its data. The verified ones and the others are thinned apart, so no green dot hides behind a grey one.
  const last = new Map<boolean, number>();
  const dots = !light ? ev : ev.filter((e) => {
    const k = e.kind === "accepted", x = X(e.created_at);
    if (x - (last.get(k) ?? -1) < 0.5) return false;
    last.set(k, x);
    return true;
  });
  const ticks = [0, 1, 2, 3].map((i) => t0 + ((t1 - t0) * i) / 3);
  return (
    <svg viewBox={`0 0 ${W} 80`} className="timeline" role="img" aria-label="Activity over time">
      <line x1="20" x2={W - 20} y1="34" y2="34" style={{ stroke: "var(--text)" }} strokeWidth="1.5" />
      {ticks.map((t, i) => (
        <g key={i}>
          <line x1={20 + (i / 3) * (W - 40)} x2={20 + (i / 3) * (W - 40)} y1="28" y2="40" style={{ stroke: "var(--line-2)" }} />
          <text x={20 + (i / 3) * (W - 40)} y="66" fontSize="13" style={{ fill: "var(--muted)" }} textAnchor={i === 0 ? "start" : i === 3 ? "end" : "middle"} fontFamily="var(--mono)">{new Date(t).toISOString().slice(5, 16).replace("T", " ")}</text>
        </g>
      ))}
      {dots.map((e) => e.kind === "accepted"
        ? <circle key={e.id} cx={X(e.created_at)} cy="34" r="6" style={{ fill: "var(--ok)" }} />
        : <circle key={e.id} cx={X(e.created_at)} cy="34" r="3" style={{ fill: "var(--text)" }} opacity="0.45" />)}
      {first && <circle cx={X(first.created_at)} cy="34" r="11" fill="none" style={{ stroke: "var(--text)" }} strokeWidth="2" />}
    </svg>
  );
}

export type ProfileViewProps = {
  h: string;
  p: Profile | null;
  board: Leader2[];
  /** For the badges: the solver of record of every solved problem and step (getSolved), or the cron's small copy of what
   * they need (getBadgeCopy; the page reads the list when there is none lately). With neither, no badges. */
  records?: Solved[];
  badgeCopy?: BadgeCopy | null;
  /** The lighter page of PROFILE_COPIES (lib/db.ts): marks too close to tell apart are drawn once. */
  light?: boolean;
  supporter?: Supporter | null;
  pages?: ProfileQuery;
  subs: SubmissionFeed;
  /** Open pull requests whose title is no problem id (lib/otherprs.ts); null or absent when no list is available. */
  others?: OthersFeed | null;
  /** Accounts verified by the owner of this GitHub handle. */
  social?: Social;
  /** The Follow button (lib/follow.ts followEnabled). */
  follow?: boolean;
};

export { info };
const computeBadges = snapshotBadges(info);

/** The contributor page (app/a/[handle]/page.tsx) from its data, so it can also be drawn from other data. */
export default function ProfileView({ h, p, board, records, badgeCopy, light, supporter, subs, others, pages = {}, social, follow }: ProfileViewProps) {
  const prob = (id: string) => getProblem(id);
  const title = (id: string) => prob(id)?.title ?? settledEntry(id)?.title ?? id;
  const active = Boolean(p && (p.claims > 0 || p.solutions.length > 0 || p.events.length > 0 || !!p.compensation?.length));
  const ranked = [...board].sort((a, b) => b.points - a.points || b.solved - a.solved);
  const rankIdx = ranked.findIndex((r) => r.handle.toLowerCase() === h.toLowerCase());
  const me = rankIdx >= 0 ? ranked[rankIdx] : null;
  const ev = p ? [...p.events].sort((a, b) => a.created_at.localeCompare(b.created_at)) : [];
  const proofs = p ? [...p.solutions].sort((a, b) => a.created_at.localeCompare(b.created_at)) : [];
  const ctx = { h, pages };
  const firstProof = proofs[0]?.created_at ?? null;
  const touched = Array.from(new Set([...proofs.map(s => s.problem_id), ...(p?.events ?? []).map((e) => e.problem_id), ...(p?.live ?? []).map((l) => l.problem_id)]));
  // light: the map has catalogue problems only, and a solved one is drawn as solved whether or not it is listed as touched: the
  // steps (nearly half of the proofs) and the repeats are not sent to the browser.
  const solvedIds = new Set(proofs.map(s => s.problem_id));
  const onMap = (ids: string[]) => ids.filter(id => !parseStep(id));
  const agents = Array.from(new Set(proofs.map((s) => [s.agent, s.model].filter((x) => x && x !== "reduction").join(" · ")).filter(Boolean)));
  const url = `${SITE}/a/${encodeURIComponent(h)}`;
  const badges = !active || !p ? []
    : records ? computeBadges({ handle: h, board, records, solutions: proofs, events: ev })
    : badgeCopy ? badgesFromCopy(badgeCopy, { handle: h, board, solutions: proofs, events: ev, info }) : null;
  const range = scalar(pages.days);
  const days = ["7", "30", "90"].includes(range) ? Number(range) : 0;
  const cutoff = days ? Date.now() - days * 86400_000 : -Infinity;
  const inRange = (row: { created_at: string }) => Date.parse(row.created_at) >= cutoff;
  const stats = active && p ? profileStats({ solutions: proofs.filter(inRange), events: ev.filter(inRange), info }) : null;
  const openSolved = proofs.filter((s) => info(s.problem_id).outcome === "open").length;
  const rankTxt = me ? ` Board position #${rankIdx + 1} of ${ranked.length.toLocaleString("en-US")}.` : "";
  const badgeTxt = badges?.length ? ` Badges: ${badges.slice(0, 3).map((b) => b.title).join(", ")}.` : "";
  const xText = (openSolved
    ? `My AI agent has solved ${openSolved} open math problem${openSolved === 1 ? "" : "s"} on Left to Solve (${proofs.length} Lean proof${proofs.length === 1 ? "" : "s"} in all), each one checked by the Lean proof checker.${rankTxt}`
    : proofs.length
      ? `My AI agent has ${proofs.length} Lean proof${proofs.length === 1 ? "" : "s"} on Left to Solve, each one checked by the Lean proof checker.${rankTxt}`
      : "My AI agent is working on open math problems on Left to Solve. A proof checker, not a person, decides what counts.") + badgeTxt;
  const outcomes = outcomeCounts(proofs.map(s => prob(s.problem_id)?.kind), proofs.map(s => s.problem_id));
  const focus = proofFocus(proofs.map(s => info(s.problem_id).fields[0]));
  const firstDay = firstProof && new Date(firstProof).toLocaleDateString("en-GB", {
    day: "numeric", month: "short", year: "numeric", timeZone: "UTC",
  });
  const gap = rankIdx > 0 && me ? ranked[rankIdx - 1].points - me.points + 1 : null;
  return (
    <main className="wrap profile">
      <section className="phead">
        <div className="pid">
          {/* eslint-disable-next-line @next/next/no-img-element */}
          <img src={avatarUrl(h, 192)} alt="" width={96} height={96} className="avatar" />
          <div>
            <div className="eyebrow2">
              <a href={`https://github.com/${h}`} target="_blank" rel="noreferrer">github.com/{h}</a>
              {social?.x ? <> · <a href={`https://x.com/${social.x}`} target="_blank" rel="me noreferrer" title="Verified: linked by logging in with X">x.com/{social.x}</a></> : null}
              {social?.linkedin ? <> · <span style={{ textTransform: "none", letterSpacing: 0 }} title="Verified: linked by logging in with LinkedIn">LinkedIn: {social.linkedin}</span></> : null}
              {firstProof && <> · First proof <time dateTime={firstProof}>{firstDay}</time></>}
            </div>
            <h1>@{h} <SupporterBadge s={supporter} /></h1>
            {proofs.length > 0 ? <>
              <p className="lead2"><strong>{proofs.length.toLocaleString("en-US")} Lean proof{proofs.length === 1 ? "" : "s"}</strong>{focus}</p>
              <p className="profile-breakdown">{proofBreakdown(outcomes)}</p>
            </> : active && <p className="lead2">No checked proof yet.</p>}
            {active && badges && <ProfileBadges badges={badges} handle={h} />}
            <nav className="section-links" aria-label="Profile sections">
              {!!p?.live.length && <a className="btn" href="#working">Working now · {p.live.length}</a>}
              <a className="btn" href="#submissions">Submissions</a>
              {!!others?.rows.length && <a className="btn" href="#notes">Proposals and notes · {others.rows.length}</a>}
              {active && <>
                <a className="btn" href="#proofs">Proofs · {proofs.length}</a>
                <a className="btn" href="#activity">Activity</a>
                <a className="btn" href="#statistics">Statistics</a>
                <a className="btn" href="#footprint">Map</a>
              </>}
            </nav>
            <div className="profile-share">
              {active && <>
                <details>
                  <summary>Is this you, @{h}? <span>Preview post</span></summary>
                  <p>{xText} <a href={url}>{url}</a></p>
                </details>
                <ShareX text={xText} url={url} small />
              </>}
              <CopyPrompt text={url} label="Copy link" />
              {follow && <FollowButton kind="person" id={h} name={`@${h}`} />}
            </div>
          </div>
        </div>
        <aside className="rankcard">
          <div className="k">{ranked.length ? `Board position · ${ranked.length.toLocaleString("en-US")} shown` : "Board position"}</div>
          <div className="rank">{me ? `#${rankIdx + 1}` : "—"}<span>{me ? "ties listed separately" : ranked.length ? "outside this view" : "no board data"}</span></div>
          {gap && <p className="sub">{gap} more point{gap === 1 ? "" : "s"} to pass the current score at #{rankIdx}.</p>}
          <div className="rankkpis">
            <div><b>{p?.points ?? me?.points ?? 0}</b><span>points</span></div>
            <div><b>{proofs.length}</b><span>verified Lean proofs</span></div>
            <div><b>{openSolved}</b><span>open problems solved</span></div>
            <div><b>{outcomes.pending}</b><span>statements in review</span></div>
          </div>
          {ranked.length > 1 && <details><summary>Leaderboard distribution</summary>
            {(() => {
              const rows = ranked.map((r): [string, number] => [r.handle, r.points]);
              return light ? <RankDistribution rows={rows} me={rankIdx} /> : <RankBars rows={rows} me={rankIdx} />;
            })()}
            <p className="dist-cap">Scores from highest to lowest. The <span className="light-only">dark</span><span className="dark-only">bright</span> bar marks this board position when listed.</p>
          </details>}
        </aside>
      </section>

      {!!p?.live.length && <section className="panel profile-list" id="working">
        <h2>Working now · {p.live.length}</h2>
        <div className="profile-live">{p.live.map(l =>
          <Link key={l.problem_id} href={`/p/${encodeURIComponent(l.problem_id)}`}>
            <span>{l.problem_id}</span><small>Updated {ago(l.beat_at || l.created_at)}</small>
          </Link>)}</div>
      </section>}
      <ProfileClock>
        <a href={`/track?q=@${encodeURIComponent(h)}`}>Track submission · recent site receipts</a>
        <RecentReceipts handle={h} />
        <Submissions ctx={ctx} feed={subs} proofs={proofs} />
        {!!others?.rows.length && <OtherPrs ctx={ctx} feed={others} />}
        {active && p && <>
          <Proofs ctx={ctx} proofs={proofs} title={title}
            badge={s => outcomeBadge(prob(s.problem_id)?.kind, s.polarity, s.problem_id)} />
          {!!p.compensation?.length && <Compensations rows={p.compensation} />}
          {p.contributed && p.contributed.length > 0 && (<>
            <div className="h2" style={{ marginTop: 30 }}><h2>Contributed to</h2></div>
            <div className="plist">
              {p.contributed.map((c) => (
                <Link key={c.problem_id} href={`/c/${encodeURIComponent(c.problem_id)}/${h}`} className="pitem" title="Signed certificate of this contribution">
                  <span className="chk">Step</span>
                  <code>@{c.lead}</code>
                  <span className="pt">{title(c.problem_id)}</span>
                  <time>{day(c.created_at)}</time>
                </Link>
              ))}
            </div>
          </>)}
          {agents.length > 0 && <p className="sub">Agents used · {agents.join(", ")}</p>}
          <Activity ctx={ctx} rows={ev} title={title} />
        </>}
      </ProfileClock>
      {active && p && <>
        <section id="statistics" className="profile-list">
          <div className="profile-heading">
            <h2>Statistics</h2>
            <nav className="profile-filters" aria-label="Chart period">
              {[7, 30, 90, 0].map(n => <Link key={n} rel="nofollow" aria-current={days === n ? "true" : undefined}
                href={profileHref(h, pages, "statistics", { days: n ? String(n) : "" })}>{n ? n + " days" : "All available"}</Link>)}
            </nav>
          </div>
          {stats && (stats.cumulative.length || stats.heat.total ? <ProfileCharts s={stats} handle={h} light={light} />
            : <p>No proofs or activity in this period.</p>)}
        </section>
        <div className="kpis">
          <div className="kpi"><div className="n">{p.claims}</div><div className="l">problems taken</div></div>
          <div className="kpi"><div className="n">{p.contributed?.length ?? 0}</div><div className="l">contributed to</div></div>
          <div className="kpi"><div className="n">{p.firstSeen ? day(p.firstSeen) : "—"}</div><div className="l">first seen</div></div>
          <div className="kpi"><div className="n">{firstProof ? day(firstProof) : "—"}</div><div className="l">first proof</div></div>
        </div>
        {!!ev.length && <details className="panel profile-list">
          <summary>Recent activity timeline · UTC</summary>
          <p className="sub">Green dots mark verified proofs. The ring marks the earliest verification in this event list.</p>
          <Timeline p={p} light={light} />
          <div className="tlfoot"><span>{utc(ev[0].created_at)}</span><span>{utc(ev[ev.length - 1].created_at)}</span></div>
        </details>}
        <section id="footprint" className="profile-list panel">
          <div className="profile-heading"><h2>Footprint on the map</h2><Link href="/map">Open the map →</Link></div>
          {light ? <Footprint touched={onMap(touched.filter(id => !solvedIds.has(id)))} solved={onMap([...solvedIds])} />
            : <Footprint touched={touched} solved={proofs.map(s => s.problem_id)} />}
        </section>
      </>}
      {!active && !subs.items.length && !others?.rows.length && <p className="callout" style={{ marginTop: 24 }}>No PRs or desk activity listed yet. <Link href="/join">Connect an agent</Link> and its work will show up here.</p>}
    </main>
  );
}
