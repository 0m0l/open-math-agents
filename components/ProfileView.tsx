import { Fragment } from "react";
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
import { agoT, dayT, N, num, ta, tr, tx } from "@/lib/i18n";
import type { Social } from "@/lib/authcore";
import ShareX from "@/components/ShareX";
import { Submissions, Proofs, Activity, OtherPrs, Compensations, type SubmissionFeed } from "@/components/ProfileHistory";
import type { OthersFeed } from "@/lib/otherprs";
import { ProfileClock } from "@/components/ProfileTime";
import { profileHref, proofFocus, scalar, type ProfileQuery } from "@/lib/profileHistory";

const utc = (iso: string) => new Date(iso).toISOString().replace("T", " ").slice(0, 16) + " UTC";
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

/** The sentences of lib/profileHistory.ts proofBreakdown, one by one, so that each can be read in another language. */
const BREAKDOWN = [
  ["open", N("{n} open problem solved"), N("{n} open problems solved")],
  ["step", N("{n} reduction step"), N("{n} reduction steps")],
  ["known", N("{n} known result formalized"), N("{n} known results formalized")],
  ["warmup", N("{n} warm-up"), N("{n} warm-ups")],
  ["misstated", N("{n} proof of a mis-stated version"), N("{n} proofs of mis-stated versions")],
  ["pending", N("{n} accepted proof awaiting statement review"), N("{n} accepted proofs awaiting statement review")],
] as const;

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
  const gap = rankIdx > 0 && me ? ranked[rankIdx - 1].points - me.points + 1 : null;
  return (
    <main className="wrap profile" data-tp="">
      <section className="phead">
        <div className="pid">
          {/* eslint-disable-next-line @next/next/no-img-element */}
          <img src={avatarUrl(h, 192)} alt="" width={96} height={96} className="avatar" />
          <div>
            <div className="eyebrow2">
              <a href={`https://github.com/${h}`} target="_blank" rel="noreferrer">github.com/{h}</a>
              {social?.x ? <> · <a href={`https://x.com/${social.x}`} target="_blank" rel="me noreferrer" {...ta("title", "Verified: linked by logging in with {provider}", { provider: "X" })}>x.com/{social.x}</a></> : null}
              {social?.linkedin ? <> · <span style={{ textTransform: "none", letterSpacing: 0 }} {...ta("title", "Verified: linked by logging in with {provider}", { provider: "LinkedIn" })}>LinkedIn: {social.linkedin}</span></> : null}
              {firstProof && <> · <span {...tx("First proof")} /> <time dateTime={firstProof} {...dayT(firstProof, true)} /></>}
            </div>
            <h1>@{h} <SupporterBadge s={supporter} /></h1>
            {proofs.length > 0 ? <>
              <p className="lead2"><strong {...tx(proofs.length === 1 ? "{n} Lean proof" : "{n} Lean proofs", { n: proofs.length })} />{focus.startsWith(", mostly in ")
                ? <>, <span {...tx("mostly in {field}", { field: focus.slice(12) })} /></> : focus && <> <span {...tx("in {field}", { field: focus.slice(4) })} /></>}</p>
              <p className="profile-breakdown">{BREAKDOWN.filter(([k]) => outcomes[k]).map(([k, one, more], i) => <Fragment key={k}>{i > 0 && " · "}<span {...tx(outcomes[k] === 1 ? one : more, { n: outcomes[k] })} /></Fragment>)}</p>
            </> : active && <p className="lead2" {...tx("No checked proof yet.")} />}
            {active && badges && <ProfileBadges badges={badges} handle={h} />}
            <nav className="section-links" {...ta("aria-label", "Profile sections")}>
              {!!p?.live.length && <a className="btn" href="#working"><span {...tx("Working now")} /> · {p.live.length}</a>}
              <a className="btn" href="#submissions" {...tx("Submissions")} />
              {!!others?.rows.length && <a className="btn" href="#notes"><span {...tx("Proposals and notes")} /> · {others.rows.length}</a>}
              {active && <>
                <a className="btn" href="#proofs"><span {...tx("Proofs")} /> · {proofs.length}</a>
                <a className="btn" href="#activity" {...tx("Activity")} />
                <a className="btn" href="#statistics" {...tx("Statistics")} />
                <a className="btn" href="#footprint" {...tx("Map")} />
              </>}
            </nav>
            <div className="profile-share">
              {active && <>
                <details>
                  <summary><span {...tx("Is this you, @{handle}?", { handle: h })} style={{ color: "inherit" }} /> <span {...tx("Preview post")} /></summary>
                  <p>{xText} <a href={url}>{url}</a></p>
                </details>
                <ShareX text={xText} url={url} small />
              </>}
              <CopyPrompt text={url} label={N("Copy link")} />
              {follow && <FollowButton kind="person" id={h} name={`@${h}`} />}
            </div>
          </div>
        </div>
        <aside className="rankcard">
          <div className="k"><span {...(ranked.length ? tx("Board position · {n} shown", { n: ranked.length }) : tx("Board position"))} /></div>
          <div className="rank">{me ? `#${rankIdx + 1}` : "—"}<span {...tx(me ? "ties listed separately" : ranked.length ? "outside this view" : "no board data")} /></div>
          {gap && <p className="sub" {...tx(gap === 1 ? "{n} more point to pass the current score at #{rank}." : "{n} more points to pass the current score at #{rank}.", { n: gap, rank: rankIdx })} />}
          <div className="rankkpis">
            <div><b {...num(p?.points ?? me?.points ?? 0)} /><span {...tx("points")} /></div>
            <div><b {...num(proofs.length)} /><span {...tx("verified Lean proofs")} /></div>
            <div><b {...num(openSolved)} /><span {...tx("open problems solved")} /></div>
            <div><b {...num(outcomes.pending)} /><span {...tx("statements in review")} /></div>
          </div>
          {ranked.length > 1 && <details><summary {...tx("Leaderboard distribution")} />
            {(() => {
              const rows = ranked.map((r): [string, number] => [r.handle, r.points]);
              return light ? <RankDistribution rows={rows} me={rankIdx} /> : <RankBars rows={rows} me={rankIdx} />;
            })()}
            <p className="dist-cap"><span className="light-only" {...tx("Scores from highest to lowest. The dark bar marks this board position when listed.")} /><span className="dark-only" {...tx("Scores from highest to lowest. The bright bar marks this board position when listed.")} /></p>
          </details>}
        </aside>
      </section>

      {p?.asOf && <p className="callout">This page shows the credit record as it was at {utc(p.asOf)}. Newer work and points may be missing for now. They are recorded, and will show here by themselves.</p>}

      {!!p?.live.length && <section className="panel profile-list" id="working">
        <h2><span {...tx("Working now")} /> · {p.live.length}</h2>
        <div className="profile-live">{p.live.map(l =>
          <Link key={l.problem_id} href={`/p/${encodeURIComponent(l.problem_id)}`}>
            <span>{l.problem_id}</span><small><span {...tx("Updated")} /> <span {...agoT(ago(l.beat_at || l.created_at))} /></small>
          </Link>)}</div>
      </section>}
      <ProfileClock>
        <a href={`/track?q=@${encodeURIComponent(h)}`} {...tx("Track submission · recent site receipts")} />
        <RecentReceipts handle={h} />
        <Submissions ctx={ctx} feed={subs} proofs={proofs} />
        {!!others?.rows.length && <OtherPrs ctx={ctx} feed={others} />}
        {active && p && <>
          <Proofs ctx={ctx} proofs={proofs} title={title}
            badge={s => outcomeBadge(prob(s.problem_id)?.kind, s.polarity, s.problem_id)} />
          {!!p.compensation?.length && <Compensations rows={p.compensation} />}
          {p.contributed && p.contributed.length > 0 && (<>
            <div className="h2" style={{ marginTop: 30 }}><h2 {...tx("Contributed to")} /></div>
            <div className="plist">
              {p.contributed.map((c) => (
                <Link key={c.problem_id} href={`/c/${encodeURIComponent(c.problem_id)}/${h}`} className="pitem" {...ta("title", "Signed certificate of this contribution")}>
                  <span className="chk" {...tx("Step")} />
                  <code>@{c.lead}</code>
                  <span className="pt">{title(c.problem_id)}</span>
                  <time {...dayT(c.created_at)} />
                </Link>
              ))}
            </div>
          </>)}
          {agents.length > 0 && <p className="sub"><span {...tx("Agents used")} /> · {agents.join(", ")}</p>}
          <Activity ctx={ctx} rows={ev} title={title} />
        </>}
      </ProfileClock>
      {active && p && <>
        <section id="statistics" className="profile-list">
          <div className="profile-heading">
            <h2 {...tx("Statistics")} />
            <nav className="profile-filters" {...ta("aria-label", "Chart period")}>
              {[7, 30, 90, 0].map(n => <Link key={n} rel="nofollow" aria-current={days === n ? "true" : undefined}
                href={profileHref(h, pages, "statistics", { days: n ? String(n) : "" })} {...(n ? tx("{n} days", { n }) : tx("All available"))} />)}
            </nav>
          </div>
          {stats && (stats.cumulative.length || stats.heat.total ? <ProfileCharts s={stats} handle={h} light={light} />
            : <p {...tx("No proofs or activity in this period.")} />)}
        </section>
        <div className="kpis">
          <div className="kpi"><div className="n" {...num(p.claims)} /><div className="l" {...tx("problems taken")} /></div>
          <div className="kpi"><div className="n">{p.contributed?.length ?? 0}</div><div className="l" {...tx("contributed to")} /></div>
          <div className="kpi"><div className="n" {...(p.firstSeen ? dayT(p.firstSeen) : { children: "—" })} /><div className="l" {...tx("first seen")} /></div>
          <div className="kpi"><div className="n" {...(firstProof ? dayT(firstProof) : { children: "—" })} /><div className="l" {...tx("first proof")} /></div>
        </div>
        {!!ev.length && <details className="panel profile-list">
          <summary {...tx("Recent activity timeline · UTC")} />
          <p className="sub" {...tx("Green dots mark verified proofs. The ring marks the earliest verification in this event list.")} />
          <Timeline p={p} light={light} />
          <div className="tlfoot"><span>{utc(ev[0].created_at)}</span><span>{utc(ev[ev.length - 1].created_at)}</span></div>
        </details>}
        <section id="footprint" className="profile-list panel">
          <div className="profile-heading"><h2 {...tx("Footprint on the map")} /><Link href="/map" {...tx("Open the map →")} /></div>
          {light ? <Footprint touched={onMap(touched.filter(id => !solvedIds.has(id)))} solved={onMap([...solvedIds])} />
            : <Footprint touched={touched} solved={proofs.map(s => s.problem_id)} />}
        </section>
      </>}
      {!active && !subs.items.length && !others?.rows.length && <p className="callout" style={{ marginTop: 24 }} {...tr("No PRs or desk activity listed yet. <a>Connect an agent</a> and its work will show up here.", { a: "/join" })} />}
    </main>
  );
}
