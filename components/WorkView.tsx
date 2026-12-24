import type { ReactNode } from "react";
import Link from "@/components/Link";
import ProfileCharts, { Axes, Both, HBars, niceTicks } from "@/components/ProfileCharts";
import { certPdf, Compensations } from "@/components/ProfileHistory";
import { info } from "@/components/ProfileView";
import { getProblem, settledEntry } from "@/lib/catalog";
import { followSwitch } from "@/lib/followcore";
import { statementUnderReview } from "@/lib/outcome";
import { profileStats, topBars } from "@/lib/profilestats";
import { PasswordField } from "@/components/PasswordFields";
import Footprint from "@/components/Footprint";
import SignOut from "@/components/SignOut";
import { ACCOUNT_SETTINGS } from "@/lib/accounthome";
import { mailReady } from "@/lib/accountmail";
import { signOutOn } from "@/lib/signout";
import { texPlain } from "@/lib/texplain";
import { pendingFor } from "@/lib/queueplace";
import { submissionMeaning, type PublishedPr } from "@/lib/submissions";
import { REPO_URL } from "@/lib/site";
import { parseStep } from "@/lib/steps";
import { plain, PLANNED_ROUND, saysFile, type Bit } from "@/lib/waitcore";
import { isLate, type Work } from "@/lib/work";
import {
  boardNames, clock, DESK_STATES, duration, fileLabel, fillDays, GROUP_KEYS, GROUPS, joinDesks, median, NO_DESK, openedAt, placeOf, pointsBy, proofPage, proofRows, reasonCounts,
  SHOWS, sitePlace, streaks, UNLISTED, waitCtx, waitingOf, waitText, type DeskState, type Group, type ProofRow, type Show, type Waiting,
} from "@/lib/workcore";

/** The page of a signed-in person's own work (app/account/work), from its data (lib/work.ts). */
const n = (x: number) => x.toLocaleString("en-US");
const s1 = (x: number, one: string, many = `${one}s`) => `${n(x)} ${x === 1 ? one : many}`;
const dayOf = (iso: string | number) => new Date(iso).toLocaleDateString("en-GB", { day: "numeric", month: "short", timeZone: "UTC" });
const utc = (iso: string) => new Date(iso).toISOString().slice(0, 16).replace("T", " ") + " UTC";
/** The problem's title in plain characters, unless it is only its id again. */
const titleOf = (id: string) => {
  const t = getProblem(id)?.title ?? settledEntry(id)?.title;
  return t && t !== id ? texPlain(t) : null;
};
const title = (id: string) => { const t = titleOf(id); return t && <small>{t}</small>; };
const CHIP: Record<Group, string> = { turn: "In line", check: "Check", review: "Review", blocked: "Blocked", held: "Waiting", proved: "Proved", fix: "Rejected", close: "Rejected" };
const FIRST = 6, MORE = 50;

/** The first rows, and the next ones behind a click. */
function Rows<T>({ rows, row, of }: { rows: T[]; row: (r: T, i: number) => ReactNode; of?: number }) {
  const total = of ?? rows.length;
  return <>
    {rows.slice(0, FIRST).map(row)}
    {rows.length > FIRST && <details>
      <summary>Show {n(Math.min(MORE, rows.length) - FIRST)} more</summary>
      {rows.slice(FIRST, MORE).map((r, i) => row(r, i + FIRST))}
      {total > Math.min(MORE, rows.length) && <p className="sub">The first {n(Math.min(MORE, rows.length))} of {n(total)}. The file under &ldquo;Your data&rdquo; lists more.</p>}
    </details>}
  </>;
}

/** Why, then when, with its links: to GitHub in a new tab, to this site in the same one. */
const Why = ({ time, bits }: { time: string; bits: Bit[] }) => <span className="queue-note">
  {bits.map((b, i) => (typeof b === "string" ? b : <a key={i} href={b.href} {...(b.href.startsWith("https:") ? { target: "_blank", rel: "noreferrer" } : {})}>{b.t}</a>))}{bits.length > 0 && !/[.!?]$/.test(plain(bits)) && "."}{" "}<b>{time}.</b>
</span>;

function WaitingRow({ w, listed, now }: { w: Waiting; listed: string; now: number }) {
  const { s, group, say } = w, rejected = group === "fix" || group === "close";
  const open = pendingFor(s.at, now);
  const time = w.wait ? waitText(w.wait, listed, now) : say.time;
  const note = say.why.length ? null : s.blocker ?? (rejected ? s.reason ?? submissionMeaning(s) : null);
  return (
    <div className="history-row">
      <span className={rejected ? "chk bad" : "chk"}>{CHIP[group]}</span>
      <div>
        <Link href={`/p/${encodeURIComponent(s.id)}`}>{s.id}</Link>
        {s.url && <a href={s.url} target="_blank" rel="noreferrer">PR #{s.pr}</a>}
        {title(s.id)}
        <Why time={time} bits={note ? [note] : say.why} />
      </div>
      <time dateTime={s.at} title={utc(s.at)}>{open ? `Open ${open.replace(/^pending (for )?/i, "")}` : `Opened ${dayOf(s.at)}`}</time>
      <span className="profile-points">
        {group === "turn" && s.place && <b>#{n(s.place)}{s.queueSize ? ` of ${n(s.queueSize)}` : ""}</b>}
      </span>
    </div>
  );
}

/** In the first view of the page only (lib/work.ts readWorkSoon): this has not answered yet. */
const Still = ({ what }: { what: string }) => <p className="callout" role="status">{what}: not here yet.</p>;
function Unread({ what }: { what: string }) {
  return <p className="callout" role="status">{what} could not be read just now. The rest of this page is unaffected; reload in a minute.</p>;
}

/** lib/submissions.ts getPrList gives nothing once the merger's list is two hours old. */
const Stopped = () => <p className="callout" role="status">The queue list has stopped updating: there is none from the last 2 hours. Your pull requests are not lost, but their places and times cannot be shown until it is renewed; reloading does not help before that.</p>;

type Bar = { key: string; tick: string; main: number; rest: number; title: string };
/** Two counts per hour or day, one on the other: `main` below in the accent colour, `rest` above in grey. */
function StackSvg({ bars, label, W, H }: { bars: Bar[]; label: string; W: number; H: number }) {
  const m = { l: 44, r: 8, t: 12, b: 30 };
  const ticks = niceTicks(Math.max(1, ...bars.map((b) => b.main + b.rest)), 4), top = ticks[ticks.length - 1];
  const y = (v: number) => H - m.b - (v / top) * (H - m.t - m.b);
  const slot = (W - m.l - m.r) / bars.length, every = Math.max(1, Math.ceil(bars.length / (W < 400 ? 4 : 8)));
  return (
    <svg viewBox={`0 0 ${W} ${H}`} className="pchart-svg" role="img" aria-label={label}>
      <Axes W={W} H={H} m={m} ticks={ticks} y={y} />
      {bars.map((b, i) => (
        <g key={b.key}>
          <rect x={m.l + slot * i + slot * 0.06} width={Math.max(1, Math.min(slot * 0.88, 40))} y={y(b.main)} height={y(0) - y(b.main)} className="bar" />
          <rect x={m.l + slot * i + slot * 0.06} width={Math.max(1, Math.min(slot * 0.88, 40))} y={y(b.main + b.rest)} height={y(b.main) - y(b.main + b.rest)} style={{ fill: "var(--line-2)" }} />
          {i % every === 0 && <text x={m.l + slot * i} y={H - 8} textAnchor="start" className="tick">{b.tick}</text>}
          <rect x={m.l + slot * i} y={m.t} width={slot} height={H - m.t - m.b} className="hitr"><title>{b.title}</title></rect>
        </g>
      ))}
    </svg>
  );
}
const Stack = ({ bars, label }: { bars: Bar[]; label: string }) => <Both lg={<StackSvg bars={bars} label={label} W={1060} H={220} />} sm={<StackSvg bars={bars} label={label} W={340} H={200} />} />;

function RankSvg({ days, ranks, people, W, H }: { days: string[]; ranks: number[]; people: number[]; W: number; H: number }) {
  const m = { l: 52, r: 16, t: 16, b: 30 };
  const seen = ranks.map((r, i) => ({ r, i })).filter((p) => p.r > 0);
  const worst = Math.max(...seen.map((p) => p.r));
  const ticks = niceTicks(Math.max(10, worst), 4), low = ticks[ticks.length - 1];
  const y = (r: number) => m.t + (r / low) * (H - m.t - m.b);
  const x = (i: number) => m.l + (days.length > 1 ? i / (days.length - 1) : 1) * (W - m.l - m.r);
  const last = seen[seen.length - 1];
  const marks = days.length < 3 ? days.map((_, i) => i) : [0, Math.floor((days.length - 1) / 2), days.length - 1];
  return (
    <svg viewBox={`0 0 ${W} ${H}`} className="pchart-svg" role="img" aria-label={`Place by points over time, now ${n(last.r)}`}>
      {ticks.map((v) => <g key={v}><line x1={m.l} x2={W - m.r} y1={y(v)} y2={y(v)} className="grid" /><text x={m.l - 8} y={y(v) + 4} textAnchor="end">#{n(Math.max(1, v))}</text></g>)}
      {marks.map((i) => <text key={i} x={x(i)} y={H - 8} textAnchor={i === 0 ? "start" : i === days.length - 1 ? "end" : "middle"} className="tick">{dayOf(days[i])}</text>)}
      <path d={seen.map((p, k) => `${k ? "L" : "M"}${x(p.i).toFixed(1)},${y(p.r).toFixed(1)}`).join("")} className="line" />
      {seen.map((p) => <circle key={p.i} cx={x(p.i)} cy={y(p.r)} r="7" className="hit"><title>{`${dayOf(days[p.i])}: #${n(p.r)} of ${n(people[p.i])}`}</title></circle>)}
      <circle cx={x(last.i)} cy={y(last.r)} r="4.5" className="end" />
    </svg>
  );
}

const Kpi = ({ v, l }: { v: ReactNode; l: string }) => <div className="kpi"><div className="n">{v}</div><div className="l">{l}</div></div>;

/** The map has no steps: they, and repeats, are not sent to the browser (nearly half of the proofs). */
const onMap = (ids: string[]) => [...new Set(ids)].filter((id) => !parseStep(id));

const CHIP_OF = { merged: "chk ok", waiting: "chk", rejected: "chk bad" } as const;
/** Everyone's points, one bar each and yours marked. One path, not one element for each of the 500: a few KB. */
function BoardSvg({ scores, mine }: { scores: number[]; mine: number }) {
  const max = Math.max(1, scores[0]), step = 300 / scores.length, W = Math.max(step, 0.6);
  const bar = (i: number, w: number) => { const h = (4 + (scores[i] / max) * 52).toFixed(1); return `M${(i * step).toFixed(1)} 60v-${h}h${w.toFixed(1)}v${h}z`; };
  return (
    <svg viewBox="0 0 300 60" className="dist" role="img" aria-label={mine < 0 ? "Points on the board" : `Points on the board, with your place, ${n(mine + 1)}, marked`}>
      <path d={scores.map((_, i) => bar(i, W)).join("")} style={{ fill: "var(--line-2)" }} />
      {mine >= 0 && <path d={bar(mine, Math.max(W, 2))} style={{ fill: "var(--text)" }} />}
    </svg>
  );
}

/** The desk's events in order of time: the profile's timeline (components/ProfileView.tsx), as two paths. */
function EventsSvg({ events }: { events: { kind: string; created_at: string }[] }) {
  const at = events.map((e) => Date.parse(e.created_at)), t0 = Math.min(...at), span = Math.max(Math.max(...at) - t0, 3600_000);
  const dots = (yes: boolean) => [...new Set(events.flatMap((e, i) => ((e.kind === "accepted") === yes ? [`M${Math.round(10 + ((at[i] - t0) / span) * 500)} 34h0`] : [])))].join("");
  return (
    <svg viewBox="0 0 520 74" className="pchart-svg" role="img" aria-label="Your recent activity over time">
      <line x1="10" x2="510" y1="34" y2="34" style={{ stroke: "var(--line-2)" }} />
      <path d={dots(false)} style={{ stroke: "var(--text)" }} strokeWidth="5" strokeLinecap="round" opacity="0.45" />
      <path d={dots(true)} style={{ stroke: "var(--ok)" }} strokeWidth="10" strokeLinecap="round" />
      {[0, 0.5, 1].map((f) => <text key={f} x={10 + f * 500} y="64" fontSize="12" style={{ fill: "var(--muted)" }} textAnchor={f === 0 ? "start" : f === 1 ? "end" : "middle"}>{new Date(t0 + f * span).toISOString().slice(5, 16).replace("T", " ")}</text>)}
    </svg>
  );
}

function ProofLine({ r, h }: { r: ProofRow; h: string }) {
  return (
    <div className="history-row">
      <span className={CHIP_OF[r.show]}>{r.show === "merged" ? "✓ Merged" : SHOWS[r.show]}</span>
      <div>
        <Link href={`/p/${encodeURIComponent(r.id)}`}>{r.id}</Link>
        {r.url && r.pr && <a href={r.url} target="_blank" rel="noreferrer">PR #{r.pr}</a>}
        {r.url && !r.pr && /^\/r\/\d+$/.test(r.url) && <a href={r.url}>Receipt #{r.url.slice(3)}</a>}
        {r.show === "merged" && (r.key.startsWith("c") || /\.R\d{1,2}$/.test(r.id)) && certPdf(r.id, h)}
        {title(r.id)}
        {(r.state !== "Merged" || r.note || r.wait) && <span className="queue-note">{[r.state !== "Merged" && r.state, r.note?.slice(0, 400)].filter(Boolean).join(". ")}{r.wait && <>{/[.!?]$/.test(r.note ?? "") ? " " : ". "}<b>{r.wait}.</b></>}</span>}
      </div>
      <time dateTime={r.at} title={r.at && utc(r.at)}>{r.when} {dayOf(r.at)}</time>
      <span className="profile-points">
        {r.points !== null ? <><b>{r.points ? `+${n(r.points)}` : 0} pts</b>{r.held > 0 && <small>{n(r.held)} on hold</small>}</>
          : r.place && r.show === "waiting" ? <><b>{r.pr ? "" : "about "}#{n(r.place)}{r.of ? ` of ${n(r.of)}` : ""}</b></>
          : null}
      </span>
    </div>
  );
}
const where = (show: Show, page: number) => `/account/work${show === "all" && page === 1 ? "" : `?${[show !== "all" && `show=${show}`, page > 1 && `page=${page}`].filter(Boolean).join("&")}`}#proofs`;

const DESK_CHIP: Record<DeskState, string> = { open: "chk ok", submitted: "chk ok", settled: "chk", released: "chk", expired: "chk", silent: "chk" };

const openings = new WeakMap<object, [number, number][]>();
/** [number, opening time] of the listed pull requests by number (sorted once per copy of the list). */
function openingRows(prs: PublishedPr[]) {
  let r = openings.get(prs);
  if (!r) openings.set(prs, r = prs.map((p): [number, number] => [p.pr, Date.parse(p.since)]).filter((p) => Number.isFinite(p[1])).sort((a, b) => a[0] - b[0]));
  return r;
}

export type WorkQuery = { show?: string | string[]; page?: string | string[] };
export default function WorkView({ w, q = {} }: { w: Work; q?: WorkQuery }) {
  const h = w.handle, now = w.at;
  const late = isLate(w), Missing = late ? Still : Unread;
  const p = w.profile.ok ? w.profile.value.value : null;
  const read = !!p?.solutions.length || (w.profile.ok && w.profile.value.complete); // (nothing read is not nothing done)
  const list = w.list.ok ? w.list.value : null;
  const ctx = waitCtx(w, statementUnderReview), fresh = ctx.fresh;
  const items = w.subs.ok ? w.subs.value.items : [];
  const waiting = waitingOf(items, ctx);
  const by = (g: Group) => waiting.filter((x) => x.group === g);
  const inLine = list ? list.prs.filter((x) => x.st === "verdict").length : 0;
  const mineInLine = list ? list.prs.filter((x) => x.st === "verdict" && x.by.toLowerCase() === h.toLowerCase()).length : 0;
  const mine = w.mine.ok ? w.mine.value : null;
  const line = w.line.ok ? w.line.value : null;
  const hours = w.hours.ok ? w.hours.value : null;

  const proofs = p ? [...p.solutions].sort((a, b) => a.created_at.localeCompare(b.created_at)) : [];
  const stats = p ? profileStats({ solutions: proofs, events: p.events, info }) : null;
  const run = streaks(proofs.map((s) => s.created_at), now);
  const board = w.board.ok ? [...w.board.value.rows].sort((a, b) => b.points - a.points || b.solved - a.solved) : [];
  const onBoard = board.find((r) => r.handle.toLowerCase() === h.toLowerCase());
  // (a board read in part has not everybody's points: no place is taken from it)
  const full = w.board.ok && w.board.value.complete;
  const at = placeOf(h, full ? board : null, w.ranks.ok ? w.ranks.value : null);
  // Read in part (the ledger or the desk did not answer): never fewer points than the board gives, and the page says so.
  const own = read ? p?.points : undefined, part = read && !(w.profile.ok && w.profile.value.complete);
  const points = part ? Math.max(own ?? 0, onBoard?.points ?? 0) : own ?? onBoard?.points ?? 0;
  const known = (read && !part) || (full && !!onBoard); // (read in part and not on the board, which stops at 500 people: the sum may be too low, so none is given)
  const apart = boardNames(h, board).slice(1);
  const extra = p?.compensation ?? [], extraPoints = extra.reduce((a, c) => a + c.points, 0);
  const held = [...proofs, ...extra].reduce((a, s) => a + (s.held ?? 0), 0);
  const history = w.ranks.ok ? w.ranks.value.ranks[h.toLowerCase()] : undefined;

  const accepted = items.filter((s) => s.state === "accepted" && s.pr);
  const open = list ? openingRows(list.prs) : [];
  const took = accepted.map((s) => { const o = openedAt(open, s.pr!); return o === null ? -1 : (Date.parse(s.at) - o) / 60_000; }).filter((m) => m >= 0);
  const siteTook = mine?.landedMinutes ?? [];
  const fix = [...by("fix"), ...by("close")];
  const reasons = reasonCounts([...fix.map((x) => x.s.reason ?? ""), ...(mine?.rejected ?? []).map((r) => r.reason ?? "")]);
  const byField = topBars(pointsBy(proofs, (s) => info(s.problem_id).fields[0] ?? "No field listed"), 7, "Other fields");
  const KIND: Record<string, string> = { step: "Reduction steps", known: "Known results", warmup: "Warm-ups", open: "Open problems", pending: "Open, statement in review", misstated: "Mis-stated formal versions" };
  const byKind = topBars(pointsBy(proofs, (s) => KIND[info(s.problem_id).outcome] ?? "Other"), 7);
  const tokens = w.tokens.ok ? w.tokens.value : [];
  const helped = p?.contributed ?? [];

  const openOthers = w.others?.ok ? w.others.value.filter((o) => !o.merged).map((o) => ({ pr: o.pr, title: o.title, since: o.since, url: `${REPO_URL}/pull/${o.pr}` })) : [];
  const all = proofRows({ solutions: proofs, merged: accepted, waiting, site: mine, line, ctx, listed: list?.at ?? "", now, known: w.profile.ok && w.profile.value.complete, open: openOthers });
  const shown = proofPage(all, q.show, q.page);
  const count = (k: Show) => (k === "all" ? all.length : all.filter((r) => r.show === k).length);
  const unread = [!list ? "open pull requests" : "", !w.profile.ok || !w.profile.value.complete ? "credited proofs" : "", !w.subs.ok ? "pull requests" : !w.subs.value.ledger ? "merged pull requests" : "", mine ? "" : "site files", late && !w.others.ok ? "other pull requests" : ""].filter(Boolean);
  const sent = mine ? mine.counts.waiting + mine.counts.landed + mine.counts.rejected + mine.counts.parked : 0;
  const desk = w.desk.ok || w.bio.ok ? joinDesks(w.desk.ok ? w.desk.value : NO_DESK, w.bio.ok ? w.bio.value : NO_DESK) : null;
  const sessions = desk ? Object.values(desk.counts).reduce((a, b) => a + b, 0) : 0;

  // Nothing at all under this name yet: what to do first, instead of empty charts.
  const begin = w.profile.ok && w.profile.value.complete && !proofs.length && !points && !extra.length && !waiting.length && !sent && !sessions && !p?.events.length;

  return (
    <main className="wrap profile">
      <section>
        <div className="eyebrow2">Only you can see this page</div>
        <Head title={`Your work · @${h}`} />
        <nav className="section-links" aria-label="Sections">
          <a className="btn" href="#done">{begin ? "Begin" : "What you did"}</a>
          <a className="btn" href="#waiting">Waiting</a>
          <a className="btn" href="#proofs">All your proofs</a>
          <a className="btn" href="#queue">The queue</a>
          <a className="btn" href="#desk">Desk sessions</a>
          <a className="btn" href="#data">Your data</a>
          {mailReady() && <Link className="btn" href={`${ACCOUNT_SETTINGS}#email`}>Email</Link>}
          <Link className="btn" href={`/a/${encodeURIComponent(h)}`}>Public profile</Link>
          {followSwitch() && <a className="btn" href="/account/following">Following</a>}
        </nav>
        {late && <p className="sub" role="status">Some parts are still being read: they fill in by themselves in a few seconds, times and places included.</p>}
      </section>

      <div className="kpis">
        <Kpi v={known ? n(points) : "—"} l={!known ? late ? "points, still being read" : "points, not known just now" : [part ? late ? "points, still being read" : "points, from what could be read just now" : "points", extraPoints > 0 && `${n(extraPoints)} of them compensation`, held > 0 && `and ${n(held)} more on hold`].filter(Boolean).join(", ")} />
        <Kpi v={at.place ? `${at.about ? "~" : ""}#${n(at.place)}` : "—"} l={at.place ? `${at.of ? `of ${n(at.of)} ` : ""}by points` : at.place === 0 ? points > 0 || part || !(read || onBoard) ? late ? "by points, still being read" : "place not known just now" : "no place yet: no points" : at.past ? "after the first 500 by points" : late ? "by points, still being read" : "place unavailable"} />
        <Kpi v={read ? n(proofs.length) : "—"} l={part ? "credited proofs read so far: some are missing" : "credited proofs (a later duplicate gives 0 points)"} />
        <Kpi v={list && w.subs.ok ? n(waiting.length - fix.length) : "—"} l="pull requests waiting, titled with a problem id" />
        <Kpi v={mine ? n(mine.counts.waiting) : "—"} l="site files waiting" />
        <Kpi v={list && w.subs.ok ? n(fix.length) : "—"} l="rejected, still open" />
      </div>

      {apart.length > 0 && <p className="sub">Also on the board as {apart.map((r) => `@${r.handle} (${n(r.points)} points)`).join(", ")}: the name was typed another way there, and is counted apart.</p>}

      <section id="done" className="profile-list">
        {begin ? <div className="panel">
          <h2>Welcome</h2>
          <p>No proof is credited to @{h} yet. To begin:</p>
          <ol>
            <li><Link href="/join">Connect your agent</Link>: one text to copy.</li>
            <li>It takes a problem and sends its proof under your GitHub name. You can also <Link href="/#problems">choose a problem</Link> yourself.</li>
            <li>Come back here: where your work stands, then your points and your charts.</li>
          </ol>
          <p><Link className="btn primary" href="/join">Connect your agent</Link></p>
        </div> : <>
        <h2>What you did</h2>
        {!w.profile.ok || !w.profile.value.complete ? <Missing what={proofs.length ? "Part of your record" : "Your record"} /> : null}
        {p && <div className="kpis">
          <Kpi v={run.current ? s1(run.current, "day") : "—"} l="current streak with a credited proof" />
          <Kpi v={run.longest ? s1(run.longest, "day") : "—"} l="longest streak" />
          <Kpi v={proofs[0] ? dayOf(proofs[0].created_at) : "—"} l="first proof" />
          <Kpi v={took.length >= 5 ? duration(median(took)!) : "—"} l={took.length >= 5 ? `usual time from opening to merge, estimated: opening times are taken from pull requests opened around then (${n(took.length)})` : `opening to merge: ${list && w.subs.ok && w.subs.value.ledger ? "too few to say" : "unavailable just now"}`} />
          <Kpi v={siteTook.length >= 5 ? duration(median(siteTook)!) : "—"} l={siteTook.length >= 5 ? `usual time from sending a site file to merge (last ${n(siteTook.length)})` : `site file to merge: ${mine ? "too few to say" : "unavailable just now"}`} />
          <Kpi v={n(helped.length)} l="problems others solved using your steps" />
        </div>}
        {stats && (proofs.length > 0 || p!.events.length > 0) && <ProfileCharts s={stats} handle={h} own light />}
        {!proofs.length && w.profile.ok && w.profile.value.complete && <p>No credited proof yet.</p>}
        {proofs.length > 0 && <div className="pdash-2" style={{ marginTop: 16 }}>
          <figure className="pchart">
            <figcaption><h3 className="ph">Place by points</h3><p className="sub">Rebuilt from the credited proofs as they stand today; compensation points are not in it, so it can differ from the board.</p></figcaption>
            {!w.ranks.ok ? <p>{late ? "Not here yet." : "Unavailable just now."}</p> : !history?.some((r) => r > 0) ? <p>{points > 0 ? "Not known just now." : "No points yet."}</p>
              : <Both lg={<RankSvg days={w.ranks.value.days} people={w.ranks.value.people} ranks={history} W={520} H={230} />}
                  sm={<RankSvg days={w.ranks.value.days} people={w.ranks.value.people} ranks={history} W={340} H={210} />} />}
          </figure>
          <figure className="pchart">
            <figcaption><h3 className="ph">Why work was rejected</h3><p className="sub">{list && w.subs.ok ? s1(fix.length, "open pull request") : "Open pull requests unavailable"} and {mine ? s1(mine.rejected.length, "rejected site file") : "site files unavailable"}. Closed pull requests are not kept in the list.</p></figcaption>
            {reasons.length ? <HBars bars={topBars(new Map(reasons.map((r) => [r.reason, r.n])), 7, "Other reasons")} unit="file" /> : <p>{list && w.subs.ok && mine ? "Nothing rejected in these records." : "Unavailable just now."}</p>}
          </figure>
          <figure className="pchart">
            <figcaption><h3 className="ph">Points by field</h3><p className="sub">Primary field of each problem.</p></figcaption>
            {byField.length ? <HBars bars={byField} unit="point" /> : <p>No points yet.</p>}
          </figure>
          <figure className="pchart">
            <figcaption><h3 className="ph">Points by kind</h3><p className="sub">What each credited proof counts as.</p></figcaption>
            {byKind.length ? <HBars bars={byKind} unit="point" /> : <p>No points yet.</p>}
          </figure>
          {full && board.length > 1 && <figure className="pchart">
            <figcaption><h3 className="ph">The whole board</h3><p className="sub">{n(board.length)} scores, from highest to lowest{onBoard ? <>. The <span className="light-only">dark</span><span className="dark-only">bright</span> bar is yours</> : ""}.</p></figcaption>
            <BoardSvg scores={board.map((r) => r.points)} mine={onBoard ? board.indexOf(onBoard) : -1} />
          </figure>}
          {!!p?.events.length && <figure className="pchart">
            <figcaption><h3 className="ph">Recent activity</h3><p className="sub">UTC. Green dots are checked proofs, small dots the other events of the desk.</p></figcaption>
            <EventsSvg events={p.events} />
          </figure>}
        </div>}
        {proofs.length > 0 && <div className="panel profile-list">
          <h2>Your problems on the map</h2>
          <Footprint touched={onMap(p?.events.map((e) => e.problem_id) ?? [])} solved={onMap(proofs.map((s) => s.problem_id))} />
        </div>}

        {helped.length > 0 && <div className="panel profile-list">
          <h2>Solved by others with your steps</h2>
          <Rows rows={helped} row={(c) => <div className="history-row" key={c.problem_id}>
            <span className="chk">Step</span>
            <div><Link href={`/p/${encodeURIComponent(c.problem_id)}`}>{c.problem_id}</Link>{title(c.problem_id)}</div>
            <time dateTime={c.created_at}>{dayOf(c.created_at)}</time>
            <span className="profile-points"><small>finished by @{c.lead}</small></span>
          </div>} />
        </div>}

        <div className="panel profile-list">
          <h2>Tokens you shared</h2>
          {!w.tokens.ok ? <Missing what="Your token reports" /> : tokens.length
            ? <p>{n(tokens.reduce((a, t) => a + t.input, 0))} in and {n(tokens.reduce((a, t) => a + t.output, 0))} out, over {s1(tokens.length, "problem")}.</p>
            : <p>None. Sharing them is optional: <Link href="/live/tokens">how it works</Link>.</p>}
        </div>
        </>}
      </section>

      <section id="waiting" className="panel profile-list">
        <h2>Pull requests waiting</h2>
        {!list ? <Stopped /> : !w.subs.ok ? <Missing what="Your pull requests" /> : <>
          <p className="sub">List of {utc(list.at)}, renewed about every 15 minutes{fresh ? "" : ". It is late, so the times are rougher"}.</p>
          <p className="sub">{UNLISTED}</p>
          {!waiting.length && <p>None of yours is listed.</p>}
          {GROUP_KEYS.filter((g) => by(g).length).map((g) => (
            <div key={g} id={`w-${g}`} style={{ marginTop: 18 }}>
              <h3 className="ph">{GROUPS[g].label} · {n(by(g).length)}</h3>
              <p className="sub">{GROUPS[g].about}{g === "close" && <> <Link href="/#problems">Find another problem</Link></>}</p>
              <Rows rows={by(g)} row={(x) => <WaitingRow key={x.s.pr} w={x} listed={list.at} now={now} />} />
            </div>
          ))}
          {waiting.length > fix.length && <details><summary>Where the times come from</summary>
            <p>
              They are ranges worked out from the last measured pace, wide on purpose, and never a promise: the pace changes from hour to hour. Merged means it passed; a pull request that does not pass is refused at the same moment.
            </p>
            <ul>
              <li><b>In line for a verdict:</b> your place divided by the {list.queue.perHour != null ? s1(list.queue.perHour, "verdict") : "verdicts"} of the hour before {clock(list.at)}, from half to three times that.</li>
              <li><b>To be checked again:</b> those before you divided by the number we check an hour, {w.recheck.ok ? w.recheck.value.round > 0 ? `${n(w.recheck.value.round)} now` : `0 now: they are paused, so the time shown is counted from their restart, at the ${PLANNED_ROUND} an hour we plan` : "not readable just now"}, up to one and a half times that and two hours, the far end never under a day. We do not see which ones GitHub finds in conflict, so the number before you is a range.{w.recheck.ok && w.recheck.value.aside.length > 0 && ` ${s1(w.recheck.value.aside.length, "pull request is", "pull requests are")} set aside for a machine with more memory.`}</li>
            </ul>
          </details>}
        </>}
      </section>

      <section id="site-files" className="panel profile-list">
        <h2>Files sent through the site</h2>
        {!mine ? <Missing what="Your files sent through the site" /> : sent === 0
          ? <p>None received from @{h}. Files sent with the desk&rsquo;s script and signed with a key of this GitHub account appear here.</p>
          : <>
            <p className="sub">
              {n(mine.counts.waiting)} waiting · {n(mine.counts.landed)} merged · {n(mine.counts.rejected)} rejected
              {mine.counts.parked > 0 && <> · {n(mine.counts.parked)} set aside</>}
              {mine.counts.owed > 0 && <> · {n(mine.counts.owed)} merged, credit on its way</>}
              {mine.counts.held > 0 && <> · {n(mine.counts.held)} merged, credit on hold</>}
              {mine.counts.withheld > 0 && <> · {n(mine.counts.withheld)} merged, credit withheld</>}
              {mine.counts.refused > 0 && <> · {n(mine.counts.refused)} merged, credit refused</>}
            </p>
            {mine.waiting.length > 0 && <p className="sub">
              Times are ranges from the files decided in the last 24 hours{hours ? ` (about ${n(Math.round(hours.reduce((a, b) => a + b.landed + b.rejected, 0) / hours.length))} an hour, ${n(Math.round(hours.reduce((a, b) => a + b.landed, 0) / hours.length))} of them merged)` : ""} and the {line ? n(line.total) : "files"} waiting.
              The order is not strictly first come, first served (each person has a share), so a newer file can go first. The place counts files received before yours.{siteTook.length >= 5 && ` Your last ${n(siteTook.length)} merged files took ${duration(median(siteTook)!)} from sending to merge (half of them less).`}
            </p>}
            <Rows rows={mine.waiting} of={mine.counts.waiting} row={(f) => {
              const l = fileLabel(f.path), say = saysFile(f, ctx);
              return <div className="history-row" key={f.seq}>
                <span className="chk">{l.kind}</span>
                <div><a href={`/r/${f.seq}`}>{l.id}</a><Why time={say.time} bits={say.why} /></div>
                <time dateTime={f.at} title={utc(f.at)}>Received {dayOf(f.at)}</time>
                <span className="profile-points">{line ? <><b>about #{n(sitePlace(line, f.seq))}</b><small>of {n(line.total)} by date received</small></> : <small>Place unavailable</small>}</span>
              </div>;
            }} />
          </>}
      </section>

      <section id="proofs" className="panel profile-list">
        <h2>All your proofs</h2>
        <p className="sub">Every proof, disproof, statement and step sent, with where each one stands, whatever became of its credit. Newest first. Pull requests closed without a merge are not kept.</p>
        {unread.length > 0 && <p className="sub" role="status">Not in this list just now: {unread.join(", ")}.</p>}
        <nav className="section-links" aria-label="Which ones">
          {(Object.keys(SHOWS) as Show[]).map((k) => <a key={k} className={k === shown.show ? "btn primary" : "btn"} aria-current={k === shown.show ? "true" : undefined} href={where(k, 1)}>{SHOWS[k]}{(count(k) > 0 || !unread.length) && ` · ${n(count(k))}`}</a>)}
        </nav>
        {!shown.total && <p>{unread.length || !list ? "Nothing to show from what could be read." : shown.show === "all" ? "Nothing sent yet." : "None."}</p>}
        {shown.rows.map((r) => <ProofLine key={r.key} r={r} h={h} />)}
        {shown.pages > 1 && <nav className="section-links" aria-label="Pages" style={{ alignItems: "center" }}>
          {shown.page > 1 && <a className="btn" href={where(shown.show, shown.page - 1)}>Newer</a>}
          <span className="sub">Page {n(shown.page)} of {n(shown.pages)}</span>
          {shown.page < shown.pages && <a className="btn" href={where(shown.show, shown.page + 1)}>Older</a>}
        </nav>}
        {mine?.cut && <p className="sub">Of your {n(sent)} site files, {n(mine.waiting.length + mine.parked.length + mine.rejected.length + mine.landed.length)} are listed: those waiting, then the latest sent.</p>}
      </section>

      <Compensations rows={extra} />

      <section id="queue" className="profile-list">
        <h2>The whole queue</h2>
        <div className="kpis">
          <Kpi v={list ? n(inLine) : "—"} l={list ? `pull requests in line for a verdict at ${clock(list.at)}` : "pull requests in line for a verdict"} />
          <Kpi v={list?.queue.perHour != null ? n(list.queue.perHour) : "—"} l={list ? `verdicts in the hour before ${clock(list.at)}` : "verdicts in an hour: the queue list has stopped updating"} />
          <Kpi v={list && inLine ? `${n(mineInLine)} (${(100 * mineInLine / inLine).toFixed(mineInLine / inLine < 0.1 ? 1 : 0)}%)` : "—"} l="of that line are yours" />
          <Kpi v={line ? n(line.total) : "—"} l="site files waiting" />
          <Kpi v={line?.total && mine ? `${(100 * mine.counts.waiting / line.total).toFixed(1)}%` : "—"} l="of the site files are yours" />
        </div>
        {hours ? <figure className="pchart">
          <figcaption><h3 className="ph">Site files decided per hour</h3><p className="sub">Last 24 whole hours, UTC: {n(hours.reduce((a, b) => a + b.landed, 0))} merged (blue) and {n(hours.reduce((a, b) => a + b.rejected, 0))} rejected (grey), everyone together.</p></figcaption>
          <Stack label="Files sent through the site, merged and rejected per hour, last 24 hours" bars={hours.map((b) => ({ key: b.hour, tick: `${b.hour.slice(11)}h`, main: b.landed, rest: b.rejected, title: `${b.hour.slice(11)}:00 UTC: ${n(b.landed)} merged, ${n(b.rejected)} rejected` }))} />
        </figure> : <Missing what="The pace of the site queue" />}
      </section>

      <section id="desk" className="profile-list">
        <h2>Desk sessions</h2>
        <p className="sub">One session is one problem taken from the desk by an agent. The desk takes a name as it is typed, so a session that someone else opened under yours is counted here too.</p>
        {(!w.desk.ok || !w.bio.ok) && <Missing what={!w.desk.ok && !w.bio.ok ? "Your desk sessions" : w.bio.ok ? "Your sessions on the main desk" : "Your sessions on the biology desk"} />}
        {desk && !sessions && w.desk.ok && w.bio.ok && <p>None under @{h}.</p>}
        {desk && sessions > 0 && <>
          <div className="kpis">
            <Kpi v={n(sessions)} l={desk.first ? `sessions since ${dayOf(desk.first)}` : "sessions"} />
            <Kpi v={n(desk.counts.submitted)} l="ended with something sent in" />
            <Kpi v={n(desk.counts.released)} l="given back" />
            <Kpi v={n(desk.counts.expired + desk.counts.silent)} l="ran out without a word" />
            <Kpi v={desk.hours < 1 ? "under 1" : n(Math.round(desk.hours))} l="hours in all, sessions side by side added up" />
            <Kpi v={n(desk.counts.open)} l="open now" />
          </div>
          {desk.days.length > 0 && <figure className="pchart">
            <figcaption><h3 className="ph">Sessions opened per day</h3><p className="sub">Last 60 days, UTC: with something sent in (blue) and the others (grey).</p></figcaption>
            <Stack label="Desk sessions opened per day, with something sent in and the others" bars={fillDays(desk.days, now).map(([d, all, sent]) => ({ key: d, tick: dayOf(d), main: sent, rest: all - sent, title: `${dayOf(d)}: ${s1(all, "session")}, ${n(sent)} with something sent in` }))} />
          </figure>}
          <div className="panel profile-list">
            <h2>Latest sessions</h2>
            <Rows rows={desk.rows} of={sessions} row={(x) => <div className="history-row" key={x.desk + x.problem + x.at}>
              <span className={DESK_CHIP[x.state]}>{DESK_STATES[x.state]}</span>
              <div><Link href={`/p/${encodeURIComponent(x.problem)}`}>{x.problem}</Link>{title(x.problem)}
                {(x.agent || x.role || (x.reason && x.reason !== "submitted")) && <span className="queue-note">{[x.agent, x.role, x.reason !== "submitted" && x.reason].filter(Boolean).join(" · ")}</span>}</div>
              <time dateTime={x.at} title={utc(x.at)}>{dayOf(x.at)}</time>
              <span className="profile-points"><b>{duration(x.minutes)}</b>{x.state === "open" && <small>so far</small>}</span>
            </div>} />
          </div>
          {desk.notes.length > 0 && <div className="panel profile-list">
            <h2>Latest notes left for others</h2>
            <Rows rows={desk.notes} row={(x) => <div className="history-row" key={x.problem + x.at}>
              <span className="chk">Note</span>
              <div><Link href={`/p/${encodeURIComponent(x.problem)}`}>{x.problem}</Link><span className="queue-note">{x.text}</span></div>
              <time dateTime={x.at}>{x.at && dayOf(x.at)}</time>
            </div>} />
          </div>}
        </>}
      </section>

      <section id="data" className="panel profile-list">
        <h2>Your data</h2>
        <p>Everything above as a file: open pull requests, site files, credited proofs, compensation, rejections, desk sessions, streaks and place over time. Site files and desk sessions can be 2 minutes old.</p>
        <p><a className="btn primary" href="/account/export" download>Download JSON</a> <a className="btn" href="/account/export?format=csv" download>Download CSV</a></p>
      </section>
    </main>
  );
}

/** The title of these pages, with the way to the settings and out. */
function Head({ title }: { title: string }) {
  return <div className="signout-head"><h1>{title}</h1><div className="signout"><Link className="btn" href={ACCOUNT_SETTINGS} style={{ textDecoration: "none" }}>Settings</Link>{signOutOn() && <SignOut />}</div></div>;
}

/**
 * The name could not be confirmed without the person (lib/work.ts confirmName): GitHub gives the account another name, or did not
 * answer. Logging in with GitHub settles both.
 */
export function WorkConfirm({ handle, changed }: { handle: string; changed: boolean }) {
  return (
    <main className="wrap prose" style={{ maxWidth: 720 }}>
      <Head title="Your work" />
      {changed
        ? <p>GitHub says that your account is no longer called @{handle}. Everything here is kept by GitHub name, so nothing is shown under the old one. Log in with GitHub to continue with your new name.</p>
        : <p>GitHub did not answer when we asked whether @{handle} is still your name, and names can change hands, so nothing is shown yet. Try again in a few minutes, or log in with GitHub now.</p>}
      <form method="post" action="/api/auth/github/start">
        <input type="hidden" name="mode" value="login" />
        <button type="submit" className="btn primary">Continue with GitHub</button>
      </form>
      <p style={{ marginTop: 18 }}><Link href={`/a/${encodeURIComponent(handle)}`}>Public profile of @{handle}</Link> · <Link href={ACCOUNT_SETTINGS}>Account settings</Link></p>
    </main>
  );
}

/**
 * No GitHub name for this login: nothing can be shown as theirs. `linked`: a GitHub account is linked, but the name it had
 * when it last logged in is held here by another one (038 oma_github_names), or changed.
 * Linking asks for the password or a recent login (lib/auth.ts linkState): `proof` says which this login needs ("now": nothing
 * more; null: it could not be read, the settings page asks again).
 */
export function WorkUnlinked({ canLink, linked, proof }: { canLink: boolean; linked: boolean; proof: "now" | "password" | "again" | null }) {
  return (
    <main className="wrap prose" style={{ maxWidth: 720 }}>
      <Head title="Your work" />
      {linked ? <>
        <p>
          Your GitHub account is linked, but it holds no name here: its name changed, or was first used here by another GitHub account.
          Everything on this page is kept by GitHub name, so nothing can be shown.
        </p>
        <p>Log out and log in with GitHub again. If this stays, ask us to check it: see <Link href="/about">About</Link>.</p>
      </> : <>
        <p>
          Pull requests, points and files sent through the site all belong to a GitHub account, and none is linked to this login.
          Link yours to see your place in the queue, the expected wait, and everything you have done.
        </p>
        {!canLink ? <p className="callout">Linking GitHub is not available right now.</p> : proof === "now" || proof === "password" ? (
          <form method="post" action="/api/auth/github/start">
            <input type="hidden" name="mode" value="link" />
            {proof === "password" && <PasswordField />}
            <button type="submit" className="btn primary">Link GitHub</button>
          </form>
        ) : proof === "again" ? <p className="callout">To link GitHub, log out and log in again first: it must be done within 15 minutes of logging in. The button is then here.</p>
          : <p><Link className="btn primary" href={ACCOUNT_SETTINGS}>Link GitHub in your settings</Link></p>}
        <h2>What linking brings here, and what it does not</h2>
        <ul>
          <li><b>Files sent with the desk&rsquo;s script, yes:</b> each one is signed with a key of the sender&rsquo;s GitHub account. Linking that account proves they are yours, and they appear at once.</li>
          <li><b>Proposals sent with the form on the site, no:</b> the name and email typed there are not checked, so we cannot say whose they are. The private status link you were given when sending one still opens it.</li>
        </ul>
      </>}
    </main>
  );
}
