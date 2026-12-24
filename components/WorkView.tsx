import type { ReactNode } from "react";
import Link from "@/components/Link";
import ProfileCharts, { Axes, Both, HBars, niceTicks } from "@/components/ProfileCharts";
import { certPdf, Compensations } from "@/components/ProfileHistory";
import { info } from "@/components/ProfileView";
import { getProblem, settledEntry } from "@/lib/catalog";
import { dayT, fit, N, num, ta, tr, tx } from "@/lib/i18n";
import { sentences } from "@/lib/opswords";
import { followSwitch } from "@/lib/followcore";
import { statementUnderReview } from "@/lib/outcome";
import { profileStats, topBars } from "@/lib/profilestats";
import Footprint from "@/components/Footprint";
import { mailReady } from "@/lib/accountmail";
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

/** The work of a signed-in person, from its data (lib/work.ts). Whose page it is, the way out and the settings are in app/account/work/page.tsx. */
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
const CHIP: Record<Group, string> = { turn: N("In line"), check: N("Check"), review: N("Review"), blocked: N("Blocked"), held: N("Waiting"), proved: N("Proved"), fix: N("Rejected"), close: N("Rejected") };
/** The sentences lib/workcore.ts and lib/waitcore.ts put together, as they come out most often. Another one is shown in English. */
const TIMES = [
  N("No verdict was given in the last hour: it keeps its place until the merger goes on."), N("Verdict expected by now, from the list of {time} UTC."), N("Verdict about {a} to {dur} after {time} UTC."), N("Verdict up to about {dur} after {time} UTC."), N("Verdict about {dur} after {time} UTC."),
  N("No merge is expected."), N("No merge is expected, unless yours is shorter."), N("Waiting for you: push a fix."), N("Waiting for you, if that is something to fix."), N("When someone has read it: no date is set."), N("When that review ends: no date is set."), N("Its check is running."),
  N("When that file is on main."), N("When its check ends."), N("No date is known."), N("The pace could not be read just now."), N("Reload in a few minutes."), N("Up to about 1 hour, or it goes back in line."),
  N("About {a} to {dur}, if GitHub shows no conflict on it."), N("Up to about {dur}, if GitHub shows no conflict on it."), N("About {dur}, if GitHub shows no conflict on it."), N("About {a} to {dur}."), N("Up to about {dur}."), N("About {dur}."),
];
const WHYS = [
  N("In line for its check, then its merge."), N("Our checking server accepted it. It still waits for its last check and the merge."), N("A checking server has it now."), N("Lean is checking it now. The merger then takes it in turn."), N("Its check is done. The merger takes it in turn: about #{n} of {n1}."),
  N("It is marked for a person to read before it can be merged."), N("Its last try ended on our side with no answer. It is tried again. Nothing for you to do."), N("The statement or reduction it needs is not on main, and no open pull request brings it. It has to be sent first."),
  N("The queue list could not be read just now."), N("The list has no result for it."), N("Most often its check never started, or ended on our side with no answer: it is then run again in turn."), N("It is the next one."), N("Up to about {n} are checked before it."), N("About {n} to {n1} are checked before it."),
  N("With a conflict on GitHub it is not checked: update it from main."), N("If it adds the statement, that is on main already and no second one is taken."), N("Just opened: no word of its check yet."), N("If GitHub does not start it, we run it in turn."),
  N("Set aside: its check ran out of memory."), N("Set aside: its file ({n} lines) is too long for the memory of our machines."), N("That says nothing about your proof."), N("It is tried again alone, once a week."), N("No points recorded for it"), N("No points of its own"), N("Its points could not be read just now"), N("Credit on its way"), N("Credit on hold"), N("Credit withheld: no points"), N("Credit refused: no points"), N("No reason recorded"),
];
const STATE = [N("Merged"), N("Disproof merged"), N("In line for a verdict"), N("Waiting for a check"), N("Waiting for a person"), N("Blocked by another pull request"), N("Waiting for its check or its turn"), N("Already proved meanwhile"), N("Rejected, still open"), N("Rejected, nothing to fix"),
  N("Site file, waiting"), N("Site file, rejected"), N("Site file, rejected, nothing to fix"), N("Site file, set aside"), N("Opened"), N("Rejected"), N("Received"), N("All"), N("Waiting")];
const ABOUT = [N("The check is done. The merger takes them roughly oldest first (failed ones go earlier) and merges or rejects each one."), N("Lean has not finished with these yet. A pass puts them in line for a verdict."), N("Marked for a manual review."), N("These cannot merge before the one they depend on."),
  N("Not in line for a verdict yet. Each line says why, then about how long."), N("Someone's file was merged first. Each line says what that means for yours."), N("Push a fix to the same pull request."), N("A file merged first settles these. Only a clearly shorter proof can still replace the one on main. If yours was opened before that one was merged, leave it open."),
  N("Only pull requests whose title is a problem id are listed. Others, such as [batch] ones, are not shown here even when they are open.")];
const DESK = [N("Open now"), N("Sent in"), N("Given back"), N("Ran out"), N("Solved meanwhile"), N("No sign of life"), N("Proof"), N("Statement"), N("Reduction"), N("Step"), N("File")];
/** The reasons lib/workcore.ts tells apart. */
export const REASONS = [N("A replacement has to keep the earlier credit lines"), N("Not merged within 96 hours: can be sent again"), N("Already proved, so it adds nothing"), N("Already proved, and not short enough to replace the proof"), N("What it depends on is not merged"), N("A shorter proof was merged first"),
  N("Someone else's was merged first"), N("Does not compile"), N("Uses an axiom that is not allowed"), N("Its check ran out of time"), N("Format of the file"), N("Another reason")];
/** Whole, or sentence by sentence; with one that is not known, all of it in English: never two languages in one text. */
const Said = ({ text }: { text: string }) => {
  const whole = fit(text, WHYS), each = sentences(text).map((x) => fit(x, WHYS));
  if ("data-t" in whole || !each.every((x) => "data-t" in x)) return <span {...whole} />;
  return <>{each.map((x, i) => <span key={i}>{i > 0 && " "}<span {...x} /></span>)}</>;
};
/** Under the figures. */
const LABELS = [
  N("points"), N("points, still being read"), N("points, not known just now"), N("points, from what could be read just now"), N("points, {n} of them compensation, and {n1} more on hold"), N("points, {n} of them compensation"), N("points, and {n} more on hold"),
  N("of {n} by points"), N("by points"), N("by points, still being read"), N("place not known just now"), N("no place yet: no points"), N("after the first 500 by points"), N("place unavailable"),
  N("credited proofs read so far: some are missing"), N("credited proofs (a later duplicate gives 0 points)"), N("pull requests waiting, titled with a problem id"), N("site files waiting"), N("rejected, still open"),
  N("current streak with a credited proof"), N("longest streak"), N("first proof"), N("usual time from opening to merge, estimated: opening times are taken from pull requests opened around then ({n})"), N("opening to merge: too few to say"), N("opening to merge: unavailable just now"),
  N("usual time from sending a site file to merge (last {n})"), N("site file to merge: too few to say"), N("site file to merge: unavailable just now"), N("problems others solved using your steps"),
  N("pull requests in line for a verdict at {time} UTC"), N("pull requests in line for a verdict"), N("verdicts in the hour before {time} UTC"), N("verdicts in an hour: the queue list has stopped updating"), N("of that line are yours"), N("of the site files are yours"),
  N("sessions"), N("ended with something sent in"), N("given back"), N("ran out without a word"), N("hours in all, sessions side by side added up"), N("open now"),
];
const FIGURES = [N("{n} days"), N("{n} day"), N("under 1"), N("{n}"), N("{dur}")];
/** A sentence with a part of the page it could not read. */
const PARTS = [N("Part of your record"), N("Your record"), N("Your token reports"), N("Your pull requests"), N("Your files sent through the site"), N("The pace of the site queue"), N("Your desk sessions"), N("Your sessions on the main desk"), N("Your sessions on the biology desk")];
const FIRST = 6, MORE = 50;

/** The first rows, and the next ones behind a click. */
function Rows<T>({ rows, row, of }: { rows: T[]; row: (r: T, i: number) => ReactNode; of?: number }) {
  const total = of ?? rows.length;
  return <>
    {rows.slice(0, FIRST).map(row)}
    {rows.length > FIRST && <details>
      <summary {...tx("Show {n} more", { n: Math.min(MORE, rows.length) - FIRST })} />
      {rows.slice(FIRST, MORE).map((r, i) => row(r, i + FIRST))}
      {total > Math.min(MORE, rows.length) && <p className="sub" {...tx("The first {n} of {all}. The file under “Your data” lists more.", { n: Math.min(MORE, rows.length), all: total })} />}
    </details>}
  </>;
}

/** Why, then when, with its links: to GitHub in a new tab, to this site in the same one. */
const Why = ({ time, bits }: { time: string; bits: Bit[] }) => <span className="queue-note">
  {bits.length > 0 && bits.every((b) => typeof b === "string") ? <Said text={plain(bits)} /> : bits.map((b, i) => (typeof b === "string" ? b : <a key={i} href={b.href} {...(b.href.startsWith("https:") ? { target: "_blank", rel: "noreferrer" } : {})}>{b.t}</a>))}{bits.length > 0 && !/[.!?]$/.test(plain(bits)) && "."}{" "}<b {...fit(`${time}.`, TIMES)} />
</span>;

function WaitingRow({ w, listed, now }: { w: Waiting; listed: string; now: number }) {
  const { s, group, say } = w, rejected = group === "fix" || group === "close";
  const open = pendingFor(s.at, now);
  const time = w.wait ? waitText(w.wait, listed, now) : say.time;
  const note = say.why.length ? null : s.blocker ?? (rejected ? s.reason ?? submissionMeaning(s) : null);
  return (
    <div className="history-row">
      <span className={rejected ? "chk bad" : "chk"} {...tx(CHIP[group])} />
      <div>
        <Link href={`/p/${encodeURIComponent(s.id)}`}>{s.id}</Link>
        {s.url && <a href={s.url} target="_blank" rel="noreferrer">PR #{s.pr}</a>}
        {title(s.id)}
        <Why time={time} bits={note ? [note] : say.why} />
      </div>
      <time dateTime={s.at} title={utc(s.at)}>{open ? <span {...fit(`Open ${open.replace(/^pending (for )?/i, "")}`, [N("Open {dur}")])} /> : <><span {...tx("Opened")} /> <span {...dayT(s.at)} /></>}</time>
      <span className="profile-points">
        {group === "turn" && s.place && <b {...(s.queueSize ? tx("#{n} of {all}", { n: s.place, all: s.queueSize }) : tx("#{n}", { n: s.place }))} />}
      </span>
    </div>
  );
}

/** In the first view of the page only (lib/work.ts readWorkSoon): this has not answered yet. */
const Still = ({ what }: { what: string }) => <p className="callout" role="status" {...tx("{word}: not here yet.", { word: what })} />;
function Unread({ what }: { what: string }) {
  return <p className="callout" role="status" {...tx("{word}: could not be read just now. The rest of this page is unaffected; reload in a minute.", { word: what })} />;
}

/** lib/submissions.ts getPrList gives nothing once the merger's list is two hours old. */
const Stopped = () => <p className="callout" role="status" {...tx("The queue list has stopped updating: there is none from the last 2 hours. Your pull requests are not lost, but their places and times cannot be shown until it is renewed; reloading does not help before that.")} />;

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
          {i % every === 0 && <text x={m.l + slot * i} y={H - 8} textAnchor="start" className="tick" {...(/^\d{4}-\d\d-\d\d$/.test(b.key) ? dayT(b.key) : { children: b.tick })} />}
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
      {marks.map((i) => <text key={i} x={x(i)} y={H - 8} textAnchor={i === 0 ? "start" : i === days.length - 1 ? "end" : "middle"} className="tick" {...dayT(days[i])} />)}
      <path d={seen.map((p, k) => `${k ? "L" : "M"}${x(p.i).toFixed(1)},${y(p.r).toFixed(1)}`).join("")} className="line" />
      {seen.map((p) => <circle key={p.i} cx={x(p.i)} cy={y(p.r)} r="7" className="hit"><title>{`${dayOf(days[p.i])}: #${n(p.r)} of ${n(people[p.i])}`}</title></circle>)}
      <circle cx={x(last.i)} cy={y(last.r)} r="4.5" className="end" />
    </svg>
  );
}

const Kpi = ({ v, l }: { v: ReactNode; l: string | ReturnType<typeof tx> }) => <div className="kpi"><div className="n" {...(typeof v === "string" && /[a-z\d]/.test(v) ? fit(v, FIGURES) : { children: v })} /><div className="l" {...(typeof l === "string" ? fit(l, LABELS) : l)} /></div>;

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
      <span className={CHIP_OF[r.show]}>{r.show === "merged" ? "✓ " : ""}<span {...fit(SHOWS[r.show], STATE)} /></span>
      <div>
        <Link href={`/p/${encodeURIComponent(r.id)}`}>{r.id}</Link>
        {r.url && r.pr && <a href={r.url} target="_blank" rel="noreferrer">PR #{r.pr}</a>}
        {r.url && !r.pr && /^\/r\/\d+$/.test(r.url) && <a href={r.url} {...tx("Receipt #{q}", { q: r.url.slice(3) })} />}
        {r.show === "merged" && (r.key.startsWith("c") || /\.R\d{1,2}$/.test(r.id)) && certPdf(r.id, h)}
        {title(r.id)}
        {(r.state !== "Merged" || r.note || r.wait) && <span className="queue-note">{r.state !== "Merged" && <span {...fit(r.state, STATE)} />}{r.note && <>{r.state !== "Merged" && ". "}<Said text={r.note.slice(0, 400)} /></>}{r.wait && <>{/[.!?]$/.test(r.note ?? "") ? " " : ". "}<b {...fit(`${r.wait}.`, TIMES)} /></>}</span>}
      </div>
      <time dateTime={r.at} title={r.at && utc(r.at)}><span {...fit(r.when, STATE)} /> {r.at && <span {...dayT(r.at)} />}</time>
      <span className="profile-points">
        {r.points !== null ? <><b>{r.points ? "+" : ""}<span {...num(r.points)} /> <span {...tx("pts")} /></b>{r.held > 0 && <small {...tx("{n} on hold", { n: r.held })} />}</>
          : r.place && r.show === "waiting" ? <><b {...(r.of ? tx(r.pr ? "#{n} of {all}" : "about #{n} of {all}", { n: r.place, all: r.of }) : tx(r.pr ? "#{n}" : "about #{n}", { n: r.place }))} /></>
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
  const sum = w.ranks.ok ? w.ranks.value.points?.[h.toLowerCase()] : undefined; // (from everybody's credited proofs, also past the end of the board)
  const extraPoints = (p?.compensation ?? []).reduce((a, c) => a + c.points, 0);
  const points = part ? Math.max(own ?? 0, onBoard?.points ?? 0, sum === undefined ? 0 : sum + extraPoints) : own ?? onBoard?.points ?? 0;
  const known = (read && !part) || (full && !!onBoard); // (read in part and not on the board, which stops at 500 people: the sum may be too low, so none is given; lib/work.ts says when it is whole)
  const apart = boardNames(h, board).slice(1);
  const extra = p?.compensation ?? [];
  const held = [...proofs, ...extra].reduce((a, s) => a + (s.held ?? 0), 0);
  const history = w.ranks.ok ? w.ranks.value.ranks[h.toLowerCase()] : undefined;

  const accepted = items.filter((s) => s.state === "accepted" && s.pr);
  const open = list ? openingRows(list.prs) : [];
  const took = accepted.map((s) => { const o = openedAt(open, s.pr!); return o === null ? -1 : (Date.parse(s.at) - o) / 60_000; }).filter((m) => m >= 0);
  const siteTook = mine?.landedMinutes ?? [];
  const fix = [...by("fix"), ...by("close")];
  const reasons = reasonCounts([...fix.map((x) => x.s.reason ?? ""), ...(mine?.rejected ?? []).map((r) => r.reason ?? "")]);
  const byField = topBars(pointsBy(proofs, (s) => info(s.problem_id).fields[0] ?? N("No field listed")), 7, N("Other fields"));
  const KIND: Record<string, string> = { step: N("Reduction steps"), known: N("Known results"), warmup: N("Warm-ups"), open: N("Open problems"), pending: N("Open, statement in review"), misstated: N("Mis-stated formal versions") };
  const byKind = topBars(pointsBy(proofs, (s) => KIND[info(s.problem_id).outcome] ?? N("Other")), 7);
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
    <>
      <div className="kpis">
        <Kpi v={known ? n(points) : "—"} l={!known ? late ? "points, still being read" : "points, not known just now" : [part ? late ? "points, still being read" : "points, from what could be read just now" : "points", extraPoints > 0 && `${n(extraPoints)} of them compensation`, held > 0 && `and ${n(held)} more on hold`].filter(Boolean).join(", ")} />
        <Kpi v={at.place ? `${at.about ? "~" : ""}#${n(at.place)}` : "—"} l={at.place ? `${at.of ? `of ${n(at.of)} ` : ""}by points` : at.place === 0 ? points > 0 || part || !(read || onBoard) ? late ? "by points, still being read" : "place not known just now" : "no place yet: no points" : at.past ? "after the first 500 by points" : late ? "by points, still being read" : "place unavailable"} />
        <Kpi v={read ? n(proofs.length) : "—"} l={part ? "credited proofs read so far: some are missing" : "credited proofs (a later duplicate gives 0 points)"} />
        <Kpi v={list && w.subs.ok ? n(waiting.length - fix.length) : "—"} l="pull requests waiting, titled with a problem id" />
        <Kpi v={mine ? n(mine.counts.waiting) : "—"} l="site files waiting" />
        <Kpi v={list && w.subs.ok ? n(fix.length) : "—"} l="rejected, still open" />
      </div>

      {apart.length > 0 && <p className="sub" {...tx("Also on the board as {names}: the name was typed another way there, and is counted apart.", { names: apart.map((r) => `@${r.handle} (${n(r.points)})`).join(", ") })} />}

      <nav className="section-links" {...ta("aria-label", "Sections")}>
        <a className="btn" href="#done" {...tx(begin ? "Begin" : "What you did")} />
        <a className="btn" href="#waiting" {...tx("Waiting")} />
        <a className="btn" href="#proofs" {...tx("All your proofs")} />
        <a className="btn" href="#queue" {...tx("The queue")} />
        <a className="btn" href="#desk" {...tx("Desk sessions")} />
        <a className="btn" href="#data" {...tx("Your data")} />
        {mailReady() && <a className="btn" href="#email" {...tx("Email")} />}
        <Link className="btn" href={`/a/${encodeURIComponent(h)}`} {...tx("Public profile")} />
        <a className="btn" href="/track" {...tx("Track submission")} />
        {followSwitch() && <a className="btn" href="/account/following" {...tx("Following")} />}
      </nav>
      {late && <p className="sub" role="status" {...tx("Some parts are still being read: they fill in by themselves in a few seconds, times and places included.")} />}

      <section id="done" className="profile-list">
        {begin ? <div className="panel">
          <h2 {...tx("Welcome")} />
          <p {...tx("No proof is credited to @{handle} yet. To begin:", { handle: h })} />
          <ol>
            <li {...tr("<a>Connect your agent</a>: one text to copy.", { a: "/join" })} />
            <li {...tr("It takes a problem and sends its proof under your GitHub name. You can also <a>choose a problem</a> yourself.", { a: "/#problems" })} />
            <li {...tx("Come back here: where your work stands, then your points and your charts.")} />
          </ol>
          <p><Link className="btn primary" href="/join" {...tx("Connect your agent")} /></p>
        </div> : <>
        <h2 {...tx("What you did")} />
        {!w.profile.ok || !w.profile.value.complete ? <Missing what={proofs.length ? "Part of your record" : "Your record"} /> : null}
        {p && <div className="kpis">
          <Kpi v={run.current ? s1(run.current, "day") : "—"} l="current streak with a credited proof" />
          <Kpi v={run.longest ? s1(run.longest, "day") : "—"} l="longest streak" />
          <Kpi v={proofs[0] ? <span {...dayT(proofs[0].created_at)} /> : "—"} l="first proof" />
          <Kpi v={took.length >= 5 ? duration(median(took)!) : "—"} l={took.length >= 5 ? `usual time from opening to merge, estimated: opening times are taken from pull requests opened around then (${n(took.length)})` : `opening to merge: ${list && w.subs.ok && w.subs.value.ledger ? "too few to say" : "unavailable just now"}`} />
          <Kpi v={siteTook.length >= 5 ? duration(median(siteTook)!) : "—"} l={siteTook.length >= 5 ? `usual time from sending a site file to merge (last ${n(siteTook.length)})` : `site file to merge: ${mine ? "too few to say" : "unavailable just now"}`} />
          <Kpi v={n(helped.length)} l="problems others solved using your steps" />
        </div>}
        {stats && (proofs.length > 0 || p!.events.length > 0) && <ProfileCharts s={stats} handle={h} own light />}
        {!proofs.length && w.profile.ok && w.profile.value.complete && <p {...tx("No credited proof yet.")} />}
        {proofs.length > 0 && <div className="pdash-2" style={{ marginTop: 16 }}>
          <figure className="pchart">
            <figcaption><h3 className="ph" {...tx("Place by points")} /><p className="sub" {...tx("Rebuilt from the credited proofs as they stand today; compensation points are not in it, so it can differ from the board.")} /></figcaption>
            {!w.ranks.ok ? <p {...tx(late ? "Not here yet." : "Unavailable just now.")} /> : !history?.some((r) => r > 0) ? <p {...tx(points > 0 ? "Not known just now." : "No points yet.")} />
              : <Both lg={<RankSvg days={w.ranks.value.days} people={w.ranks.value.people} ranks={history} W={520} H={230} />}
                  sm={<RankSvg days={w.ranks.value.days} people={w.ranks.value.people} ranks={history} W={340} H={210} />} />}
          </figure>
          <figure className="pchart">
            <figcaption><h3 className="ph" {...tx("Why work was rejected")} /><p className="sub"><span {...(list && w.subs.ok ? tx(fix.length === 1 ? "{n} open pull request" : "{n} open pull requests", { n: fix.length }) : tx("Open pull requests unavailable"))} /> · <span {...(mine ? tx(mine.rejected.length === 1 ? "{n} rejected site file" : "{n} rejected site files", { n: mine.rejected.length }) : tx("site files unavailable"))} />. <span {...tx("Closed pull requests are not kept in the list.")} /></p></figcaption>
            {reasons.length ? <HBars bars={topBars(new Map(reasons.map((r) => [r.reason, r.n])), 7, N("Other reasons"))} unit="file" /> : <p {...tx(list && w.subs.ok && mine ? "Nothing rejected in these records." : "Unavailable just now.")} />}
          </figure>
          <figure className="pchart">
            <figcaption><h3 className="ph" {...tx("Points by field")} /><p className="sub" {...tx("Primary field of each problem.")} /></figcaption>
            {byField.length ? <HBars bars={byField} unit="point" /> : <p {...tx("No points yet.")} />}
          </figure>
          <figure className="pchart">
            <figcaption><h3 className="ph" {...tx("Points by kind")} /><p className="sub" {...tx("What each credited proof counts as.")} /></figcaption>
            {byKind.length ? <HBars bars={byKind} unit="point" /> : <p {...tx("No points yet.")} />}
          </figure>
          {full && board.length > 1 && <figure className="pchart">
            <figcaption><h3 className="ph" {...tx("The whole board")} /><p className="sub"><span {...tx("{n} scores, from highest to lowest.", { n: board.length })} />{onBoard && <>{" "}<span className="light-only" {...tx("The dark bar is yours.")} /><span className="dark-only" {...tx("The bright bar is yours.")} /></>}</p></figcaption>
            <BoardSvg scores={board.map((r) => r.points)} mine={onBoard ? board.indexOf(onBoard) : -1} />
          </figure>}
          {!!p?.events.length && <figure className="pchart">
            <figcaption><h3 className="ph" {...tx("Recent activity")} /><p className="sub" {...tx("UTC. Green dots are checked proofs, small dots the other events of the desk.")} /></figcaption>
            <EventsSvg events={p.events} />
          </figure>}
        </div>}
        {proofs.length > 0 && <div className="panel profile-list">
          <h2 {...tx("Your problems on the map")} />
          <Footprint touched={onMap(p?.events.map((e) => e.problem_id) ?? [])} solved={onMap(proofs.map((s) => s.problem_id))} />
        </div>}

        {helped.length > 0 && <div className="panel profile-list">
          <h2 {...tx("Solved by others with your steps")} />
          <Rows rows={helped} row={(c) => <div className="history-row" key={c.problem_id}>
            <span className="chk" {...tx("Step")} />
            <div><Link href={`/p/${encodeURIComponent(c.problem_id)}`}>{c.problem_id}</Link>{title(c.problem_id)}</div>
            <time dateTime={c.created_at} {...dayT(c.created_at)} />
            <span className="profile-points"><small {...tx("finished by @{handle}", { handle: c.lead })} /></span>
          </div>} />
        </div>}

        <div className="panel profile-list">
          <h2 {...tx("Tokens you shared")} />
          {!w.tokens.ok ? <Missing what="Your token reports" /> : tokens.length
            ? <p {...tx(tokens.length === 1 ? "{in} in and {out} out, over {n} problem." : "{in} in and {out} out, over {n} problems.", { n: tokens.length, in: tokens.reduce((a, t) => a + t.input, 0), out: tokens.reduce((a, t) => a + t.output, 0) })} />
            : <p {...tr("None. Sharing them is optional: <a>how it works</a>.", { a: "/live/tokens" })} />}
        </div>
        </>}
      </section>

      <section id="waiting" className="panel profile-list">
        <h2 {...tx("Pull requests waiting")} />
        {!list ? <Stopped /> : !w.subs.ok ? <Missing what="Your pull requests" /> : <>
          <p className="sub" {...tx(fresh ? "List of {time}, renewed about every 15 minutes." : "List of {time}, renewed about every 15 minutes. It is late, so the times are rougher.", { time: utc(list.at) })} />
          <p className="sub" {...fit(UNLISTED, ABOUT)} />
          {!waiting.length && <p {...tx("None of yours is listed.")} />}
          {GROUP_KEYS.filter((g) => by(g).length).map((g) => (
            <div key={g} id={`w-${g}`} style={{ marginTop: 18 }}>
              <h3 className="ph"><span {...fit(GROUPS[g].label, STATE)} /> · <span {...num(by(g).length)} /></h3>
              <p className="sub"><span {...fit(GROUPS[g].about, ABOUT)} />{g === "close" && <> <Link href="/#problems" {...tx("Find another problem")} /></>}</p>
              <Rows rows={by(g)} row={(x) => <WaitingRow key={x.s.pr} w={x} listed={list.at} now={now} />} />
            </div>
          ))}
          {waiting.length > fix.length && <details><summary {...tx("Where the times come from")} />
            <p {...tx("They are ranges worked out from the last measured pace, wide on purpose, and never a promise: the pace changes from hour to hour. Merged means it passed; a pull request that does not pass is refused at the same moment.")} />
            <ul>
              <li><b {...tx("In line for a verdict:")} /> <span {...(list.queue.perHour == null ? tx("your place divided by the verdicts of the hour before {time}, from half to three times that.", { time: clock(list.at) }) : tx(list.queue.perHour === 1 ? "your place divided by the {n} verdict of the hour before {time}, from half to three times that." : "your place divided by the {n} verdicts of the hour before {time}, from half to three times that.", { n: list.queue.perHour, time: clock(list.at) }))} /></li>
              <li><b {...tx("To be checked again:")} /> <span {...tx("those before you divided by the number we check an hour, up to one and a half times that and two hours, the far end never under a day.")} />{" "}
                <span {...(!w.recheck.ok ? tx("That number is not readable just now.") : w.recheck.value.round > 0 ? tx("We check {n} an hour now.", { n: w.recheck.value.round }) : tx("They are paused now, so the time shown is counted from their restart, at the {n} an hour we plan.", { n: PLANNED_ROUND }))} />{" "}
                <span {...tx("We do not see which ones GitHub finds in conflict, so the number before you is a range.")} />
                {w.recheck.ok && w.recheck.value.aside.length > 0 && <>{" "}<span {...tx(w.recheck.value.aside.length === 1 ? "{n} pull request is set aside for a machine with more memory." : "{n} pull requests are set aside for a machine with more memory.", { n: w.recheck.value.aside.length })} /></>}</li>
            </ul>
          </details>}
        </>}
      </section>

      <section id="site-files" className="panel profile-list">
        <h2 {...tx("Files sent through the site")} />
        {!mine ? <Missing what="Your files sent through the site" /> : sent === 0
          ? <p {...tx("None received from @{handle}. Files sent with the desk's script and signed with a key of this GitHub account appear here.", { handle: h })} />
          : <>
            <p className="sub">
              <span {...tx("{n} waiting", { n: mine.counts.waiting })} /> · <span {...tx("{n} merged", { n: mine.counts.landed })} /> · <span {...tx("{n} rejected", { n: mine.counts.rejected })} />
              {mine.counts.parked > 0 && <> · <span {...tx("{n} set aside", { n: mine.counts.parked })} /></>}
              {mine.counts.owed > 0 && <> · <span {...tx("{n} merged, credit on its way", { n: mine.counts.owed })} /></>}
              {mine.counts.held > 0 && <> · <span {...tx("{n} merged, credit on hold", { n: mine.counts.held })} /></>}
              {mine.counts.withheld > 0 && <> · <span {...tx("{n} merged, credit withheld", { n: mine.counts.withheld })} /></>}
              {mine.counts.refused > 0 && <> · <span {...tx("{n} merged, credit refused", { n: mine.counts.refused })} /></>}
            </p>
            {mine.waiting.length > 0 && <p className="sub">
              <span {...(hours && line ? tx("Times are ranges from the files decided in the last 24 hours (about {n} an hour, {m} of them merged) and the {files} waiting.", { n: Math.round(hours.reduce((a, b) => a + b.landed + b.rejected, 0) / hours.length), m: Math.round(hours.reduce((a, b) => a + b.landed, 0) / hours.length), files: line.total }) : tx("Times are ranges from the files decided in the last 24 hours and those waiting."))} />{" "}
              <span {...tx("The order is not strictly first come, first served (each person has a share), so a newer file can go first. The place counts files received before yours.")} />
              {siteTook.length >= 5 && <>{" "}<span {...tx("Your last {n} merged files took {dur} from sending to merge (half of them less).", { n: siteTook.length, dur: duration(median(siteTook)!) })} /></>}
            </p>}
            <Rows rows={mine.waiting} of={mine.counts.waiting} row={(f) => {
              const l = fileLabel(f.path), say = saysFile(f, ctx);
              return <div className="history-row" key={f.seq}>
                <span className="chk" {...fit(l.kind, DESK)} />
                <div><a href={`/r/${f.seq}`}>{l.id}</a><Why time={say.time} bits={say.why} /></div>
                <time dateTime={f.at} title={utc(f.at)}><span {...tx("Received")} /> <span {...dayT(f.at)} /></time>
                <span className="profile-points">{line ? <><b {...tx("about #{n}", { n: sitePlace(line, f.seq) })} /><small {...tx("of {n} by date received", { n: line.total })} /></> : <small {...tx("Place unavailable")} />}</span>
              </div>;
            }} />
          </>}
      </section>

      <section id="proofs" className="panel profile-list">
        <h2 {...tx("All your proofs")} />
        <p className="sub" {...tx("Every proof, disproof, statement and step sent, with where each one stands, whatever became of its credit. Newest first. Pull requests closed without a merge are not kept.")} />
        {unread.length > 0 && <p className="sub" role="status"><span {...tx("Not in this list just now:")} /> {unread.map((x, i) => <span key={x}>{i > 0 && ", "}<span {...fit(x, [N("open pull requests"), N("credited proofs"), N("pull requests"), N("merged pull requests"), N("site files"), N("other pull requests")])} /></span>)}.</p>}
        <nav className="section-links" {...ta("aria-label", "Which ones")}>
          {(Object.keys(SHOWS) as Show[]).map((k) => <a key={k} className={k === shown.show ? "btn primary" : "btn"} aria-current={k === shown.show ? "true" : undefined} href={where(k, 1)}><span {...fit(SHOWS[k], STATE)} />{(count(k) > 0 || !unread.length) && <> · <span {...num(count(k))} /></>}</a>)}
        </nav>
        {!shown.total && <p {...tx(unread.length || !list ? "Nothing to show from what could be read." : shown.show === "all" ? "Nothing sent yet." : "None.")} />}
        {shown.rows.map((r) => <ProofLine key={r.key} r={r} h={h} />)}
        {shown.pages > 1 && <nav className="section-links" {...ta("aria-label", "Pages")} style={{ alignItems: "center" }}>
          {shown.page > 1 && <a className="btn" href={where(shown.show, shown.page - 1)} {...tx("Newer")} />}
          <span className="sub" {...tx("Page {page} of {last}", { page: shown.page, last: shown.pages })} />
          {shown.page < shown.pages && <a className="btn" href={where(shown.show, shown.page + 1)} {...tx("Older")} />}
        </nav>}
        {mine?.cut && <p className="sub" {...tx("Of your {all} site files, {n} are listed: those waiting, then the latest sent.", { all: sent, n: mine.waiting.length + mine.parked.length + mine.rejected.length + mine.landed.length })} />}
      </section>

      <Compensations rows={extra} />

      <section id="queue" className="profile-list">
        <h2 {...tx("The whole queue")} />
        <div className="kpis">
          <Kpi v={list ? n(inLine) : "—"} l={list ? `pull requests in line for a verdict at ${clock(list.at)}` : "pull requests in line for a verdict"} />
          <Kpi v={list?.queue.perHour != null ? n(list.queue.perHour) : "—"} l={list ? `verdicts in the hour before ${clock(list.at)}` : "verdicts in an hour: the queue list has stopped updating"} />
          <Kpi v={list && inLine ? `${n(mineInLine)} (${(100 * mineInLine / inLine).toFixed(mineInLine / inLine < 0.1 ? 1 : 0)}%)` : "—"} l="of that line are yours" />
          <Kpi v={line ? n(line.total) : "—"} l="site files waiting" />
          <Kpi v={line?.total && mine ? `${(100 * mine.counts.waiting / line.total).toFixed(1)}%` : "—"} l="of the site files are yours" />
        </div>
        {hours ? <figure className="pchart">
          <figcaption><h3 className="ph" {...tx("Site files decided per hour")} /><p className="sub" {...tx("Last 24 whole hours, UTC: {merged} merged (blue) and {rejected} rejected (grey), everyone together.", { merged: hours.reduce((a, b) => a + b.landed, 0), rejected: hours.reduce((a, b) => a + b.rejected, 0) })} /></figcaption>
          <Stack label="Files sent through the site, merged and rejected per hour, last 24 hours" bars={hours.map((b) => ({ key: b.hour, tick: `${b.hour.slice(11)}h`, main: b.landed, rest: b.rejected, title: `${b.hour.slice(11)}:00 UTC: ${n(b.landed)} merged, ${n(b.rejected)} rejected` }))} />
        </figure> : <Missing what="The pace of the site queue" />}
      </section>

      <section id="desk" className="profile-list">
        <h2 {...tx("Desk sessions")} />
        <p className="sub" {...tx("One session is one problem taken from the desk by an agent. The desk takes a name as it is typed, so a session that someone else opened under yours is counted here too.")} />
        {(!w.desk.ok || !w.bio.ok) && <Missing what={!w.desk.ok && !w.bio.ok ? "Your desk sessions" : w.bio.ok ? "Your sessions on the main desk" : "Your sessions on the biology desk"} />}
        {desk && !sessions && w.desk.ok && w.bio.ok && <p {...tx("None under @{handle}.", { handle: h })} />}
        {desk && sessions > 0 && <>
          <div className="kpis">
            <Kpi v={n(sessions)} l={desk.first ? tx("sessions since {day}", { day: new Date(desk.first).toISOString().slice(0, 10) }) : "sessions"} />
            <Kpi v={n(desk.counts.submitted)} l="ended with something sent in" />
            <Kpi v={n(desk.counts.released)} l="given back" />
            <Kpi v={n(desk.counts.expired + desk.counts.silent)} l="ran out without a word" />
            <Kpi v={desk.hours < 1 ? "under 1" : n(Math.round(desk.hours))} l="hours in all, sessions side by side added up" />
            <Kpi v={n(desk.counts.open)} l="open now" />
          </div>
          {desk.days.length > 0 && <figure className="pchart">
            <figcaption><h3 className="ph" {...tx("Sessions opened per day")} /><p className="sub" {...tx("Last 60 days, UTC: with something sent in (blue) and the others (grey).")} /></figcaption>
            <Stack label="Desk sessions opened per day, with something sent in and the others" bars={fillDays(desk.days, now).map(([d, all, sent]) => ({ key: d, tick: dayOf(d), main: sent, rest: all - sent, title: `${dayOf(d)}: ${s1(all, "session")}, ${n(sent)} with something sent in` }))} />
          </figure>}
          <div className="panel profile-list">
            <h2 {...tx("Latest sessions")} />
            <Rows rows={desk.rows} of={sessions} row={(x) => <div className="history-row" key={x.desk + x.problem + x.at}>
              <span className={DESK_CHIP[x.state]} {...fit(DESK_STATES[x.state], DESK)} />
              <div><Link href={`/p/${encodeURIComponent(x.problem)}`}>{x.problem}</Link>{title(x.problem)}
                {(x.agent || x.role || (x.reason && x.reason !== "submitted")) && <span className="queue-note">{[x.agent, x.role, x.reason !== "submitted" && x.reason].filter(Boolean).join(" · ")}</span>}</div>
              <time dateTime={x.at} title={utc(x.at)} {...dayT(x.at)} />
              <span className="profile-points"><b {...fit(duration(x.minutes), FIGURES)} />{x.state === "open" && <small {...tx("so far")} />}</span>
            </div>} />
          </div>
          {desk.notes.length > 0 && <div className="panel profile-list">
            <h2 {...tx("Latest notes left for others")} />
            <Rows rows={desk.notes} row={(x) => <div className="history-row" key={x.problem + x.at}>
              <span className="chk" {...tx("Note")} />
              <div><Link href={`/p/${encodeURIComponent(x.problem)}`}>{x.problem}</Link><span className="queue-note">{x.text}</span></div>
              <time dateTime={x.at}>{x.at && <span {...dayT(x.at)} />}</time>
            </div>} />
          </div>}
        </>}
      </section>

      <section id="data" className="panel profile-list">
        <h2 {...tx("Your data")} />
        <p {...tx("Everything above as a file: open pull requests, site files, credited proofs, compensation, rejections, desk sessions, streaks and place over time. Site files and desk sessions can be 2 minutes old.")} />
        <p><a className="btn primary" href="/account/export" download {...tx("Download JSON")} /> <a className="btn" href="/account/export?format=csv" download {...tx("Download CSV")} /></p>
      </section>
    </>
  );
}

/**
 * The name could not be confirmed without the person (lib/work.ts confirmName): GitHub gives the account another name, or did not
 * answer. Logging in with GitHub settles both.
 */
export function WorkConfirm({ handle, changed }: { handle: string; changed: boolean }) {
  return (
    <div className="prose account-note">
      {changed
        ? <p {...tx("GitHub says that your account is no longer called @{handle}. Everything here is kept by GitHub name, so nothing is shown under the old one. Log in with GitHub to continue with your new name.", { handle })} />
        : <p {...tx("GitHub did not answer when we asked whether @{handle} is still your name, and names can change hands, so nothing is shown yet. Try again in a few minutes, or log in with GitHub now.", { handle })} />}
      <form method="post" action="/api/auth/github/start">
        <input type="hidden" name="mode" value="login" />
        <button type="submit" className="btn primary" {...tx("Continue with GitHub")} />
      </form>
      <p style={{ marginTop: 18 }}><Link href={`/a/${encodeURIComponent(handle)}`} {...tx("Public profile of @{handle}", { handle })} /></p>
    </div>
  );
}
