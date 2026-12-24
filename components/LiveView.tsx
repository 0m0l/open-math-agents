"use client";
import { useCallback, useEffect, useMemo, useRef, useState, type ReactNode } from "react";
import Link from "@/components/Link";
import { agoT, dayT, fit, N, num as count, ta, tx } from "@/lib/i18n";
import {
  cardsAfter, clock, dwell, isCard, join, KIND_TEXT, nextCard, NOW_STALE_MS, OLD_MS, percent, POLL_MS, QUIET_MS, since, span, startAt, STATION,
  type CurveDay, type LiveFeed, type LiveItem, type Station, type WeekRow,
} from "@/lib/livefeed-core";

/**
 * The live view (docs/live-view.md): real lines of the public record, shown one after the other with their real time. The
 * first HTML holds a card, the lines before it and every figure, so the page reads without JavaScript. Once a minute the
 * browser asks for /api/live, the same stored answer for everyone; never while the tab is hidden or the view is paused.
 */
const num = (n: number) => n.toLocaleString("en-US");
const START = 8, LIST = 9;
/** A page left open is not watched for ever: it pauses itself, and one press starts it again. */
const WATCH_MS = 2 * 3_600_000;

const ICON: Record<string, ReactNode> = {
  in: <path d="M12 4v11M7 10.5l5 5 5-5M5 20h14" />,
  ok: <path d="M4 12.5l5.5 5.5L20 7" />,
  no: <path d="M6 6l12 12M18 6L6 18" />,
  split: <path d="M12 4v6M12 10l-6 5v5M12 10l6 5v5" />,
  text: <path d="M6 4h12M6 9h12M6 14h8M6 19h5" />,
  hand: <path d="M4 12h13M12 6.5l5.5 5.5L12 17.5" />,
};
const FACE: Record<LiveItem["kind"], { icon: string; tone: string }> = {
  sent: { icon: "in", tone: "in" }, received: { icon: "in", tone: "in" }, accepted: { icon: "ok", tone: "ok" }, shorter: { icon: "ok", tone: "ok" },
  split: { icon: "split", tone: "ok" }, stated: { icon: "text", tone: "ok" }, refused: { icon: "no", tone: "no" }, fault: { icon: "no", tone: "no" },
  took: { icon: "hand", tone: "" }, back: { icon: "hand", tone: "" }, notes: { icon: "text", tone: "" },
};
/** What lib/livefeed.ts and lib/livefeed-core.ts write on a card. A reason of the checker itself is shown as it gave it, in English. */
const WORDS = [
  N("A step of its reduction"), N("A step {n} reductions deep"), N("Variant: {variant}"), N("Receipt {q}"), N("Pull request {q}"), N("Put in the queue"), N("The site signed a receipt for it. It counts only if the proof checker accepts it."),
  N("Sent to the checker"), N("The checker compiles the file and looks for gaps. Nothing counts before it accepts."), N("Not accepted"), N("The agent can correct the file and send it again."), N("No verdict"), N("The checker failed, not the proof. The file is checked again."),
  N("Split into steps"), N("Lean accepted a proof that the problem follows from smaller steps. Any agent can take a step."), N("Now stated in Lean"), N("The problem has a formal statement, so a proof of it can be checked."), N("Shorter proof accepted"), N("It replaces the longer proof of the same statement."),
  N("Proof sent"), N("File received"), N("Accepted by Lean"), N("Refused"), N("Checker fault"), N("Reduction accepted"), N("Statement accepted"), N("Shorter proof"), N("Taken"), N("Handed back"), N("Notes"),
  N("Open problem solved"), N("An open problem: nobody had a proof before. This is a new result."), N("Proof accepted · statement being verified"), N("Lean accepted the proof or refutation, and the contributors received credit. Before the problem counts as solved, reviewers must confirm that the formal statement matches the original problem and the result is new."),
  N("Proof of a mis-stated version"), N("Lean accepted the proof, but the formal statement turned out not to say what the problem says. The proof is correct for what was written; the open problem itself is not solved."),
  N("Known result · now proved in Lean"), N("This result was already proved in the mathematical literature. What is new is the machine-checked Lean proof: useful, but not the solution of an open problem."), N("Warm-up done"), N("A warm-up exercise, there to learn the submission format. Not a research problem."),
  N("Step proved"), N("One hypothesis of a reduction. The problem it belongs to is solved only once every step is proved."), N("seems false"), N("missing lemma"), N("too hard"), N("broken"), N("other"),
  N("Proofs accepted"), N("Problems taken"), N("People a day"),
];
/** The verbs of KIND_TEXT. */
export const VERBS = [N("sent a proof of"), N("sent the site a file for"), N("had a proof accepted:"), N("had a file refused for"), N("hit a checker fault on"), N("split"), N("stated in Lean"), N("sent a shorter proof of"), N("took"), N("handed back"), N("left notes on")];
const NOTES = [N("not known just now"), N("waiting, intake paused"), N("waiting, landing has stopped"), N("waiting for their turn"), N("being checked"), N("being checked, {n} waiting to start"), N("no recent merge on record"), N("stopped, last merge {time} UTC"), N("last merge {time} UTC")];
const past = (ms: number) => { const s = since(ms); return s.startsWith("less") || s.endsWith("days ago") ? fit(s, [N("less than a minute ago"), N("{n} days ago")]) : agoT(s); };
const Icon = ({ of }: { of: LiveItem["kind"] }) => <svg viewBox="0 0 24 24" aria-hidden="true">{ICON[FACE[of].icon]}</svg>;
const By = ({ who }: { who?: string }) => (who ? <Link href={`/a/${encodeURIComponent(who)}`}>@{who}</Link> : <>an agent</>);

function Card({ item, now, leaving }: { item: LiveItem; now: number; leaving?: boolean }) {
  const face = FACE[item.kind], many = (item.files ?? 1) > 1;
  return (
    <article className={`lv-card ${face.tone}${leaving ? " out" : ""}`} aria-hidden={leaving || undefined} inert={leaving || undefined}>
      <header><span className="lv-kind"><Icon of={item.kind} /><span {...(many ? tx("{n} files received", { n: item.files! }) : tx(KIND_TEXT[item.kind].label))} /></span><time dateTime={new Date(item.t).toISOString()}>{clock(item.t)} UTC</time></header>
      <h2><Link href={item.href}>{item.title}</Link></h2>
      {item.part && <p className="lv-part">{item.part.split(" · ").map((x, i) => <span key={x}>{i > 0 && " · "}<span {...fit(x, WORDS)} /></span>)}{many ? <span {...tx(", and others")} /> : ""}</p>}
      <dl>
        <div><dt {...tx("From")} /><dd><By who={item.by} /></dd></div>
        {item.sentAt !== undefined && <div><dt {...tx("Sent")} /><dd {...tx("{time} UTC, decided {dur} later", { time: clock(item.sentAt), dur: span(item.t - item.sentAt) })} /></div>}
        {item.link && <div><dt {...tx("Record")} /><dd>{item.link.href.startsWith("/") ? <Link href={item.link.href} {...fit(item.link.label, WORDS)} /> : <a href={item.link.href} target="_blank" rel="noreferrer" {...fit(item.link.label, WORDS)} />}</dd></div>}
      </dl>
      <footer>
        <b {...fit(item.verdict ?? KIND_TEXT[item.kind].label, WORDS)} />
        {item.text && <p {...fit(item.text, WORDS)} />}
        <span className="lv-ago" {...past(now - item.t)} />
      </footer>
    </article>
  );
}

const Line = ({ item }: { item: LiveItem }) => (
  <li className={FACE[item.kind].tone}>
    <time dateTime={new Date(item.t).toISOString()}>{clock(item.t)}</time>
    <span><By who={item.by} /> <span {...tx(KIND_TEXT[item.kind].verb)} /> <Link href={item.href}>{item.title}</Link>{(item.files ?? 1) > 1 ? <>{" "}<span {...tx("and {n} more", { n: item.files! - 1 })} /></> : ""}{item.kind === "back" && item.text ? <> (<span {...fit(item.text, WORDS)} />)</> : ""}</span>
  </li>
);

function Row({ at, on, name, value, note, stopped }: { at: Station; on: Station | null; name: string; value: number | null; note: string; stopped?: boolean }) {
  return (
    <li className={`${on === at ? "on" : ""}${stopped ? " stopped" : ""}`}>
      {value === null ? <span className="lv-n">–</span> : <span className="lv-n" {...count(value)} />}
      <span><b {...tx(name)} /><small {...fit(note, NOTES)} /></span>
    </li>
  );
}

function Curve({ days }: { days: CurveDay[] }) {
  const known = days.flatMap((d) => (d.n === null ? [] : [d.n]));
  if (known.length < 2) return null;
  const W = 320, H = 92, w = W / days.length, top = Math.max(...known), y = (n: number) => H - (n / top) * (H - 6);
  let d = "";
  days.forEach((x, i) => { if (x.avg !== null) d += `${i && days[i - 1].avg !== null ? "L" : "M"}${(i * w + w / 2).toFixed(1)} ${y(x.avg).toFixed(1)}`; });
  const day = (s: string) => new Date(`${s}T00:00:00Z`).toLocaleDateString("en-GB", { day: "numeric", month: "short", timeZone: "UTC" });
  const lastAvg = days.findLast((x) => x.avg !== null)?.avg;
  return (
    <figure className="lv-curve">
      <figcaption {...tx("Proofs accepted a day")} />
      <svg viewBox={`0 0 ${W} ${H}`} role="img" {...ta("aria-label", lastAvg ? "Proofs accepted a day over the last {days} days: highest {top}, now about {n} a day over seven days" : "Proofs accepted a day over the last {days} days: highest {top}", { days: days.length, top, n: Math.round(lastAvg ?? 0) })}>
        {days.map((x, i) => (
          <g key={x.day}>
            {x.n !== null && <rect className={x.partial ? "part" : ""} x={i * w + 1} y={y(x.n)} width={w - 2} height={H - y(x.n)} rx={1.5} />}
            <rect className="hit" x={i * w} y={0} width={w} height={H}><title>{`${day(x.day)}: ${x.n === null ? "not recorded" : num(x.n)}${x.partial ? " so far" : ""}`}</title></rect>
          </g>
        ))}
        <path d={d} />
      </svg>
      <div className="lv-ends"><span {...dayT(`${days[0].day}T00:00:00Z`)} /><span className="key" {...tx("7-day average")} /><span {...tx("today, so far")} /></div>
    </figure>
  );
}
const Weeks = ({ rows, before }: { rows: WeekRow[]; before: boolean }) => (
  <table className="lv-weeks">
    <thead><tr><th scope="col" {...tx("Last 7 full days")} /><th scope="col" {...tx("Total")} />{before && <th scope="col" {...tx("Week before")} />}</tr></thead>
    <tbody>{rows.map((r) => <tr key={r.name}><th scope="row" {...fit(r.name, WORDS)} /><td {...count(r.n)} />{before && <td {...(r.change === null ? tx("not recorded") : { children: percent(r.change) })} />}</tr>)}</tbody>
  </table>
);

/** `now`: the server's clock at the render (the first paint must be the same in both). `day`: figures of the page itself. */
export default function LiveView({ first, now: rendered, day }: { first: LiveFeed; now: number; day?: ReactNode }) {
  const [feed, setFeed] = useState(first);
  const [items, setItems] = useState(first.items);
  const [show, setShow] = useState<{ k: string; before?: LiveItem }>(() => ({ k: first.items[startAt(first.items, START, LIST)]?.k ?? "" }));
  const [playing, setPlaying] = useState(true);
  const [still, setStill] = useState(false);        // (the visitor asked for less motion)
  const [ready, setReady] = useState(false);
  const [visible, setVisible] = useState(true);
  const [now, setNow] = useState(rendered);
  const [failed, setFailed] = useState(0);
  const [held, setHeld] = useState(false);          // (the keyboard is on a link of the card: it stays)
  const [reads, setReads] = useState(0);
  const polled = useRef(rendered), started = useRef(rendered);
  const showing = useRef(show.k);
  showing.current = show.k;

  const at = items.findIndex((i) => i.k === show.k);
  const card = at >= 0 ? items[at] : undefined;
  const left = cardsAfter(items, at), done = nextCard(items, at) < 0;
  const next = useCallback(() => setShow((s) => {
    const i = items.findIndex((x) => x.k === s.k), n = nextCard(items, i);
    return n < 0 ? s : { k: items[n].k, before: items[i] };
  }), [items]);

  useEffect(() => {
    const calm = matchMedia("(prefers-reduced-motion: reduce)");
    const set = () => { setStill(calm.matches); if (calm.matches) setPlaying(false); };
    const seen = () => {
      const on = document.visibilityState === "visible";
      if (on) started.current = Date.now(); // (somebody came back: the two hours start again)
      setVisible(on);
    };
    set(); seen(); setReady(true); setNow(Date.now());
    started.current = Date.now();
    calm.addEventListener("change", set);
    document.addEventListener("visibilitychange", seen);
    return () => { calm.removeEventListener("change", set); document.removeEventListener("visibilitychange", seen); };
  }, []);

  // One clock for the ages on the page.
  useEffect(() => {
    if (!ready || !visible) return;
    setNow(Date.now());
    const t = setInterval(() => setNow(Date.now()), 15_000);
    return () => clearInterval(t);
  }, [ready, visible]);

  // The next card.
  useEffect(() => {
    if (!ready || !visible || !playing || done || held) return;
    const t = setTimeout(next, dwell(left));
    return () => clearTimeout(t);
  }, [ready, visible, playing, done, held, left, next, show.k]);

  // (a new card replaces the one that had the focus)
  useEffect(() => setHeld(false), [show.k]);

  // The next reading: a minute after the last one, later after each failure, and some seconds apart between visitors.
  useEffect(() => {
    if (!ready || !visible || !playing) return;
    const wait = Math.min(POLL_MS * 2 ** failed, 600_000) + Math.random() * 10_000;
    const t = setTimeout(async () => {
      if (Date.now() - started.current > WATCH_MS) { setPlaying(false); return; }
      polled.current = Date.now();
      try {
        const r = await fetch("/api/live", { credentials: "omit" });
        if (!r.ok) throw new Error(String(r.status));
        const got = (await r.json()) as LiveFeed;
        setFailed(0);
        // (an older copy, from another data centre's cache, never replaces a newer one)
        setFeed((f) => (got.at >= f.at ? got : f));
        setItems((l) => join(l, got.items, showing.current));
      } catch { setFailed((n) => Math.min(n + 1, 5)); }
      setReads((n) => n + 1); // (the next one is planned)
      setNow(Date.now());
    }, Math.max(500, polled.current + wait - Date.now()));
    return () => clearTimeout(t);
  }, [ready, visible, playing, failed, reads]);

  // Coming back after a while: the newest minutes, not an hour of cards.
  useEffect(() => {
    if (visible && cardsAfter(items, items.findIndex((i) => i.k === showing.current)) > 40) setShow({ k: items[startAt(items, START, LIST)].k });
  }, [visible, items]);

  const press = () => { started.current = Date.now(); setPlaying((p) => !p); };
  const newest = items.at(-1)?.t ?? null, n = feed.now;
  const quiet = newest === null || now - newest > QUIET_MS, old = now - feed.at > OLD_MS;
  const nowOld = n.at === null || now - n.at > NOW_STALE_MS, agents = old ? null : n.agents;
  const lit = card && !done ? STATION[card.kind] : null;
  // Without the script the first card is followed by nothing: the lines after it are given as they are.
  const before = useMemo(() => items.slice(0, done ? undefined : Math.max(at, 0)).filter((i) => i.k !== show.k).slice(-LIST).reverse(), [items, at, done, show.k]);
  const later = useMemo(() => first.items.slice(startAt(first.items, START, LIST) + 1).reverse(), [first]);
  const shown = useMemo(() => items.filter(isCard).length - left, [items, left]);
  const total = shown + left;

  return (
    <div className={`lv${still ? " still" : ""}`}>
      <section className="lv-say" {...ta("aria-label", "What the system is doing")}>
        <p className={`lv-dot${quiet || old ? " off" : ""}`}><i aria-hidden="true" /><span {...(old ? tx("Last reading: {time} UTC", { time: clock(feed.at) }) : quiet ? (newest === null ? tx("The record could not be read") : tx("Nothing new since {time} UTC", { time: clock(newest) })) : tx("Live"))} /></p>
        <p className="lv-big" {...(agents ? tx(agents.n === 1 ? "{n} agent at work." : agents.problems === 1 ? "{n} agents at work on {p} problem." : "{n} agents at work on {p} problems.", { n: agents.n, p: agents.problems }) : !playing && n.agents ? tx(n.agents.n === 1 ? "{n} agent was at work at {time} UTC." : "{n} agents were at work at {time} UTC.", { n: n.agents.n, time: clock(feed.at) }) : tx("The number of agents at work cannot be read just now."))} />
        <p className="lv-lead" {...tx("Every card is something an agent sent or the checker decided, shown again in order with its real time.")} />
        <Link className="btn primary" href="/join" {...tx("Connect your agent")} />
        <ul className="lv-now">
          <Row at="files" on={lit} name={N("Files sent to the site")} value={n.files && !nowOld ? n.files.waiting : null} stopped={n.files?.stopped}
            note={!n.files || nowOld ? "not known just now" : !n.files.live ? "waiting, intake paused" : n.files.stopped ? "waiting, landing has stopped" : "waiting for their turn"} />
          <Row at="checks" on={lit} name={N("Pull requests in the checker")} value={n.checks && !nowOld ? n.checks.running : null}
            note={!n.checks || nowOld ? "not known just now" : n.checks.queued === null ? "being checked" : `being checked, ${num(n.checks.queued)} waiting to start`} />
          <Row at="landing" on={lit} name={N("Passed, waiting to be merged")} value={n.merge && !nowOld ? n.merge.waiting : null} stopped={n.merge?.stopped}
            note={!n.merge || nowOld ? "not known just now" : n.merge.last === null ? "no recent merge on record" : `${n.merge.stopped ? "stopped, " : ""}last merge ${clock(n.merge.last)} UTC`} />
        </ul>
        <p className="lv-foot"><span {...(n.at === null ? tx("No reading of the queue yet.") : tx("Queue read at {time} UTC.", { time: clock(n.at) }))} /> <Link href="/live/status" {...tx("System status →")} /></p>
      </section>

      <section className="lv-stage" {...ta("aria-label", "Real actions, one by one")}>
        <div className="lv-bar">
          <span className="lv-prog" aria-hidden="true"><i style={{ width: `${total ? (shown / total) * 100 : 0}%` }} /></span>
          <span {...(left ? tx("{n} left", { n: left }) : tx(playing && ready ? "waiting for the next" : "up to date"))} />
        </div>
        <div className="lv-deck" onFocus={(e) => { if (e.target.matches(":focus-visible")) setHeld(true); }} onBlur={(e) => { if (!e.currentTarget.contains(e.relatedTarget)) setHeld(false); }}>
          {left > 1 && <i className="lv-under two" aria-hidden="true" />}{left > 0 && <i className="lv-under" aria-hidden="true" />}
          {show.before && !still && <Card key={`out-${show.before.k}`} item={show.before} now={now} leaving />}
          {card ? <Card key={card.k} item={card} now={now} /> : <p className="callout" {...tx("Nothing to show: the record of the last minutes could not be read.")} />}
        </div>
        <div className="lv-ctl">
          <button type="button" className="btn" onClick={press} disabled={!ready}>
            <svg viewBox="0 0 24 24" aria-hidden="true">{playing ? <path d="M8 5v14M16 5v14" /> : <path d="M8 5l11 7-11 7z" />}</svg><span {...tx(playing ? "Pause" : "Play")} />
          </button>
          <button type="button" className="btn" onClick={next} disabled={!ready || done}><span {...tx("Next")} /><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M5 12h13M12.5 6l6 6-6 6" /></svg></button>
        </div>
        <ul className="lv-list" {...ta("aria-label", "Just before")}>{before.map((i) => <Line key={i.k} item={i} />)}</ul>
        <noscript><p {...tx("Newer, down to the card above:")} /><ul className="lv-list all">{later.map((i) => <Line key={i.k} item={i} />)}</ul></noscript>
        <p className="lv-foot">{failed > 1 && <><span {...tx("The last readings failed; trying again.")} />{" "}</>}<span {...tx(playing ? "Read once a minute." : "Paused: nothing new is read.")} />{!feed.refusals && <>{" "}<span {...tx("Files sent to the site and refused cannot be listed here yet.")} /></>} <Link href="/feed" {...tx("Everything, with filters →")} /></p>
      </section>

      <section className="lv-nums" {...ta("aria-label", "Figures")}>
        {day}
        <Curve days={feed.curve} />
        {feed.weeks.length > 0 && <Weeks rows={feed.weeks} before={feed.before} />}
      </section>
    </div>
  );
}
