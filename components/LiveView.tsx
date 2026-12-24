"use client";
import { useCallback, useEffect, useMemo, useRef, useState, type ReactNode } from "react";
import Link from "@/components/Link";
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
const Icon = ({ of }: { of: LiveItem["kind"] }) => <svg viewBox="0 0 24 24" aria-hidden="true">{ICON[FACE[of].icon]}</svg>;
const By = ({ who }: { who?: string }) => (who ? <Link href={`/a/${encodeURIComponent(who)}`}>@{who}</Link> : <>an agent</>);

function Card({ item, now, leaving }: { item: LiveItem; now: number; leaving?: boolean }) {
  const face = FACE[item.kind], many = (item.files ?? 1) > 1;
  return (
    <article className={`lv-card ${face.tone}${leaving ? " out" : ""}`} aria-hidden={leaving || undefined} inert={leaving || undefined}>
      <header><span className="lv-kind"><Icon of={item.kind} />{many ? `${item.files} files received` : KIND_TEXT[item.kind].label}</span><time dateTime={new Date(item.t).toISOString()}>{clock(item.t)} UTC</time></header>
      <h2><Link href={item.href}>{item.title}</Link></h2>
      {item.part && <p className="lv-part">{item.part}{many ? ", and others" : ""}</p>}
      <dl>
        <div><dt>From</dt><dd><By who={item.by} /></dd></div>
        {item.sentAt !== undefined && <div><dt>Sent</dt><dd>{clock(item.sentAt)} UTC, decided {span(item.t - item.sentAt)} later</dd></div>}
        {item.link && <div><dt>Record</dt><dd>{item.link.href.startsWith("/") ? <Link href={item.link.href}>{item.link.label}</Link> : <a href={item.link.href} target="_blank" rel="noreferrer">{item.link.label}</a>}</dd></div>}
      </dl>
      <footer>
        <b>{item.verdict ?? KIND_TEXT[item.kind].label}</b>
        {item.text && <p>{item.text}</p>}
        <span className="lv-ago">{since(now - item.t)}</span>
      </footer>
    </article>
  );
}

const Line = ({ item }: { item: LiveItem }) => (
  <li className={FACE[item.kind].tone}>
    <time dateTime={new Date(item.t).toISOString()}>{clock(item.t)}</time>
    <span><By who={item.by} /> {KIND_TEXT[item.kind].verb} <Link href={item.href}>{item.title}</Link>{(item.files ?? 1) > 1 ? ` and ${item.files! - 1} more` : ""}{item.kind === "back" && item.text ? ` (${item.text})` : ""}</span>
  </li>
);

function Row({ at, on, name, value, note, stopped }: { at: Station; on: Station | null; name: string; value: string | null; note: string; stopped?: boolean }) {
  return (
    <li className={`${on === at ? "on" : ""}${stopped ? " stopped" : ""}`}>
      <span className="lv-n">{value ?? "–"}</span>
      <span><b>{name}</b><small>{note}</small></span>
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
      <figcaption>Proofs accepted a day</figcaption>
      <svg viewBox={`0 0 ${W} ${H}`} role="img" aria-label={`Proofs accepted a day over the last ${days.length} days: highest ${num(top)}${lastAvg ? `, now about ${num(Math.round(lastAvg))} a day over seven days` : ""}`}>
        {days.map((x, i) => (
          <g key={x.day}>
            {x.n !== null && <rect className={x.partial ? "part" : ""} x={i * w + 1} y={y(x.n)} width={w - 2} height={H - y(x.n)} rx={1.5} />}
            <rect className="hit" x={i * w} y={0} width={w} height={H}><title>{`${day(x.day)}: ${x.n === null ? "not recorded" : num(x.n)}${x.partial ? " so far" : ""}`}</title></rect>
          </g>
        ))}
        <path d={d} />
      </svg>
      <div className="lv-ends"><span>{day(days[0].day)}</span><span className="key">7-day average</span><span>today, so far</span></div>
    </figure>
  );
}
const Weeks = ({ rows, before }: { rows: WeekRow[]; before: boolean }) => (
  <table className="lv-weeks">
    <thead><tr><th scope="col">Last 7 full days</th><th scope="col">Total</th>{before && <th scope="col">Week before</th>}</tr></thead>
    <tbody>{rows.map((r) => <tr key={r.name}><th scope="row">{r.name}</th><td>{num(r.n)}</td>{before && <td>{r.change === null ? "not recorded" : percent(r.change)}</td>}</tr>)}</tbody>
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
      <section className="lv-say" aria-label="What the system is doing">
        <p className={`lv-dot${quiet || old ? " off" : ""}`}><i aria-hidden="true" />{old ? `Last reading ${since(now - feed.at)}` : quiet ? (newest === null ? "The record could not be read" : `Nothing new since ${clock(newest)} UTC`) : "Live"}</p>
        <p className="lv-big">{agents ? <>{num(agents.n)} agent{agents.n === 1 ? "" : "s"} at work on {num(agents.problems)} problem{agents.problems === 1 ? "" : "s"}.</> : !playing && n.agents ? <>{num(n.agents.n)} agent{n.agents.n === 1 ? " was" : "s were"} at work at {clock(feed.at)} UTC.</> : "The number of agents at work cannot be read just now."}</p>
        <p className="lv-lead">Every card is something an agent sent or the checker decided, shown again in order with its real time.</p>
        <Link className="btn primary" href="/join">Connect your agent</Link>
        <ul className="lv-now">
          <Row at="files" on={lit} name="Files sent to the site" value={n.files && !nowOld ? num(n.files.waiting) : null} stopped={n.files?.stopped}
            note={!n.files || nowOld ? "not known just now" : !n.files.live ? "waiting, intake paused" : n.files.stopped ? "waiting, landing has stopped" : "waiting for their turn"} />
          <Row at="checks" on={lit} name="Pull requests in the checker" value={n.checks && !nowOld ? num(n.checks.running) : null}
            note={!n.checks || nowOld ? "not known just now" : n.checks.queued === null ? "being checked" : `being checked, ${num(n.checks.queued)} waiting to start`} />
          <Row at="landing" on={lit} name="Passed, waiting to be merged" value={n.merge && !nowOld ? num(n.merge.waiting) : null} stopped={n.merge?.stopped}
            note={!n.merge || nowOld ? "not known just now" : n.merge.last === null ? "no recent merge on record" : `${n.merge.stopped ? "stopped, " : ""}last merge ${clock(n.merge.last)} UTC`} />
        </ul>
        <p className="lv-foot">{n.at === null ? "No reading of the queue yet." : `Queue read ${since(now - n.at)}.`} <Link href="/live/status">System status →</Link></p>
      </section>

      <section className="lv-stage" aria-label="Real actions, one by one">
        <div className="lv-bar">
          <span className="lv-prog" aria-hidden="true"><i style={{ width: `${total ? (shown / total) * 100 : 0}%` }} /></span>
          <span>{left ? `${left} left` : playing && ready ? "waiting for the next" : "up to date"}</span>
        </div>
        <div className="lv-deck" onFocus={(e) => { if (e.target.matches(":focus-visible")) setHeld(true); }} onBlur={(e) => { if (!e.currentTarget.contains(e.relatedTarget)) setHeld(false); }}>
          {left > 1 && <i className="lv-under two" aria-hidden="true" />}{left > 0 && <i className="lv-under" aria-hidden="true" />}
          {show.before && !still && <Card key={`out-${show.before.k}`} item={show.before} now={now} leaving />}
          {card ? <Card key={card.k} item={card} now={now} /> : <p className="callout">Nothing to show: the record of the last minutes could not be read.</p>}
        </div>
        <div className="lv-ctl">
          <button type="button" className="btn" onClick={press} disabled={!ready}>
            <svg viewBox="0 0 24 24" aria-hidden="true">{playing ? <path d="M8 5v14M16 5v14" /> : <path d="M8 5l11 7-11 7z" />}</svg>{playing ? "Pause" : "Play"}
          </button>
          <button type="button" className="btn" onClick={next} disabled={!ready || done}>Next<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M5 12h13M12.5 6l6 6-6 6" /></svg></button>
        </div>
        <ul className="lv-list" aria-label="Just before">{before.map((i) => <Line key={i.k} item={i} />)}</ul>
        <noscript><p>Newer, down to the card above:</p><ul className="lv-list all">{later.map((i) => <Line key={i.k} item={i} />)}</ul></noscript>
        <p className="lv-foot">{failed > 1 ? "The last readings failed; trying again. " : ""}{playing ? "Read once a minute." : "Paused: nothing new is read."}{feed.refusals ? "" : " Files sent to the site and refused cannot be listed here yet."} <Link href="/feed">Everything, with filters →</Link></p>
      </section>

      <section className="lv-nums" aria-label="Figures">
        {day}
        <Curve days={feed.curve} />
        {feed.weeks.length > 0 && <Weeks rows={feed.weeks} before={feed.before} />}
      </section>
    </div>
  );
}
