"use client";
import { useState, type MouseEvent, type PointerEvent } from "react";
import { dayT, N, num, ta, tr, tx } from "@/lib/i18n";
import { change, checkedOf, inOrder, mainModels, ROWS, share, totalOf, type LabsView, type Line, type View } from "@/lib/labsview";

/** The choices, what each one counts, and the headline of each: whole sentences, for the translations. */
const CHOICES: { by: View; name: string; means: string; lead: string }[] = [
  { by: "open", name: N("Open problems solved"), means: N("Lean accepted the proof, and the statement was checked against the original problem. Only {p} of the open problems proved here have been checked, more for some labs than for others, so this order can still change."),
    lead: N("{lab}’s models have solved the most open problems so far: {n} of {all}.") },
  { by: "problems", name: N("Problems proved"), means: N("Open problems solved, open problems whose statement is still being checked, and known results now proved in Lean."),
    lead: N("{lab}’s models have proved the most problems here: {n} of {all}.") },
  { by: "proofs", name: N("All proofs"), means: N("Every proof Lean accepted, also the steps of larger proofs."),
    lead: N("{lab}’s models have made the most proofs here: {n} of {all}.") },
  { by: "week", name: N("Proofs, last 7 days"), means: N("Every proof Lean accepted in the last 7 full days (UTC), also the steps of larger proofs."),
    lead: N("In the last 7 days, {lab}’s models made the most proofs: {n} of {all}.") },
];
/** Names of lib/labsview.ts and lib/labstats.ts that are the site's words, not a model's name. */
const OURS: string[] = [N("Models of several labs"), N("Name not recognised"), N("Closed by the proofs of all their steps"), N("Several models of this lab")];
const DAY = 86_400_000;
const hrefOf = (by: View) => (by === "open" ? "/live/labs" : `/live/labs?by=${by}`);

/** Proofs a day as a line, on the lab's own scale. The day under the pointer is read out. */
function Trend({ days, from }: { days: number[]; from: string }) {
  const [at, setAt] = useState<number | null>(null);
  const w = 132, h = 34, max = Math.max(1, ...days), last = days.length - 1;
  const pts = days.map((v, i) => [+((i * w) / Math.max(1, last)).toFixed(1), +(h - 3 - (v / max) * (h - 7)).toFixed(1)]);
  const line = pts.map((p) => p.join(" ")).join("L"), [x, y] = pts[at ?? last];
  const move = (e: PointerEvent) => {
    const r = e.currentTarget.getBoundingClientRect();
    setAt(Math.max(0, Math.min(last, Math.round(((e.clientX - r.left) / r.width) * last))));
  };
  return (
    <span className="lr-trend" onPointerMove={move} onPointerLeave={() => setAt(null)}>
      <svg viewBox={`-5 0 ${w + 10} ${h}`} aria-hidden="true">
        <path className="wash" d={`M0 ${h - 3}L${line}L${w} ${h - 3}Z`} /><path className="line" d={`M${line}`} /><circle cx={x} cy={y} r="4" />
      </svg>
      {at !== null && <span className="lr-tip"><b {...num(days[at])} /> · <span {...dayT(Date.parse(from) + at * DAY)} /></span>}
    </span>
  );
}

/** Names with a number and a thin bar, inside an open row. field: names of lib/fieldnames.ts, which have a translation. */
const Bars = ({ rows, field }: { rows: [string, number][]; field?: boolean }) => {
  const max = Math.max(1, ...rows.map((r) => r[1]));
  return (
    <ul className="lr-bars">
      {rows.map(([name, n]) => <li key={name}><span {...(field || OURS.includes(name) ? tx(name) : { children: name })} /><b {...num(n)} /><i style={{ width: `${Math.max(0.6, (100 * n) / max).toFixed(1)}%` }} /></li>)}
    </ul>
  );
};

function Row({ l, rank, by, max, all, from }: { l: Line; rank?: number; by: View; max: number; all: number; from: string }) {
  const n = l[by], models = mainModels(l), c = change(l);
  const facts: [string, number][] = [[N("Open problems solved"), l.open], [N("Open problems, statement being checked"), l.pending], [N("Known results"), l.known], [N("Steps of larger proofs"), l.steps], [N("Mis-stated versions and warm-ups"), l.rest]];
  return (
    <li className={`lr-row ${l.kind}`}>
      <details>
        <summary>
          <span className="lr-rank">{rank}</span>
          <span className="lr-name">
            {l.kind === "lab" ? <b>{l.name}</b> : <b {...tx(l.kind === "none" ? "No model declared" : "Not counted for a lab")} />}
            {models.length > 0 && <small>{models.join(", ")}</small>}
            {l.kind === "other" && <small {...tx("Several labs at once, or a name we do not know")} />}
          </span>
          <span className="lr-n" {...num(n)} />
          <span className="lr-bar"><i style={{ width: `${((100 * n) / max).toFixed(1)}%` }} /><em>{share(n, all)}</em></span>
          <Trend days={l.days} from={from} />
          <span className="lr-week"><b {...tx(l.week === 1 ? "{n} proof" : "{n} proofs", { n: l.week })} />{c !== null && <small {...tx(c > 0 ? "▲ {n}%" : c < 0 ? "▼ {n}%" : "no change", { n: Math.abs(c) })} />}</span>
        </summary>
        <div className="lr-more">
          <div>
            <h3 {...tx(l.kind === "other" ? "What they are" : "Models")} />
            {l.kind === "none" ? <p {...tx("Their contributors did not say which model they used.")} /> : <Bars rows={l.models} />}
            {l.more > 0 && <p {...tx("and {n} more", { n: l.more })} />}
          </div>
          {l.fields.length > 0 && <div><h3 {...tx("Fields")} /><Bars rows={l.fields} field /></div>}
          <div>
            <h3 {...tx(l.proofs === 1 ? "{n} proof since the start" : "{n} proofs since the start", { n: l.proofs })} />
            <dl>
              {facts.filter(([, x]) => x > 0).map(([s, x]) => <div key={s}><dt {...tx(s)} /><dd {...num(x)} /></div>)}
              {l.sent >= 30 && <div className="sum"><dt {...tx("Statements checked so far")} /><dd>{checkedOf([l])}</dd></div>}
              {l.people > 0 && <div><dt {...tx("People")} /><dd {...num(l.people)} /></div>}
            </dl>
            <p><a href="/solved" {...tx("All proofs, with their model →")} /></p>
          </div>
        </div>
      </details>
    </li>
  );
}

/** The labs, one row each, in the order of what is chosen above them. The choice is in the address: it works without JavaScript. */
export default function LabsRanking({ v, by: first }: { v: LabsView; by: View }) {
  const [by, setBy] = useState(first);
  const pick = (to: View) => (e: MouseEvent) => {
    if (e.metaKey || e.ctrlKey || e.shiftKey || e.altKey) return;
    e.preventDefault();
    setBy(to);
    history.replaceState(history.state, "", hrefOf(to));
  };
  const c = CHOICES.find((x) => x.by === by)!, all = totalOf(v, by), order = inOrder(v, by), top = order[0];
  const some = order.filter((l) => l[by] > 0), rows = some.slice(0, ROWS), also = some.slice(ROWS), zero = order.filter((l) => l[by] === 0);
  const rest = v.labs.filter((l) => l.kind !== "lab" && l[by] > 0);
  const max = Math.max(1, ...[...rows, ...rest].map((l) => l[by])), none = v.labs.find((l) => l.kind === "none");
  return (
    <>
      <p className="lr-lead" {...(!top?.[by] ? tx("No proof yet.") : order[1]?.[by] === top[by] ? tx("Several labs share the first place, with {n} of {all} each.", { n: top[by], all }) : tx(c.lead, { lab: top.name, n: top[by], all }))} />
      <p className="lr-note" onClick={(e) => { if ((e.target as Element).closest("a")) document.getElementById("how")?.setAttribute("open", ""); }} {...tr("Each contributor says which model they used. Nobody checks it, and {p} of the proofs name none. This counts the work done here; it does not test the models. <a>How it is counted</a>", { a: "#how" }, { p: share(none?.proofs ?? 0, totalOf(v, "proofs")) })} />
      <nav className="lr-pick" {...ta("aria-label", "What to count")}>
        {CHOICES.map((x) => <a key={x.by} href={hrefOf(x.by)} aria-current={x.by === by ? "true" : undefined} onClick={pick(x.by)} {...tx(x.name)} />)}
      </nav>
      <p className="lr-means" aria-live="polite" {...tx(c.means, by === "open" ? { p: checkedOf(v.labs) } : undefined)} />
      <div className="lr-head">
        <span {...tx("Lab")} /><span {...tx("Share of the total")} />
        <span><span {...tx("Proofs a day")} /> <small><span {...dayT(v.from)} /> – <span {...dayT(v.to)} /></small></span>
        <span><span {...tx("Proofs, last 7 days")} /> <small {...tx("against the 7 before")} /></span>
      </div>
      <ol className="lr-list">
        {rows.map((l, i) => <Row key={l.name} l={l} rank={i + 1} by={by} max={max} all={all} from={v.from} />)}
        {rest.map((l) => <Row key={l.kind} l={l} by={by} max={max} all={all} from={v.from} />)}
      </ol>
      {also.length > 0 && <p className="lr-zero" {...tx("Then: {labs}.", { labs: also.map((l) => `${l.name} ${l[by].toLocaleString("en-US")}`).join(", ") })} />}
      {zero.length > 0 && <p className="lr-zero" {...tx(by === "week" ? "None in the last 7 days: {labs}." : "None yet: {labs}.", { labs: zero.map((l) => l.name).join(", ") })} />}
    </>
  );
}
