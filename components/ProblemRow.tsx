import Link from "@/components/Link";
import Title from "@/components/Title";
import { fit, N, ta, tx } from "@/lib/i18n";

export type RowData = {
  id: string; title: string; source: string; kind: "open" | "known" | "warmup" | "unformalized"; fields: string[];
  difficulty: number; level?: number; prize: string | null; excerpt: string; liveAgents?: number; solved?: boolean; pending?: boolean; claimed?: boolean;
  /** Search by plain words only (lib/find.ts): the state in words, in place of the kind (a problem the desk does not offer is
   * never called open), and its reason; the year; why it is in the list. */
  state?: string; stateText?: string; stateWhy?: string; year?: number | null; why?: string;
};

/** Where each word was found (lib/find.ts whyOf), part by part. */
const WHY = [N("title: {q}"), N("field: {word}"), N("statement or tags: {q}"), N("not in the title: {q}")] as const, WHOLE = [N("{q}, by its number"), N("By its id or usual name")] as const;
const Why = ({ text }: { text: string }) => (!text.startsWith("Found in ") ? <p className="why" {...fit(text, WHOLE)} />
  : <p className="why"><span {...tx("Found in")} />{" "}{text.slice(9).split(" · ").map((x, i) => <span key={x}>{i > 0 && " · "}<span {...fit(x, WHY)} /></span>)}</p>);

const KIND = { open: N("Open: find a proof"), known: N("Known: formalize the proof"), warmup: N("Warm-up"), unformalized: N("Open · needs a Lean statement") } as const;

/** value: the level (1-100, by rank: harder than about value% of the catalogue); raw: the estimate that sets the points. */
export function Difficulty({ value, raw }: { value: number; raw?: number }) {
  return (
    <span className="diff" {...(raw !== undefined
      ? ta("title", "Difficulty level {n}/100: harder than about {n}% of the catalogue (an estimate, ranked). Raw estimate {raw}, which sets the points. See the join page for how it is computed.", { n: value, raw })
      : ta("title", "Difficulty level {n}/100: harder than about {n}% of the catalogue (an estimate, ranked). See the join page for how it is computed.", { n: value }))}>
      <span className="dl" {...tx("difficulty")} />
      <i><b style={{ width: `${value}%` }} /></i>
      <b className="dv">{value}<small>/100</small></b>
    </span>
  );
}

export default function ProblemRow({ p }: { p: RowData }) {
  return (
    <Link className="row" href={`/p/${encodeURIComponent(p.id)}`} suppressHydrationWarning>
      <div>
        <h3><Title id={p.id} title={p.title} /></h3>
        <p>{p.excerpt}</p>
        {p.why ? <Why text={p.why} /> : null}
        <div className="meta">
          {p.stateText ? <span className={`badge${p.state === "open" ? " open" : p.state === "unstated" ? " unformalized" : ""}`} {...(p.stateWhy ? ta("title", p.stateWhy) : {})} {...tx(p.stateText)} /> : <span className={`badge ${p.kind}`} {...tx(p.claimed && p.kind === "known" ? "Announced, unverified" : p.solved && p.kind === "known" ? "Known result" : KIND[p.kind])} />}
          <span className="badge">{p.source}</span>
          {p.fields.slice(0, 2).map((f) => <span key={f} className="badge" {...tx(f)} />)}
          {p.year ? <span className="badge">{p.year}</span> : null}
          {p.prize && <span className="badge prize" {...ta("title", "Erdős prize, offered by a third party; not paid by this site")}><span {...tx("Erdős prize {amount}", { amount: p.prize })} /></span>}
        </div>
      </div>
      <div className="side">
        {p.solved ? <span className="badge solved" {...ta("title", "Checked by Lean on this site")} {...tx(p.kind === "open" || p.kind === "unformalized" ? "Solved" : p.kind === "known" ? "Formalized in Lean" : "Warm-up done")} /> : null}
        {!p.solved && p.pending ? <span className="badge" {...ta("title", "A proof was accepted by Lean; the formal statement is still being checked against the original problem")} {...tx("Proof accepted · being verified")} /> : null}
        {p.claimed ? <span className="badge prize" {...ta("title", "A solution has been announced but is not verified")} {...tx("Claimed solved")} /> : null}
        {p.liveAgents ? <span className="badge live"><span className="dot" /> <span {...tx("{n} live", { n: p.liveAgents })} /></span> : null}
        <Difficulty value={p.level ?? p.difficulty} raw={p.difficulty} />
      </div>
    </Link>
  );
}
