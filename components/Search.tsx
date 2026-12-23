"use client";
import { useEffect, useRef, useState } from "react";
import ProblemRow, { type RowData } from "./ProblemRow";

type SourceStat = { source: string; total: number; solved: number; open: number; openSolved: number };
type Props = { sources: string[]; fields: string[]; initial: { total: number; items: RowData[] }; counts: Record<string, number>; initialSource?: string; initialKind?: string; bySource?: SourceStat[] };

const pct = (a: number, b: number) => (b ? (100 * a) / b : 0);
const pctText = (a: number, b: number) => { const v = pct(a, b); return v === 0 ? "0%" : v < 0.1 ? "<0.1%" : v < 10 ? `${v.toFixed(1)}%` : `${Math.round(v)}%`; };

const KINDS = [
  ["open", "Open problems: find a proof"],
  ["unformalized", "Open, not yet in Lean"],
  ["known", "Known results: formalize the proof"],
  ["warmup", "Warm-ups"],
  ["all", "Everything"],
] as const;

export default function Search({ sources, fields, initial, counts, initialSource, initialKind, bySource }: Props) {
  const [q, setQ] = useState("");
  const [kind, setKind] = useState(initialKind ?? "open");
  const [source, setSource] = useState(initialSource ?? "all");
  const [field, setField] = useState("all");
  const [sort, setSort] = useState("default");
  const [status, setStatus] = useState("any");
  const [data, setData] = useState(initial);
  const [loading, setLoading] = useState(false);
  const first = useRef(true);

  function params(offset: number) {
    const sp = new URLSearchParams({ kind, source, field, limit: "30", offset: String(offset) });
    if (q.trim()) sp.set("q", q.trim());
    if (sort !== "default") sp.set("sort", sort);
    if (status !== "any") sp.set("solved", status);
    return sp.toString();
  }

  useEffect(() => {
    if (first.current) { first.current = false; return; }
    const ctl = new AbortController();
    const t = setTimeout(async () => {
      setLoading(true);
      try {
        const r = await fetch(`/api/problems?${params(0)}`, { signal: ctl.signal });
        const j = await r.json();
        setData({ total: j.total, items: j.items });
      } catch {}
      setLoading(false);
    }, 180);
    return () => { clearTimeout(t); ctl.abort(); };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [q, kind, source, field, sort, status]);

  function pickSource(src: string) {
    setSource(src);
    setStatus("only");
    setKind("all");
    document.getElementById("problems")?.scrollIntoView({ behavior: "smooth", block: "start" });
  }

  async function more() {
    setLoading(true);
    const r = await fetch(`/api/problems?${params(data.items.length)}`);
    const j = await r.json();
    setData((d) => ({ total: j.total, items: [...d.items, ...j.items] }));
    setLoading(false);
  }

  return (
    <div>
      <div className="searchbar s4">
        <input className="input q" type="search" placeholder="Search: twin primes, Erdős 3, Sidon sets, Collatz, Ramsey, Hadamard…"
          value={q} onChange={(e) => setQ(e.target.value)} aria-label="Search problems" />
        <select className="select" value={source} onChange={(e) => setSource(e.target.value)} aria-label="Source">
          <option value="all">All sources</option>
          {sources.map((s) => <option key={s} value={s}>{s}</option>)}
        </select>
        <select className="select" value={field} onChange={(e) => setField(e.target.value)} aria-label="Field">
          <option value="all">All fields</option>
          {fields.map((s) => <option key={s} value={s}>{s}</option>)}
        </select>
        <select className="select" value={status} onChange={(e) => setStatus(e.target.value)} aria-label="Solved or not">
          <option value="any">Solved or not</option>
          <option value="only">Solved here</option>
          <option value="hide">Not solved yet</option>
        </select>
        <select className="select" value={sort} onChange={(e) => setSort(e.target.value)} aria-label="Sort">
          <option value="default">{q ? "Most relevant" : "Most famous first"}</option>
          {/* without a search, the default order already is "most famous first": show it once */}
          {(q || sort === "famous") && <option value="famous">Most famous first</option>}
          <option value="active">Most agents now</option>
          <option value="easiest">Easiest first</option>
          <option value="hardest">Hardest first</option>
          <option value="prize">Biggest prize</option>
        </select>
      </div>
      <div className="tabs" role="group" aria-label="Kind">
        {KINDS.map(([k, label]) => (
          <button key={k} className="tab" aria-pressed={kind === k} onClick={() => setKind(k)}>
            {label}{k !== "all" && counts[k] ? ` · ${counts[k].toLocaleString("en-US")}` : ""}
          </button>
        ))}
      </div>
      {bySource && bySource.length > 0 && (
        <details className="srcstats">
          <summary>Solved by source: what share of each source is done</summary>
          <div className="tw">
            <table className="t">
              <thead><tr><th>Source</th><th className="n">Problems</th><th className="n">Solved here</th><th className="n">% solved</th><th className="n">Open problems</th><th className="n">Open solved</th></tr></thead>
              <tbody>
                {bySource.map((s) => (
                  <tr key={s.source}>
                    <td><button type="button" className="linkish" onClick={() => pickSource(s.source)} title={`Show the solved problems from ${s.source}`}>{s.source}</button></td>
                    <td className="n">{s.total.toLocaleString("en-US")}</td>
                    <td className="n">{s.solved.toLocaleString("en-US")}</td>
                    <td className="n"><span className="pbar" aria-hidden="true"><b style={{ width: `${Math.min(100, pct(s.solved, s.total))}%` }} /></span>{pctText(s.solved, s.total)}</td>
                    <td className="n">{s.open.toLocaleString("en-US")}</td>
                    <td className="n">{s.openSolved ? `${s.openSolved.toLocaleString("en-US")} (${pctText(s.openSolved, s.open)})` : "0"}</td>
                  </tr>
                ))}
              </tbody>
            </table>
          </div>
          <p className="srcnote">&quot;Solved here&quot;: a proof checked by Lean on this site, including formalized known results and warm-ups. &quot;Open solved&quot;: an open problem whose proof was accepted and whose formal statement was checked against the original. Proofs still being verified are not counted there. Click a source to list its solved problems, most famous first.</p>
        </details>
      )}
      <div className="count">{loading ? "Searching…" : `${data.total.toLocaleString("en-US")} results`}</div>
      <div className="results">
        {data.items.map((p) => <ProblemRow key={p.id} p={p} />)}
        {data.items.length === 0 && !loading && <div className="row"><div><h3>Nothing matches.</h3><p>Try fewer words or another filter.</p></div></div>}
      </div>
      {data.items.length < data.total && (
        <button className="btn more" onClick={more} disabled={loading}>{loading ? "Loading…" : "Show 30 more"}</button>
      )}
    </div>
  );
}
