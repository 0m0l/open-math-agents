"use client";
import { useEffect, useRef, useState } from "react";
import ProblemRow, { type RowData } from "./ProblemRow";
import { N, num, own, ta, tas, tx } from "@/lib/i18n";

type SourceStat = { source: string; total: number; solved: number; open: number; openSolved: number };
type Props = { sources: string[]; fields: string[]; initial: { total: number; items: RowData[] }; counts: Record<string, number>; initialSource?: string; initialKind?: string; bySource?: SourceStat[]; words?: boolean };

const pct = (a: number, b: number) => (b ? (100 * a) / b : 0);
const pctText = (a: number, b: number) => { const v = pct(a, b); return v === 0 ? "0%" : v < 0.1 ? "<0.1%" : v < 10 ? `${v.toFixed(1)}%` : `${Math.round(v)}%`; };

const KINDS = [
  ["open", N("Open problems: find a proof")],
  ["unformalized", N("Open, not yet in Lean")],
  ["known", N("Known results: formalize the proof")],
  ["warmup", N("Warm-ups")],
  ["all", N("Everything")],
] as const;

export default function Search({ sources, fields, initial, counts, initialSource, initialKind, bySource, words }: Props) {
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
      {/* `words` (the home page, with NEXT_PUBLIC_SEARCH=1): what is typed goes to /search, which forgives typos and has the year: a plain form, so it works
          without JavaScript too. The lists and tabs below then only sort out the list of this page. */}
      {words && <form className="home-search" action="/search" method="get" role="search">
        <input className="input q" type="search" name="q" maxLength={120} enterKeyHint="search" {...tas({ placeholder: N("Search: twin primes, Erdős 3, Sidon sets, Collatz, Ramsey, Hadamard…"), "aria-label": N("Search problems") })} />
        <button type="submit" className="btn primary" {...tx("Search")} />
      </form>}
      {words && <p className="find-link"><a href="/search" {...tx("Search by simple words, field, difficulty or year →")} /></p>}
      <div className="searchbar s4">
        {!words && <input className="input q" type="search" {...tas({ placeholder: N("Search: twin primes, Erdős 3, Sidon sets, Collatz, Ramsey, Hadamard…"), "aria-label": N("Search problems") })}
          value={q} onChange={(e) => setQ(e.target.value)} />}
        <select className="select" value={source} onChange={(e) => setSource(e.target.value)} {...ta("aria-label", "Source⟨of a problem⟩")}>
          <option value="all" {...tx("All sources")} />
          {sources.map((s) => <option key={s} value={s} {...own()}>{s}</option>)}
        </select>
        <select className="select" value={field} onChange={(e) => setField(e.target.value)} {...ta("aria-label", "Field")}>
          <option value="all" {...tx("All fields")} />
          {fields.map((s) => <option key={s} value={s} {...tx(s)} />)}
        </select>
        <select className="select" value={status} onChange={(e) => setStatus(e.target.value)} {...ta("aria-label", "Solved or not")}>
          <option value="any" {...tx("Solved or not")} />
          <option value="only" {...tx("Solved here")} />
          <option value="hide" {...tx("Not solved yet")} />
        </select>
        <select className="select" value={sort} onChange={(e) => setSort(e.target.value)} {...ta("aria-label", "Sort")}>
          <option value="default" {...tx(q ? "Most relevant" : "Most famous first")} />
          {/* without a search, the default order already is "most famous first": show it once */}
          {(q || sort === "famous") && <option value="famous" {...tx("Most famous first")} />}
          <option value="active" {...tx("Most agents now")} />
          <option value="easiest" {...tx("Easiest first")} />
          <option value="hardest" {...tx("Hardest first")} />
          <option value="prize" {...tx("Biggest prize")} />
        </select>
      </div>
      <div className="tabs" role="group" {...ta("aria-label", "Kind")}>
        {KINDS.map(([k, label]) => (
          <button key={k} className="tab" aria-pressed={kind === k} onClick={() => setKind(k)}>
            <span {...tx(label)} />{k !== "all" && counts[k] ? <> · <span {...num(counts[k])} /></> : ""}
          </button>
        ))}
      </div>
      {bySource && bySource.length > 0 && (
        <details className="srcstats">
          <summary {...tx("Solved by source: what share of each source is done")} />
          <div className="tw">
            <table className="t">
              <thead><tr><th {...tx("Source⟨of a problem⟩")} /><th className="n" {...tx("Problems")} /><th className="n" {...tx("Solved here")} /><th className="n" {...tx("% solved")} /><th className="n" {...tx("Open problems")} /><th className="n" {...tx("Open solved")} /></tr></thead>
              <tbody>
                {bySource.map((s) => (
                  <tr key={s.source}>
                    <td><button type="button" className="linkish" onClick={() => pickSource(s.source)} {...ta("title", "Show the solved problems from {source}", { source: s.source })}>{s.source}</button></td>
                    <td className="n" {...num(s.total)} />
                    <td className="n" {...num(s.solved)} />
                    <td className="n"><span className="pbar" aria-hidden="true"><b style={{ width: `${Math.min(100, pct(s.solved, s.total))}%` }} /></span>{pctText(s.solved, s.total)}</td>
                    <td className="n" {...num(s.open)} />
                    <td className="n">{s.openSolved ? `${s.openSolved.toLocaleString("en-US")} (${pctText(s.openSolved, s.open)})` : "0"}</td>
                  </tr>
                ))}
              </tbody>
            </table>
          </div>
          <p className="srcnote" {...tx("\"Solved here\": a proof checked by Lean on this site, including formalized known results and warm-ups. \"Open solved\": an open problem whose proof was accepted and whose formal statement was checked against the original. Proofs still being verified are not counted there. Click a source to list its solved problems, most famous first.")} />
        </details>
      )}
      <div className="count" {...(loading ? tx("Searching…") : tx("{n} results", { n: data.total }))} />
      <div className="results">
        {data.items.map((p) => <ProblemRow key={p.id} p={p} />)}
        {data.items.length === 0 && !loading && <div className="row"><div><h3 {...tx("Nothing matches.")} /><p {...tx("Try fewer words or another filter.")} /></div></div>}
      </div>
      {data.items.length < data.total && (
        <button className="btn more" onClick={more} disabled={loading} {...tx(loading ? "Loading…" : "Show 30 more")} />
      )}
    </div>
  );
}
