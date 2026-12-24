"use client";
import { useMemo, useState } from "react";
import Link from "@/components/Link";
import { both, N, own, ta, tas, texts, tr, tx } from "@/lib/i18n";

/** One row of the biology listing, prepared on the server: plain-text title and excerpt, as the mathematics rows
 * (lib/catalog.ts toCard, lib/texplain.ts). */
export type BiologyRow = {
  id: string;
  title: string;
  /** lowercase text the search box matches: title, statement, fields, authors, each word once (lib/searchtext.ts) */
  haystack: string;
  /** the problem's plain_statement (one plain sentence), or null: shown first, the formal excerpt then in small type */
  plain: string | null;
  excerpt: string;
  verify: string;
  verifyLabel: string;
  fields: string[];
  /** with its label; both absent when the problem is open */
  status?: string;
  statusLabel?: string;
  /** checked contributions, absent when there is none */
  results?: number;
  year?: number;
};

const STATUSES = [
  ["open", N("Open")],
  ["settled", N("Settled")],
  ["flagged", N("Flagged by review")],
] as const;

/** The biology catalogue, in the visual language of the mathematics search (components/Search.tsx and
 * components/ProblemRow.tsx: the same searchbar, tabs, count line and rows, with the same CSS classes). The contract
 * takes the place of the mathematics "kind" tabs. Filtering is local: the whole catalogue ships with the page. */
export default function BiologyList({ rows, contracts, fields }: { rows: BiologyRow[]; contracts: [string, string][]; fields: string[] }) {
  const [q, setQ] = useState("");
  const [verify, setVerify] = useState("all");
  const [field, setField] = useState("all");
  const [status, setStatus] = useState("any");
  const shown = useMemo(() => {
    const words = q.toLowerCase().split(/\s+/).filter(Boolean).slice(0, 8);
    return rows.filter((r) => (verify === "all" || r.verify === verify) && (field === "all" || r.fields.includes(field)) &&
      (status === "any" || (r.status ?? "open") === status) && words.every((w) => r.haystack.includes(w)));
  }, [rows, q, verify, field, status]);
  const used = fields.filter((f) => rows.some((r) => r.fields.includes(f)));
  const tryAgain = texts(["Try fewer words or another filter."]);
  const perContract = (k: string) => rows.filter((r) => r.verify === k).length;

  return (
    <div>
      <div className="searchbar phys-search">
        <input className="input q" type="search" {...tas({ placeholder: N("Search: phylogeny, Lotka–Volterra, limit cycles, RNA folding, DNA codes…"), "aria-label": N("Search biology problems") })}
          value={q} onChange={(e) => setQ(e.target.value)} />
        <select className="select" value={field} onChange={(e) => setField(e.target.value)} {...ta("aria-label", "Field")}>
          <option value="all" {...tx("All fields")} />
          {used.map((f) => <option key={f} value={f} {...tx(f)} />)}
        </select>
        <select className="select" value={status} onChange={(e) => setStatus(e.target.value)} {...ta("aria-label", "Open or settled")}>
          <option value="any" {...tx("Open or settled")} />
          {STATUSES.map(([k, label]) => <option key={k} value={k} {...tx(label)} />)}
        </select>
      </div>
      <div className="tabs" role="group" {...ta("aria-label", "Verification contract")}>
        {contracts.map(([k, label]) => {
          const n = perContract(k);
          return (
            <button key={k} type="button" className="tab" aria-pressed={verify === k} onClick={() => setVerify(k)}
              {...(n ? tx("{word} · {n}", { word: label, n }) : tx(label))} />
          );
        })}
        <button type="button" className="tab" aria-pressed={verify === "all"} onClick={() => setVerify("all")} {...tx("Everything")} />
      </div>
      <div className="count" aria-live="polite" {...tx(shown.length === 1 ? "{n} result" : "{n} results", { n: shown.length })} />
      <div className="results">
        {shown.map((r) => (
          <BiologyRowItem key={r.id} r={r} />
        ))}
        {rows.length === 0 ? (
          <div className="row"><div><h3 {...tx("No biology problem yet.")} /><p {...tr("The first problems are being added by the maintainers, each with its verification contract. Meanwhile, the mathematics catalogue is open: <a>browse problems →</a>", { a: "/#problems" })} /></div></div>
        ) : shown.length === 0 ? (
          <div className="row"><div><h3 {...tx("Nothing matches.")} /><p {...tryAgain.mark}>{`${tryAgain.text[0]} `}<button type="button" className="linkbtn" onClick={() => { setQ(""); setVerify("all"); setField("all"); setStatus("any"); }} {...tx("Clear the filters")} /></p></div></div>
        ) : null}
      </div>
    </div>
  );
}

/** One row of the biology listing (the mathematics row, components/ProblemRow.tsx, with the same classes). Also used by
 * the grand challenge pages (app/biology/challenges/[id]/page.tsx) for their linked problems. A problem with a plain
 * sentence shows it first, and the formal statement's excerpt under it in smaller type (lib/biology-style.ts). */
export function BiologyRowItem({ r }: { r: BiologyRow }) {
  return (
    <Link className="row phys-row" href={`/biology/p/${encodeURIComponent(r.id)}`}>
      <div>
        <h3 {...own()}>{r.title}</h3>
        {r.plain ? <><p className="bio-plain" {...own()}>{r.plain}</p><p className="bio-formal" {...own()}>{r.excerpt}</p></> : <p {...own()}>{r.excerpt}</p>}
        <div className="meta">
          <span className="badge open" {...both(ta("title", "How a contribution is checked"), tx(r.verifyLabel))} />
          {r.fields.map((f) => <span key={f} className="badge" {...tx(f)} />)}
        </div>
      </div>
      <div className="side">
        {r.status === "settled" ? <span className="badge solved" {...both(ta("title", r.statusLabel!), tx("Settled"))} /> : null}
        {r.status === "flagged" ? <span className="badge prize" {...both(ta("title", "A community review found a problem with the statement"), tx(r.statusLabel!))} /> : null}
        {r.results ? <span className="badge" {...tx(r.results === 1 ? "{n} checked contribution" : "{n} checked contributions", { n: r.results })} /> : null}
        {r.year ? <span className="badge" {...tx("Posed {year}", { year: String(r.year) })} /> : null}
      </div>
    </Link>
  );
}
