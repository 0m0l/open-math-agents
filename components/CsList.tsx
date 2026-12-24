"use client";
import { useMemo, useState } from "react";
import Link from "@/components/Link";
import { both, N, own, ta, tas, texts as words, tx } from "@/lib/i18n";

/** One row of the computer-science listing, prepared on the server (plain-text title and excerpt). */
export type CsRow = {
  id: string;
  title: string;
  excerpt: string;
  field: string;
  check: string;
  difficulty: string;
  /** Lean problems: where the formal statement stands; files: who checks the answer */
  lean?: string;
  /** set when the problem is no longer open */
  status?: string;
};

const PAGE = 40;

/** The computer-science catalogue, in the visual language of components/PhysicsList.tsx (same classes). Filtering is
 * local; rows are drawn forty at a time, so that the page stays light. The chemistry page uses it too (app/chemistry/page.tsx),
 * with its own address (`base`) and search words. */
export default function CsList({ rows, checks, fields, difficulties, base = "/cs", search }: { rows: CsRow[]; checks: [string, string][]; fields: string[]; difficulties: [string, string][]; base?: string; search?: { placeholder: string; label: string } }) {
  const [q, setQ] = useState("");
  const [check, setCheck] = useState("all");
  const [field, setField] = useState("all");
  const [difficulty, setDifficulty] = useState("all");
  const [n, setN] = useState(PAGE);
  const texts = useMemo(() => rows.map((r) => `${r.title} ${r.excerpt} ${r.field} ${r.id}`.toLowerCase()), [rows]);
  const shown = useMemo(() => {
    const words = q.toLowerCase().split(/\s+/).filter(Boolean).slice(0, 8);
    return rows.filter((r, i) => (check === "all" || r.check === check) && (field === "all" || r.field === field) &&
      (difficulty === "all" || r.difficulty === difficulty) && words.every((w) => texts[i].includes(w)));
  }, [rows, texts, q, check, field, difficulty]);
  const tryAgain = words(["Try fewer words or another filter."]);
  const pick = (set: (v: string) => void) => (v: string) => { set(v); setN(PAGE); };
  const label = (list: [string, string][], k: string) => list.find(([v]) => v === k)?.[1] ?? k;

  return (
    <div>
      <div className="searchbar phys-search cs-search">
        <input className="input q" type="search" {...tas({ placeholder: search?.placeholder ?? N("Search: sorting network, quantum…"), "aria-label": search?.label ?? N("Search computer-science problems") })}
          value={q} onChange={(e) => pick(setQ)(e.target.value)} />
        <select className="select" value={field} onChange={(e) => pick(setField)(e.target.value)} {...ta("aria-label", "Field")}>
          <option value="all" {...tx("All fields")} />
          {fields.map((f) => <option key={f} value={f} {...tx(f)} />)}
        </select>
        <select className="select" value={difficulty} onChange={(e) => pick(setDifficulty)(e.target.value)} {...ta("aria-label", "Difficulty")}>
          <option value="all" {...tx("Any difficulty")} />
          {difficulties.map(([k, l]) => <option key={k} value={k} {...tx(l)} />)}
        </select>
      </div>
      <div className="tabs" role="group" {...ta("aria-label", "Kind of check")}>
        {checks.map(([k, l]) => (
          <button key={k} type="button" className="tab" aria-pressed={check === k} onClick={() => pick(setCheck)(k)}
            {...tx("{word} · {n}", { word: l, n: rows.filter((r) => r.check === k).length })} />
        ))}
        <button type="button" className="tab" aria-pressed={check === "all"} onClick={() => pick(setCheck)("all")} {...tx("Everything")} />
      </div>
      <div className="count" aria-live="polite" {...tx(shown.length === 1 ? "{n} result" : "{n} results", { n: shown.length })} />
      <div className="results">
        {shown.slice(0, n).map((r) => (
          <Link key={r.id} className="row phys-row cs-row" href={`${base}/p/${r.id}`}>
            <div>
              <h3 {...own()}>{r.title}</h3>
              <p {...own()}>{r.excerpt}</p>
              <div className="meta">
                <span className="badge open" {...both(ta("title", "How an answer is checked"), tx(r.check === "lean" ? "Lean proof" : "File"))} />
                <span className="badge" {...tx(r.field)} />
                {r.status ? <span className="badge" {...tx(r.status)} /> : null}
                {r.lean ? <span className="badge known" {...tx(r.lean)} /> : null}
              </div>
            </div>
            <div className="side"><span className="badge" {...both(ta("title", "Difficulty, an estimate"), tx(label(difficulties, r.difficulty)))} /></div>
          </Link>
        ))}
        {shown.length === 0 ? (
          <div className="row"><div><h3 {...tx("Nothing matches.")} /><p {...tryAgain.mark}>{`${tryAgain.text[0]} `}<button type="button" className="linkbtn" onClick={() => { setQ(""); setCheck("all"); setField("all"); setDifficulty("all"); setN(PAGE); }} {...tx("Clear the filters")} /></p></div></div>
        ) : null}
      </div>
      {shown.length > n ? <button type="button" className="btn more cs-more" onClick={() => setN(n + PAGE)} {...tx("Show {n} more", { n: Math.min(PAGE, shown.length - n) })} /> : null}
    </div>
  );
}
