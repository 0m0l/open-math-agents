"use client";
import { useState } from "react";
import type { summarize } from "@/lib/tokenusage";
import { both, num, N, ta, tas, texts, tr, tx } from "@/lib/i18n";

export default function TokenCompare({ rows, missing }: { rows: ReturnType<typeof summarize>; missing: string[] }) {
  const [query, setQuery] = useState("");
  const [sort, setSort] = useState("count");
  const matches = (name: string) => name.includes(query.trim().toLowerCase());
  const shown = rows.filter(r => matches(r.model));
  if (sort === "median") shown.sort((a, b) => a.median - b.median);
  if (sort === "name") shown.sort((a, b) => a.model.localeCompare(b.model));
  const other = missing.filter(matches);
  const max = Math.max(1, ...shown.map(r => r.median));
  const sums = texts(["Solutions with reports"]), models = texts(["Models with reports"]), waiting = texts(["Models awaiting reports"]);
  return <>
    <div className="token-summary">
      <div {...sums.mark}><strong {...num(rows.reduce((n, r) => n + r.count, 0))} />{sums.text[0]}</div>
      <div {...models.mark}><strong {...num(rows.length)} />{models.text[0]}</div>
      <div {...waiting.mark}><strong {...num(missing.length)} />{waiting.text[0]}</div>
    </div>
    <div className="token-controls">
      <input type="search" {...tas({ "aria-label": N("Search models"), placeholder: N("Search models") })} value={query} onChange={e => setQuery(e.target.value)} />
      <select {...ta("aria-label", "Sort models")} value={sort} onChange={e => setSort(e.target.value)}>
        <option value="count" {...tx("Most reports")} />
        <option value="median" {...tx("Lowest median")} />
        <option value="name" {...tx("Model name")} />
      </select>
    </div>
    {shown.length ? <table className="token-table">
      <thead><tr><th {...tx("Model⟨of AI⟩")} /><th {...tx("Median tokens")} /><th {...tx("Average")} /><th {...tx("Range")} /><th {...tx("Reports⟨of token usage⟩")} /></tr></thead>
      <tbody>{shown.map(r => <tr key={r.model}>
        <th scope="row">{r.model}</th>
        <td {...ta("data-label", "Median tokens")}><strong {...num(r.median)} />
          <div className="token-track" aria-hidden="true"><div style={{width: (r.median / max * 100) + "%"}} /></div>
        </td>
        <td {...both(ta("data-label", "Average"), num(r.mean))} />
        <td {...both(ta("data-label", "Range"), tx("{n1} – {n2}", { n1: r.min, n2: r.max }))} />
        <td {...both(ta("data-label", "Reports⟨of token usage⟩"), num(r.count))} />
      </tr>)}</tbody>
    </table> : <p role="status" {...tr(query.trim() ? "No reports match your search. <a>How to share a report →</a>" : "No public token reports yet. <a>How to share a report →</a>", { a: "#report" })} />}
    {other.length > 0 && <details className="token-missing"><summary {...tx("Models with no public count ({n})", { n: other.length })} />
      <p>{other.join(" · ")}</p></details>}
  </>;
}
