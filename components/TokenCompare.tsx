"use client";
import { useState } from "react";
import type { summarize } from "@/lib/tokenusage";

const fmt = (n: number) => n.toLocaleString("en-US");
export default function TokenCompare({ rows, missing }: { rows: ReturnType<typeof summarize>; missing: string[] }) {
  const [query, setQuery] = useState("");
  const [sort, setSort] = useState("count");
  const matches = (name: string) => name.includes(query.trim().toLowerCase());
  const shown = rows.filter(r => matches(r.model));
  if (sort === "median") shown.sort((a, b) => a.median - b.median);
  if (sort === "name") shown.sort((a, b) => a.model.localeCompare(b.model));
  const other = missing.filter(matches);
  const max = Math.max(1, ...shown.map(r => r.median));
  return <>
    <div className="token-summary">
      <div><strong>{fmt(rows.reduce((n, r) => n + r.count, 0))}</strong>Solutions with reports</div>
      <div><strong>{fmt(rows.length)}</strong>Models with reports</div>
      <div><strong>{fmt(missing.length)}</strong>Models awaiting reports</div>
    </div>
    <div className="token-controls">
      <input type="search" aria-label="Search models" placeholder="Search models" value={query} onChange={e => setQuery(e.target.value)} />
      <select aria-label="Sort models" value={sort} onChange={e => setSort(e.target.value)}>
        <option value="count">Most reports</option>
        <option value="median">Lowest median</option>
        <option value="name">Model name</option>
      </select>
    </div>
    {shown.length ? <table className="token-table">
      <thead><tr><th>Model</th><th>Median tokens</th><th>Average</th><th>Range</th><th>Reports</th></tr></thead>
      <tbody>{shown.map(r => <tr key={r.model}>
        <th scope="row">{r.model}</th>
        <td data-label="Median tokens"><strong>{fmt(r.median)}</strong>
          <div className="token-track" aria-hidden="true"><div style={{width: (r.median / max * 100) + "%"}} /></div>
        </td>
        <td data-label="Average">{fmt(r.mean)}</td>
        <td data-label="Range">{fmt(r.min)} – {fmt(r.max)}</td>
        <td data-label="Reports">{fmt(r.count)}</td>
      </tr>)}</tbody>
    </table> : <p role="status">{query.trim() ? "No reports match your search." : "No public token reports yet."} <a href="#report">How to share a report →</a></p>}
    {other.length > 0 && <details className="token-missing"><summary>Models with no public count ({fmt(other.length)})</summary>
      <p>{other.join(" · ")}</p></details>}
  </>;
}
