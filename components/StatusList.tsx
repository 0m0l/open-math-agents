"use client";
import Link from "@/components/Link";

/** One line of /status, prepared on the server (app/status/page.tsx). */
export type StatusLine = {
  id: string;
  title: string;
  date: string;
  summary: string;
  sources: string[];
  /** the claimed ones: no longer in the catalogue (then its id is the title, without a link) */
  gone?: true;
  /** the claimed ones: a Lean proof was checked here since */
  proved?: true;
};

const Sources = ({ list }: { list: string[] }) => <>{list.map((s, i) => <span key={s}>{i ? " · " : ""}<a href={s} target="_blank" rel="noreferrer">source {i + 1}</a></span>)}</>;

/** The two lists of /status. A browser component only for its weight: React sends the finished lines of a server component
 * a second time, tag by tag; of this one it sends the rows. The HTML is the same. */
export default function StatusList({ rows, claimed }: { rows: StatusLine[]; claimed?: boolean }) {
  return (
    <ul>
      {rows.map((r) => claimed ? (
        <li key={r.id}>{r.gone ? r.id : <Link href={`/p/${encodeURIComponent(r.id)}`}>{r.title}</Link>} · {r.date}{r.proved ? <b> · a Lean proof has since been checked here</b> : null}<br /><span style={{ color: "var(--muted)" }}>{r.summary}</span> <Sources list={r.sources} /></li>
      ) : (
        <li key={r.id} id={r.id}><b>{r.title}</b> · {r.date}<br /><span style={{ color: "var(--muted)" }}>{r.summary}</span> <Sources list={r.sources} /></li>
      ))}
    </ul>
  );
}
