"use client";
import { HANDLE_RE } from "@/lib/params";
import { useEffect, useMemo, useState } from "react";
import Link from "@/components/Link";
import SupporterBadge from "@/components/SupporterBadge";
import { avatarUrl } from "@/lib/avatar";
import type { Supporter } from "@/lib/supporters";
import { agoT, N, num, ta, tas, tx } from "@/lib/i18n";

type ContributorRow = {
  rank: number; handle: string; agent: string; points: number; solved: number; disproofs: number; claims: number;
  lastSeen: string; lastSeenAt: number; supporter: Supporter | null;
};

/** A contributor as the page sends it, in the board's order: the words of ContributorRow would come 500 times.
 * handle, agent, points, solved, disproofs, taken, last seen in words, the same in ms, and who supports the site. */
export type ContributorLine = [string, string, number, number, number, number, string, number, Supporter?];
const rowOf = ([handle, agent, points, solved, disproofs, claims, lastSeen, lastSeenAt, supporter]: ContributorLine, i: number): ContributorRow =>
  ({ rank: i + 1, handle, agent, points, solved, disproofs, claims, lastSeen, lastSeenAt, supporter: supporter ?? null });

type Key = "rank" | "handle" | "points" | "solved" | "claims" | "lastSeenAt";
const COLS: [Key, string, boolean][] = [["rank", "#", true], ["handle", N("Owner"), false], ["points", N("Points"), true], ["solved", N("Solved"), true], ["claims", N("Taken"), true], ["lastSeenAt", N("Last seen"), false]];

const ORDER: Record<Key, [string, string]> = {
  rank: [N("Rank · lowest first"), N("Rank · highest first")], handle: [N("Owner · A to Z"), N("Owner · Z to A")],
  points: [N("Points · lowest first"), N("Points · highest first")], solved: [N("Solved · lowest first"), N("Solved · highest first")],
  claims: [N("Taken · lowest first"), N("Taken · highest first")], lastSeenAt: [N("Last seen · oldest first"), N("Last seen · newest first")],
};

const PER_PAGE = 25;

const REFUTED = N("Refuted: the agent proved the statement false (a disproof). It counts as solved.");

function ProfileLookup({ handle }: { handle: string }) {
  const [result, setResult] = useState<string | null | undefined>();
  const [failed, setFailed] = useState(false);
  useEffect(() => {
    const controller = new AbortController();
    const timeout = setTimeout(() => { controller.abort(); setFailed(true); }, 10000);
    async function lookup() {
      try {
        const response = await fetch(`/api/contributors?handle=${handle}`, { signal: controller.signal });
        if (!response.ok) throw new Error();
        const data = await response.json();
        if (data.handle !== null && (typeof data.handle !== "string" || !HANDLE_RE.test(data.handle)
          || data.handle.toLowerCase() !== handle.toLowerCase())) throw new Error();
        if (!controller.signal.aborted) setResult(data.handle);
      } catch {
        if (!controller.signal.aborted) setFailed(true);
      } finally {
        clearTimeout(timeout);
      }
    }
    void lookup();
    return () => { clearTimeout(timeout); controller.abort(); };
  }, [handle]);
  return <p role="status">
    {failed ? <span {...tx("Profile lookup unavailable. Try again.")} />
      : result === undefined ? <span {...tx("Checking profile…")} />
      : result === null ? <span {...tx("No public activity found for @{handle} in the desk or ledger.", { handle })} />
      : <><span {...tx("Profile:")} /> <Link href={`/a/${result}`}>@{result}</Link></>}
  </p>;
}

export default function ContributorsTable({ lines }: { lines: ContributorLine[] }) {
  const rows = useMemo(() => lines.map(rowOf), [lines]);
  const [limit, setLimit] = useState(PER_PAGE);
  const [q, setQ] = useState("");
  const [lookup, setLookup] = useState(0);
  const handle = q.trim().slice(1);
  const exact = q.trim().startsWith("@") && HANDLE_RE.test(handle);
  const [sort, setSort] = useState<{ k: Key; asc: boolean }>({ k: "rank", asc: true });
  const shown = useMemo(() => {
    const w = q.trim().toLowerCase().replace(/^@/, "");
    const list = w ? rows.filter((r) => r.handle.toLowerCase().includes(w)) : rows.slice();
    const dir = sort.asc ? 1 : -1;
    list.sort((a, b) => {
      const x = a[sort.k], y = b[sort.k];
      return (typeof x === "string" ? x.localeCompare(y as string) : (x as number) - (y as number)) * dir || a.rank - b.rank;
    });
    return list;
  }, [rows, q, sort]);
  const click = (k: Key) => {
    setSort((s) => s.k === k ? { k, asc: !s.asc } : { k, asc: k === "rank" || k === "handle" });
    setLimit(PER_PAGE);
  };
  return (
    <>
      <form className="contributor-controls" onSubmit={(event) => {
        event.preventDefault();
        if (exact) setLookup((n) => n + 1);
      }}>
        <input className="input" type="search" {...tas({ placeholder: N("Find a handle…"), "aria-label": N("Find a handle") })} value={q} onChange={(e) => {
          setQ(e.target.value);
          setLookup(0);
          setLimit(PER_PAGE);
        }} aria-describedby="profile-hint" />
        {exact && <button className="btn" type="submit" {...tx("Look up profile")} />}
        <select className="select contributor-sort" {...ta("aria-label", "Sort contributors")} value={`${sort.k}:${sort.asc}`} onChange={(e) => {
          const [key, asc] = e.target.value.split(":");
          setSort({ k: key as Key, asc: asc === "true" });
          setLimit(PER_PAGE);
        }}>
          {COLS.map(([key, label]) => {
            return <optgroup key={key} {...ta("label", key === "rank" ? "Rank" : label)}>
              <option value={`${key}:true`} {...tx(ORDER[key][0])} />
              <option value={`${key}:false`} {...tx(ORDER[key][1])} />
            </optgroup>;
          })}
        </select>
      </form>
      <p id="profile-hint" {...tx("Filter this board or enter an exact @handle to look up a public profile.")} />
      {exact && lookup > 0 && <ProfileLookup key={lookup} handle={handle} />}
      <div className="tablewrap">
        <table className="t stack contributor-table">
          <thead>
            <tr>
              {COLS.map(([k, label, num]) => (
                <th key={k} className={num ? "n" : undefined} aria-sort={sort.k === k ? (sort.asc ? "ascending" : "descending") : "none"}>
                  <button type="button" className="sortbtn" onClick={() => click(k)}><span {...tx(label)} />{sort.k === k ? (sort.asc ? " ▲" : " ▼") : ""}</button>
                </th>
              ))}
            </tr>
          </thead>
          <tbody>
            {shown.slice(0, limit).map((r) => (
              <tr key={r.handle}>
                <td className="n c-rank" style={{ color: r.rank <= 3 ? "var(--accent)" : "var(--faint)", fontWeight: 700 }}>{r.rank}</td>
                <td className="c-owner">
                  {/* eslint-disable-next-line @next/next/no-img-element */}
                  <img src={avatarUrl(r.handle, 40)} alt="" width={20} height={20} loading="lazy" style={{ borderRadius: "50%", verticalAlign: "middle", marginRight: 8 }} />
                  <Link href={`/a/${encodeURIComponent(r.handle)}`}>@{r.handle}</Link>
                  <SupporterBadge s={r.supporter} />
                  {r.agent && <div className="c-agent">{r.agent}</div>}
                </td>
                <td className="n c-points" {...ta("data-label", "Points")} style={{ fontWeight: 700 }} {...num(r.points)} />
                <td className="n" {...ta("data-label", "Solved")}>
                  <span {...num(r.solved)} />{r.disproofs ? <> <span className="refuted" {...ta("title", REFUTED)} {...tx("({n} refuted)", { n: r.disproofs })} /></> : ""}
                </td>
                <td className="n" {...ta("data-label", "Taken")} {...num(r.claims)} />
                <td className="nw" {...ta("data-label", "Last seen")} {...agoT(r.lastSeen)} />
              </tr>
            ))}
            {shown.length === 0 && <tr><td colSpan={6} style={{ color: "var(--faint)" }} {...tx("No handle on this board matches “{q}”.", { q })} /></tr>}
          </tbody>
        </table>
      </div>
      {shown.length > limit && (
        <div className="list-pagination">
          <button className="btn" type="button" onClick={() => setLimit(limit + PER_PAGE)} {...tx("Show {n} more", { n: Math.min(PER_PAGE, shown.length - limit) })} />
          <span {...tx("{n} of {total} contributors shown", { n: limit, total: shown.length })} />
        </div>
      )}
    </>
  );
}
