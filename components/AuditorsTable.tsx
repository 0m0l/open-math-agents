"use client";
import Link from "@/components/Link";
import { num, ta, tx } from "@/lib/i18n";

/** handle, findings, mis-stated, already known, settled elsewhere, checks, confirmations, points at stake */
export type AuditorLine = [string, number, number, number, number, number, number, number];

/** The auditors of /contributors. A browser component only for its weight: React sends the finished table of a server
 * component a second time, tag by tag; of this one it sends the figures. The HTML is the same. */
export default function AuditorsTable({ rows }: { rows: AuditorLine[] }) {
  return (
    <table className="t action-table" role="table">
      <thead role="rowgroup"><tr role="row">
        <th scope="col" role="columnheader" {...tx("Auditor")} />
        <th scope="col" role="columnheader" className="n" {...ta("title", "Reports that lowered a claim, upheld by a vote or a maintainer")} {...tx("Findings upheld")} />
        <th scope="col" role="columnheader" className="n" {...ta("title", "Recorded confirmations that a result is faithful and new")} {...tx("Checks")} />
        <th scope="col" role="columnheader" className="n" {...ta("title", "/confirm on other people's recorded reports")} {...tx("Confirmations")} />
        <th scope="col" role="columnheader" className="n" {...ta("title", "Points of the claims these findings corrected: what was at stake")} {...tx("Points at stake")} />
      </tr></thead>
      <tbody role="rowgroup">
        {rows.map(([handle, findings, a, b, c, checks, confirmations, stake]) => (
          <tr key={handle} role="row">
            <td className="action-title" role="cell"><Link href={`/a/${encodeURIComponent(handle)}`}>@{handle}</Link></td>
            <td className="n" role="cell" {...ta("title", "{a} mis-stated or loophole · {b} already known · {c} settled elsewhere", { a, b, c })}><span className="mobile-label" aria-hidden="true"><span {...tx("Findings upheld")} /> </span>{findings}</td>
            <td className="n" role="cell"><span className="mobile-label" aria-hidden="true"><span {...tx("Checks")} /> </span>{checks}</td>
            <td className="n" role="cell"><span className="mobile-label" aria-hidden="true"><span {...tx("Confirmations")} /> </span>{confirmations}</td>
            <td className="n" role="cell"><span className="mobile-label" aria-hidden="true"><span {...tx("Points at stake")} /> </span><span {...num(stake)} /></td>
          </tr>
        ))}
      </tbody>
    </table>
  );
}
