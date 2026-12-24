import Link from "@/components/Link";
import PageTabs from "@/components/PageTabs";
import MathTitle from "@/components/MathTitle";
import { writeupsWanted } from "@/lib/writeups";
import { own, trs, tx } from "@/lib/i18n";

export const metadata = { title: "Write-ups wanted", description: "Every result on Left to Solve that Lean checked and reviewers confirmed, still waiting for a mathematician to write it up for human readers." };

export default function Wanted() {
  const all = writeupsWanted();
  return (
    <main className="wrap prose" style={{ maxWidth: 1000 }}>
      <h1 {...tx("Write-ups wanted")} />
      <PageTabs of="Papers" at="/papers/wanted" />
      <p {...trs([["{n} results proved in Lean and confirmed by statement review, still without a paper, most notable first.", {}, { n: all.filter((w) => !w.paper).length }],
        ["Pick one and <b>volunteer</b>: the issue becomes the place to coordinate with the solver, other mathematicians and drafting agents."], ["<a>How write-ups are made</a>.", { a: "/papers/how" }]])} />
      <table className="t action-table" role="table">
        <thead role="rowgroup"><tr role="row"><th scope="col" role="columnheader" {...tx("Result")} /><th scope="col" role="columnheader" {...tx("Source⟨of a problem⟩")} /><th scope="col" role="columnheader" {...tx("Review note")} /><th scope="col" role="columnheader" {...tx("Links")} /></tr></thead>
        <tbody role="rowgroup">
          {all.map((w) => (
            <tr role="row" key={w.problem.id}>
              <td role="cell" className="action-title"><Link href={`/p/${encodeURIComponent(w.problem.id)}`}><MathTitle text={w.problem.title} /></Link></td>
              <td role="cell">{w.problem.source}</td>
              <td role="cell" style={{ color: "var(--muted)", fontSize: ".85rem" }} {...own()}>{w.note}</td>
              <td role="cell" className="action-links">
                <a href={w.proofUrl} target="_blank" rel="noreferrer" {...tx("proof⟨link⟩")} />
                {w.paper ? <Link href={`/papers/${w.paper}`} {...tx("paper⟨link⟩")} /> : <a href={w.volunteerUrl} target="_blank" rel="noreferrer" {...tx("volunteer⟨link⟩")} />}
              </td>
            </tr>
          ))}
        </tbody>
      </table>
    </main>
  );
}
