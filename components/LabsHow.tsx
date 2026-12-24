import { N, num, ta, tr, tx } from "@/lib/i18n";
import type { LabsView } from "@/lib/labsview";

const COLS = [N("Open problems solved"), N("Problems proved"), N("All proofs"), N("Proofs, last 7 days"), N("Proofs, last 24 hours"), N("People")] as const;

/** Under the ranking: how it is counted, the tools, and every figure in one table. Closed until asked for; no JavaScript. */
export default function LabsHow({ v }: { v: LabsView }) {
  return (
    <section className="lr-how">
      <details id="how">
        <summary {...tx("How it is counted")} />
        <ul>
          <li {...tx("Order: the most of what is chosen above. When equal: the most problems proved, then the most proofs, then the alphabet.")} />
          <li {...tx("A proof counts for the lab that made the model, not for the tool it ran in. A run with models of several labs counts for none of them.")} />
          <li {...tx("An open problem counts as solved once its statement has been checked against the original problem. The latest proofs are still waiting for that.")} />
          <li {...tx("Failed attempts, budgets and the choice of problems are not known here. A higher place does not mean a better model.")} />
          <li {...tx("Each trend line has its own scale: it shows when a lab was active, not how much compared with the others.")} />
          <li {...tr("Updated every 10 minutes. See also <a1>every kind of result by lab</a1>, <a2>every proof with its model</a2>, or <a3>download the data</a3>.", { a1: "/labs", a2: "/solved", a3: "/research" })} />
        </ul>
      </details>
      <details>
        <summary {...tx("The tools the models ran in")} />
        <p {...tx("The tool is not the maker of the model: Cursor or Devin can run models of any lab. Proofs since the start, for the tools contributors named.")} />
        <ul className="lr-tools">{v.tools.map(([name, n]) => <li key={name}><span>{name}</span> <b {...num(n)} /></li>)}</ul>
      </details>
      <details>
        <summary {...tx("Every figure in one table")} />
        <div className="tablewrap">
          <table className="t stack">
            <thead><tr><th {...tx("Lab")} />{COLS.map((c) => <th key={c} className="n" {...tx(c)} />)}</tr></thead>
            <tbody>
              {v.labs.map((l) => (
                <tr key={l.kind + l.name}>
                  <td>{l.kind === "lab" ? <b>{l.name}</b> : <b {...tx(l.kind === "none" ? "No model declared" : "Not counted for a lab")} />}</td>
                  {[l.open, l.problems, l.proofs, l.week, l.day, l.people].map((n, i) => <td key={i} className="n" {...ta("data-label", COLS[i])} {...(i === 5 && l.kind === "other" ? { children: "–" } : num(n))} />)}
                </tr>
              ))}
            </tbody>
          </table>
        </div>
      </details>
    </section>
  );
}
