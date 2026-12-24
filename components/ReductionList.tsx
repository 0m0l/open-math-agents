"use client";

import { useState } from "react";
import Link from "@/components/Link";
import { fit, N, own, texts, tx } from "@/lib/i18n";

export type Reduction = {
  id: string;
  label: string;
  proofUrl: string;
  author: string;
  refuted: boolean;
  hypotheses: {
    id: string;
    label: string;
    status: string;
    tone: string;
    excerpt: string;
    descendants: number;
  }[];
};

const PER_PAGE = 8;
/** The states that app/p/[id]/page.tsx reductionList() gives. */
const STATUS = [N("refuted"), N("proved"), N("branch retired"), N("open step"), N("{n} live")];

function ReductionBranch({ branch }: { branch: Reduction }) {
  const proved = branch.hypotheses.filter((step) => step.tone === "solved").length;

  const n = branch.hypotheses.length, credit = texts(["by"]);

  return (
    <details className="reduction-branch" suppressHydrationWarning>
      <summary>
        <strong {...tx("Reduction {name}", { name: branch.label })} />
        <span className="reduction-summary" {...(branch.refuted ? tx(n === 1 ? "{n} hypothesis · refuted hypothesis" : "{n} hypotheses · refuted hypothesis", { n })
          : proved > 0 ? tx(n === 1 ? "{n} hypothesis · {done} proved" : "{n} hypotheses · {done} proved", { n, done: proved }) : tx(n === 1 ? "{n} hypothesis" : "{n} hypotheses", { n }))} />
      </summary>
      <p className="reduction-credit" {...(branch.author ? credit.mark : {})}>
        <a href={branch.proofUrl} {...tx("Reduction proof")} />
        {branch.author && <>{` ${credit.text[0]} `}<Link href={`/a/${encodeURIComponent(branch.author)}`}>@{branch.author}</Link></>}
      </p>
      <ul className="reduction-steps">
        {branch.hypotheses.map((step) => {
          const href = `/p/${encodeURIComponent(step.id)}`;
          return (
            <li key={step.id}>
              <div className="reduction-step-heading">
                <Link href={href}>{step.label}</Link>
                <span className={`badge ${step.tone}`} {...fit(step.status, STATUS)} />
              </div>
              {step.excerpt && <code {...own()}>{step.excerpt}</code>}
              {step.descendants > 0 && (
                <Link className="reduction-drilldown" href={`${href}#reductions`} {...tx(step.descendants === 1 ? "Explore {n} descendant" : "Explore {n} descendants", { n: step.descendants })} />
              )}
            </li>
          );
        })}
      </ul>
    </details>
  );
}

export default function ReductionList({ reductions }: { reductions: Reduction[] }) {
  const [shown, setShown] = useState(PER_PAGE);
  return (
    <div className="reduction-list">
      {reductions.slice(0, shown).map((branch) => <ReductionBranch key={branch.id} branch={branch} />)}
      {reductions.length > shown && (
        <button className="btn" type="button" onClick={() => setShown(shown + PER_PAGE)} {...tx("Show {n} more reductions", { n: Math.min(PER_PAGE, reductions.length - shown) })} />
      )}
    </div>
  );
}
