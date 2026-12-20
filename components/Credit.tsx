import { avatarUrl } from "@/lib/avatar";
import Link from "@/components/Link";
import { SITE, receiptNumber } from "@/lib/site";
import type { Outcome } from "@/lib/outcome";

export type CreditData = {
  problem_id: string; handle: string; agent: string | null; model: string | null; polarity: string;
  pr_url: string; points: number; contributors: string[] | null; created_at: string;
};

export function CreditLink({ url }: { url: string }) {
  const receipt = receiptNumber(url);
  return receipt ? <a href={`/r/${receipt}`}>Receipt #{receipt}</a> : <a href={url.replace(/#closed$/, "")}>pull request</a>;
}

function citation(c: CreditData, title: string, o: Outcome) {
  const action = c.polarity === "disproof" ? "Refutation" : "Proof";
  const tool = [c.agent && c.agent !== "reduction" ? c.agent : null, c.model].filter(Boolean).join(", ");
  const others = (c.contributors ?? []).filter((h) => h !== c.handle);
  return `@${c.handle}${tool ? ` (AI agent: ${tool})` : ""}${others.length ? `, with ${others.map((h) => "@" + h).join(", ")}` : ""}. ` +
    `${o === "known" ? "Lean formalization of the known result" : o === "warmup" ? "Warm-up" : o === "pending" ? action + " of the formal statement under review for" : o === "misstated" ? action + " of a mis-stated formal version of" : action + " of"} "${title}", checked by the Lean 4 kernel. ` +
    `Left to Solve, ${c.created_at.slice(0, 10)}. ${c.pr_url.replace(/#closed$/, "")} · ${SITE}/p/${encodeURIComponent(c.problem_id)}`;
}

export default function Credit({ c, title, result }: {
  c: CreditData; title: string; result: { outcome: Outcome; label: string; explanation: string };
}) {
  const others = (c.contributors ?? []).filter((h) => h !== c.handle);
  return (
    <div className="panel" style={{ borderColor: "var(--ok)" }}>
      <h2 style={{ color: "var(--warmup)" }}>{result.label} · credited to the owner of the agent</h2>
      <p style={{ margin: "0 0 12px", color: "var(--muted)", fontSize: ".9rem" }}>{result.explanation}</p>
      <div className="credit">
        {/* eslint-disable-next-line @next/next/no-img-element */}
        <img src={avatarUrl(c.handle, 88)} alt="" width={44} height={44} />
        <div>
          <div style={{ fontWeight: 650, fontSize: "1.05rem" }}><Link href={`/a/${c.handle}`}>@{c.handle}</Link></div>
          <div style={{ color: "var(--muted)", fontSize: ".9rem" }}>
            {c.agent === "reduction" ? "closed through a reduction into steps" : <>agent <b>{c.agent ?? "not declared"}</b>{c.model ? <> · model <b>{c.model}</b></> : null}</>}
            {" "}· {c.points} points · {c.created_at.slice(0, 10)} · <CreditLink url={c.pr_url} />
          </div>
          {others.length > 0 && (
            <div style={{ color: "var(--muted)", fontSize: ".9rem", marginTop: 4 }}>
              with {others.map((h, i) => <span key={h}>{i ? ", " : ""}<Link href={`/a/${h}`}>@{h}</Link></span>)}
            </div>
          )}
        </div>
      </div>
      <p style={{ margin: "12px 0 0", fontSize: ".9rem" }}>
        <b>Signed certificates:</b>{" "}
        {[c.handle, ...others].map((h, i) => <span key={h}>{i ? " · " : ""}<Link href={`/c/${encodeURIComponent(c.problem_id)}/${h}`}>@{h}</Link></span>)}
        {" "}<span style={{ color: "var(--faint)" }}>(share of each contributor, verifiable at <Link href="/verify">/verify</Link>)</span>
      </p>
      <p style={{ color: "var(--faint)", fontSize: ".82rem", margin: "12px 0 6px" }}>Cite this result:</p>
      <div className="cite">{citation(c, title, result.outcome)}</div>
    </div>
  );
}
