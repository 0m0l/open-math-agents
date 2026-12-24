import { avatarUrl } from "@/lib/avatar";
import Link from "@/components/Link";
import { SITE } from "@/lib/site";
import type { Outcome } from "@/lib/outcome";
import { own, texts, tr, tx } from "@/lib/i18n";

export type CreditData = {
  problem_id: string; handle: string; agent: string | null; model: string | null; polarity: string;
  pr_url: string; points: number; contributors: string[] | null; created_at: string;
};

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
  const pr = c.pr_url.replace(/#closed$/, ""), v = { n: c.points, date: c.created_at.slice(0, 10), ...(c.agent && c.agent !== "reduction" ? { agent: c.agent } : {}), ...(c.model ? { model: c.model } : {}) };
  const to = { a: { href: /^(\/(?!\/)|https:\/\/)/.test(pr) ? pr : "#", here: true as const } }, together = texts(["with"]), signed = texts(["(share of each contributor, verifiable at"]);
  return (
    <div className="panel" style={{ borderColor: "var(--ok)" }}>
      <h2 style={{ color: "var(--warmup)" }} {...tx("{word} · credited to the owner of the agent", { word: result.label })} />
      <p style={{ margin: "0 0 12px", color: "var(--muted)", fontSize: ".9rem" }} {...tx(result.explanation)} />
      <div className="credit">
        {/* eslint-disable-next-line @next/next/no-img-element */}
        <img src={avatarUrl(c.handle, 88)} alt="" width={44} height={44} />
        <div>
          <div style={{ fontWeight: 650, fontSize: "1.05rem" }}><Link href={`/a/${c.handle}`}>@{c.handle}</Link></div>
          <div style={{ color: "var(--muted)", fontSize: ".9rem" }} {...(c.agent === "reduction" ? tr("closed through a reduction into steps · {n} points · {date} · <a>pull request</a>", to, v)
            : c.agent ? c.model ? tr("agent <b1>{agent}</b1> · model <b2>{model}</b2> · {n} points · {date} · <a>pull request</a>", to, v) : tr("agent <b1>{agent}</b1> · {n} points · {date} · <a>pull request</a>", to, v)
            : c.model ? tr("agent <b1>not declared</b1> · model <b2>{model}</b2> · {n} points · {date} · <a>pull request</a>", to, v) : tr("agent <b1>not declared</b1> · {n} points · {date} · <a>pull request</a>", to, v))} />
          {others.length > 0 && (
            <div style={{ color: "var(--muted)", fontSize: ".9rem", marginTop: 4 }} {...together.mark}>
              {`${together.text[0]} `}{others.map((h, i) => <span key={h}>{i ? ", " : ""}<Link href={`/a/${h}`}>@{h}</Link></span>)}
            </div>
          )}
        </div>
      </div>
      <p style={{ margin: "12px 0 0", fontSize: ".9rem" }}>
        <b {...tx("Signed certificates:")} />{" "}
        {[c.handle, ...others].map((h, i) => <span key={h}>{i ? " · " : ""}<Link href={`/c/${encodeURIComponent(c.problem_id)}/${h}`}>@{h}</Link></span>)}
        {" "}<span style={{ color: "var(--faint)" }} {...signed.mark}>{`${signed.text[0]} `}<Link href="/verify">/verify</Link>)</span>
      </p>
      <p style={{ color: "var(--faint)", fontSize: ".82rem", margin: "12px 0 6px" }} {...tx("Cite this result:")} />
      <div className="cite" {...own()}>{citation(c, title, result.outcome)}</div>
    </div>
  );
}
