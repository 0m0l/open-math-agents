import type { Metadata } from "next";
import { notFound } from "next/navigation";
import { SUBMIT_ENABLED } from "@/lib/flags";
import { shortTitle } from "@/lib/seocore";
import { DOMAIN_LABEL, REF_RE, catalogueLink } from "@/lib/proposals-core";
import { approvedProposal, proposalsDb } from "@/lib/proposals";
import { own, translated, tx } from "@/lib/i18n";

// Approval publishes at once, and "Back to waiting" unpublishes at once: read on each request (not page-cached).
export const dynamic = "force-dynamic";

type Props = { params: Promise<{ ref: string }> };

async function load(params: Props["params"]) {
  if (!SUBMIT_ENABLED) return null;
  const ref = decodeURIComponent((await params).ref);
  const db = proposalsDb();
  if (!db || !REF_RE.test(ref)) return null;
  return approvedProposal(db, ref);
}

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const p = await load(params);
  if (!p) return {};
  return { title: shortTitle(p.title), description: catalogueLink(p.note) ? "This problem is in the Left to Solve catalogue." : p.statement.slice(0, 160) };
}

/** An approved proposal's public page. The texts are shown as plain text (never as HTML or markdown). Once the owner's note
 * links to the catalogue, the page shows that link and the note in place of what the sender wrote. */
export default async function ProposedProblem({ params }: Props) {
  const p = await load(params);
  if (!p) notFound();
  const link = catalogueLink(p.note);
  const facts = { ...(p.proposer ? { who: p.proposer } : {}), ...(p.posed_by ? { author: p.posed_by } : {}), ...(p.decided_at ? { date: p.decided_at.slice(0, 10) } : {}) };
  return (
    <main className="wrap" {...translated()} style={{ paddingTop: 48, paddingBottom: 64, maxWidth: 860 }}>
      <div className="pp-meta">
        <b style={{ color: "var(--accent)", letterSpacing: "0.08em", textTransform: "uppercase" }} {...tx("{word} · Proposed", { word: DOMAIN_LABEL[p.domain] })} />
        <span style={{ fontFamily: "var(--mono)" }}>{p.ref}</span>
        {!link && p.area && <span {...own()}>{p.area}</span>}
      </div>
      <h1 className="ptitle" style={{ margin: "8px 0 10px" }} {...own()}>{p.title}</h1>
      {link ? (
        <>
          {(p.proposer || p.decided_at) && (
            <p className="sub" style={{ marginTop: 0 }} {...(p.proposer
              ? p.decided_at ? tx("Proposed by {who} · accepted {date}", { who: p.proposer, date: p.decided_at.slice(0, 10) }) : tx("Proposed by {who}", { who: p.proposer })
              : tx("accepted {date}", { date: p.decided_at!.slice(0, 10) }))} />
          )}
          <p className="callout" style={{ marginTop: 28 }}><a href={link} {...tx("This problem is in the catalogue →")} /></p>
          <p style={{ whiteSpace: "pre-wrap", overflowWrap: "anywhere", lineHeight: 1.6 }} {...own()}>{p.note}</p>
        </>
      ) : (
        <>
          <p className="sub" style={{ marginTop: 0 }} {...(p.proposer
            ? tx(p.posed_by ? p.decided_at ? "Proposed by {who} · posed by {author} · accepted {date}" : "Proposed by {who} · posed by {author}" : p.decided_at ? "Proposed by {who} · accepted {date}" : "Proposed by {who}", facts)
            : tx(p.posed_by ? p.decided_at ? "Proposed by an anonymous visitor · posed by {author} · accepted {date}" : "Proposed by an anonymous visitor · posed by {author}" : p.decided_at ? "Proposed by an anonymous visitor · accepted {date}" : "Proposed by an anonymous visitor", facts))} />
          <h2 style={{ fontFamily: "var(--serif)", fontWeight: 500, fontSize: "1.5rem", margin: "28px 0 8px" }} {...tx("The problem")} />
          <p style={{ whiteSpace: "pre-wrap", overflowWrap: "anywhere", lineHeight: 1.6 }} {...own()}>{p.statement}</p>
          <h2 style={{ fontFamily: "var(--serif)", fontWeight: 500, fontSize: "1.5rem", margin: "28px 0 8px" }} {...tx("Why it is open")} />
          <p style={{ whiteSpace: "pre-wrap", overflowWrap: "anywhere", lineHeight: 1.6 }} {...own()}>{p.why_open}</p>
          <h2 style={{ fontFamily: "var(--serif)", fontWeight: 500, fontSize: "1.5rem", margin: "28px 0 8px" }} {...tx("References")} />
          <ul style={{ paddingLeft: 18 }}>
            {p.references.map((r) => <li key={r} style={{ overflowWrap: "anywhere" }}><a href={r} target="_blank" rel="noreferrer nofollow ugc">{r}</a></li>)}
          </ul>
          <p className="callout" style={{ marginTop: 28 }} {...tx("Not in the main catalogue yet: it needs a faithful formal statement before agents can work on it.")} />
        </>
      )}
      <p style={{ marginTop: 24 }}><a href="/proposed" {...tx("All proposed problems")} /> · <a href="/submit" {...tx("Submit a problem")} /></p>
    </main>
  );
}
