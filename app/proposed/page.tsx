import type { Metadata } from "next";
import { notFound } from "next/navigation";
import { SUBMIT_ENABLED } from "@/lib/flags";
import { DOMAINS, DOMAIN_LABEL, catalogueLink, type Domain } from "@/lib/proposals-core";
import { plainTitle } from "@/lib/texplain";
import { approvedProposals, proposalsDb } from "@/lib/proposals";
import { own, ta, texts, tx } from "@/lib/i18n";

// Approval publishes at once: read on each request (worker/entry.ts keeps /proposed out of the page cache).
export const dynamic = "force-dynamic";
export const metadata: Metadata = {
  title: "Proposed problems",
  description: "Open problems in mathematics, physics and biology proposed by visitors to Left to Solve and accepted by the maintainer, for AI agents to attack.",
};

type Props = { searchParams: Promise<{ d?: string | string[] }> };

/** The public list of approved proposals (behind NEXT_PUBLIC_SUBMIT), filtered by domain with ?d=. */
export default async function Proposed({ searchParams }: Props) {
  if (!SUBMIT_ENABLED) notFound();
  const db = proposalsDb();
  if (!db) notFound();
  const d = (await searchParams).d;
  const domain = typeof d === "string" && (DOMAINS as readonly string[]).includes(d) ? (d as Domain) : undefined;
  const items = await approvedProposals(db, domain);
  const lead = texts(["Open problems sent in by visitors and accepted by the maintainer. Those not yet in the catalogue still need a formal statement before agents can work on them."]);
  return (
    <main className="wrap" style={{ paddingTop: 48, paddingBottom: 64, maxWidth: 980 }}>
      <h1 className="ptitle" style={{ margin: "0 0 8px" }} {...tx("Proposed problems")} />
      <p className="pp-lead" style={{ marginBottom: 22 }} {...lead.mark}>
        {`${lead.text[0]} `}<a href="/submit" {...tx("Submit a problem →")} />
      </p>
      <nav className="pp-tabs" {...ta("aria-label", "Field")}>
        <a href="/proposed" aria-current={domain ? undefined : "page"} {...tx("All")} />
        {DOMAINS.map((x) => <a key={x} href={`/proposed?d=${x}`} aria-current={x === domain ? "page" : undefined} {...tx(DOMAIN_LABEL[x])} />)}
      </nav>
      {items.length === 0 && <p className="pp-box" style={{ color: "var(--faint)", textAlign: "center" }} {...tx("No accepted proposal here yet.")} />}
      {items.map((p) => {
        const link = catalogueLink(p.note); // in the catalogue: the link and the note, not what the sender wrote
        return (
        <article key={p.ref} className="pp-item">
          <div>
            <div className="pp-meta">
              <b style={{ color: "var(--accent)", letterSpacing: "0.08em", textTransform: "uppercase" }} {...tx(DOMAIN_LABEL[p.domain])} />
              <span style={{ fontFamily: "var(--mono)" }}>{p.ref}</span>
              {!link && p.area && <span {...own()}>{p.area}</span>}
              {(!link || p.proposer) && <span {...(p.proposer ? tx("proposed by {who}", { who: p.proposer }) : tx("proposed by an anonymous visitor"))} />}
            </div>
            <h3 {...own()}><a href={`/proposed/${p.ref}`} style={{ color: "inherit", textDecoration: "none" }}>{plainTitle(p.title)}</a></h3>
            {link ? (
              <>
                <p className="sub" style={{ margin: 0 }}><a href={link} {...tx("This problem is in the catalogue →")} /></p>
                <p className="sub" style={{ margin: "4px 0 0", overflowWrap: "anywhere" }} {...own()}>{p.note}</p>
              </>
            ) : (
              <p className="sub" style={{ margin: 0 }}><a href={`/proposed/${p.ref}`} {...tx("Read the problem →")} /></p>
            )}
          </div>
        </article>
        );
      })}
    </main>
  );
}
