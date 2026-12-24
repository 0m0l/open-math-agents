import Link from "@/components/Link";
import { notFound } from "next/navigation";
import { readDoc, renderMarkdown } from "@/lib/md";
import { REPO_URL } from "@/lib/site";
import { tr, tx } from "@/lib/i18n";

export default function DocPage({ section, slug, back }: { section: string; slug: string; back: [string, string] }) {
  const d = readDoc(section, slug);
  if (!d) notFound();
  const problem = d.meta.problem;
  return (
    <main className="wrap prose">
      <div className="crumbs"><Link href={back[0]} {...tx(back[1])} /></div>
      <h1>{d.title}</h1>
      <p style={{ color: "var(--faint)" }}>{d.date}{d.author ? ` · ${d.author}` : ""}</p>
      {section === "papers" && d.meta.status === "ai-draft" ? (
        <p className="callout" {...tr("<b>AI draft, not yet checked by a mathematician.</b> It was prepared by an AI agent from the Lean proof and accepted by a community vote; the Lean proof is the reference. Mathematicians are welcome to check, correct and rewrite it: <a>volunteer</a>.",
          { a: `${REPO_URL}/issues/new?template=writeup-volunteer.yml&title=${encodeURIComponent(`Volunteer: ${problem ?? slug}`)}&problem=${encodeURIComponent(problem ?? "")}` })} />
      ) : null}
      {section === "papers" && problem ? (
        <p style={{ fontSize: ".9rem" }} {...tr("Result: <a1>{problem}</a1> · Lean proof: <a2>proofs/{problem}.lean</a2>", { a1: `/p/${encodeURIComponent(problem)}`, a2: `${REPO_URL}/blob/main/proofs/${encodeURIComponent(problem)}.lean` }, { problem })} />
      ) : null}
      <div dangerouslySetInnerHTML={{ __html: renderMarkdown(d.body) }} />
    </main>
  );
}
