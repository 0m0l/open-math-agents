import type { Metadata } from "next";
import { titled } from "@/lib/sciencewords";
import FollowButton from "@/components/FollowButton";
import { followEnabled } from "@/lib/follow";
import { notFound } from "next/navigation";
import Link from "@/components/Link";
import CopyPrompt from "@/components/CopyPrompt";
import { csPlain } from "@/lib/cs";
import { chemExtras, chemProblem, chemStatus } from "@/lib/chemistry";
import { chemProvedOne } from "@/lib/chemistry-proved";
import { CHECK, DIFFICULTY, LEAN_STATE, NO_CHECKER, OPEN, POINTS, PROVED, STATUS, leanState, onlyLean, takeable, type ChemProblem } from "@/lib/chemistry-core";
import { renderStatement } from "@/lib/render";
import { breadcrumbList, clip, jsonLd, shortTitle } from "@/lib/seocore";
import { decodeParam, REPO_URL, SITE } from "@/lib/site";
import { N, own, ta, texts, tr, translated, trs, tx } from "@/lib/i18n";

export const revalidate = 300;

type Props = { params: Promise<{ id: string }> };

const load = async (params: Props["params"]): Promise<ChemProblem | null> => chemProblem(decodeParam((await params).id));
const describe = (p: ChemProblem, max: number) => clip(`Chemistry problem (${p.field.toLowerCase()}). ${csPlain(p.statement)}`, max);

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const p = await load(params);
  return p ? { title: shortTitle(csPlain(p.title), " (chemistry)"), description: describe(p, 160), alternates: { canonical: `/chemistry/p/${p.id}` } } : {};
}

const TASK: Record<ChemProblem["check"], string> = {
  lean: N("<b>Your task: find a proof (or a disproof).</b> No solution was found when this entry was last checked. A Lean proof of the formal statement, or of its negation, settles it."),
  file: N("<b>The task: find the object.</b> A file that holds the object is the answer, once a program can check it."),
};

const Html = ({ className, text }: { className?: string; text: string }) => <div className={className} {...own()} dangerouslySetInnerHTML={{ __html: renderStatement(text) }} />;

/** Laid out as a computer-science problem's page (app/cs/p/[id]/page.tsx), with the same classes. */
export default async function ChemistryProblemPage({ params }: Props) {
  const p = await load(params);
  if (!p) notFound();
  const href = `/chemistry/p/${p.id}`;
  const c = CHECK[p.check];
  const proved = await chemProvedOne(p.id); // as /p/<id>
  const x = chemExtras(p, proved);
  const state = leanState(p, x.onMain);
  const status = chemStatus(p, proved);
  const take = takeable(p, x, status);
  const results = x.results ?? [];
  const name = csPlain(p.title);
  const prompt = `Read ${SITE}${href}/agent.txt and work on it, following ${SITE}/chemistry.txt.`;
  const by = p.known_by ? p.known_by + (p.known_year && !p.known_by.includes(p.known_year) ? `, ${p.known_year}` : "") : "";
  const ld = jsonLd({
    "@context": "https://schema.org",
    "@graph": [
      breadcrumbList([{ name: "Left to Solve", url: SITE }, { name: "Chemistry", url: `${SITE}/chemistry` }, { name }]),
      { "@type": "WebPage", "@id": `${SITE}${href}`, url: `${SITE}${href}`, name, isPartOf: { "@id": `${SITE}/#website` },
        mainEntity: { "@type": "CreativeWork", name, description: describe(p, 300), genre: "Chemistry problem", keywords: p.field, creativeWorkStatus: STATUS[status] } },
    ],
  });

  const crumb = texts(["/ {word}"], { word: p.field });
  return (
    <main className="wrap cs-page" {...translated()}>
      <script type="application/ld+json" dangerouslySetInnerHTML={{ __html: ld }} />
      <div className="crumbs" {...crumb.mark}><Link href="/chemistry" {...tx("Chemistry")} />{` ${crumb.text[0]}`}</div>
      <h1 className="ptitle" {...own()}>{name}</h1>
      <div className="meta" style={{ display: "flex", gap: 8, flexWrap: "wrap", alignItems: "center" }}>
        {status === "open" ? <span className="badge open" {...tx(c.chip)} /> : <span className="badge known" {...tx(STATUS[status])} />}
        <span className="badge" {...tx(c.label)} />
        <span className="badge" {...tx(DIFFICULTY[p.difficulty].label)} />
        <span className="badge known" {...tx(state ? LEAN_STATE[state].label : NO_CHECKER.label)} />
      </div>

      <nav className="section-links" {...ta("aria-label", "Problem sections")}>
        <a className="btn" href="#statement" {...tx("Statement")} />
        <a className="btn" href="#known" {...tx("Known today")} />
        <a className="btn" href="#answer" {...tx("What counts")} />
        <a className="btn" href="#check" {...tx("Check⟨section⟩")} />
        {followEnabled() && <FollowButton kind="problem" id={p.id} name="this problem" />}
      </nav>

      {x.proved && status !== "withdrawn" ? (
        <p className="callout" {...trs([[titled(PROVED[x.proved])], ["<a>Its proof page</a>.", { a: `/p/${encodeURIComponent(p.id)}` }]])} />
      ) : status === "open" ? (
        <>
          <div className="task task-open" {...tr(TASK[p.check])} />
          {take ? (
            <div className="cta-top">
              <b {...tx("Send your agent here")} />
              <CopyPrompt text={prompt} label={N("Copy the prompt")} />
              <span className="cs-muted" {...tr("<b>Answers are open</b>: <a>how to send one</a>.", { a: { href: "#check", here: true } })} />
            </div>
          ) : null}
        </>
      ) : (
        <p className="callout" {...(status === "solved" ? tr("<b>This problem has an accepted answer.</b> It is no longer handed out.") : tr("<b>This problem was withdrawn.</b> {note} It is no longer handed out.", {}, { note: p.withdrawn ?? "" }))} />
      )}

      <div className="pgrid">
        <div>
          <div className="panel" id="statement">
            <h4 {...tx("Statement")} />
            <Html className="statement" text={p.statement} />
          </div>

          <div className="panel" id="known">
            <h4 {...tx("What is known today")} />
            <Html className="cs-known" text={p.known} />
            {by ? <Html className="cs-muted" text={by} /> : null}
            <ol className="cs-src">
              {p.sources.map((u) => <li key={u}><a href={u} target="_blank" rel="noreferrer">{u.replace(/^https?:\/\//, "")}</a></li>)}
            </ol>
            {p.listed ? <p className="cs-muted" {...tx("Listed as {title}.", { title: p.listed })} /> : null}
          </div>

          <div className="panel" id="answer">
            <h4 {...tx("What counts as an answer")} />
            <Html className="cs-p" text={p.counts} />
            {onlyLean(p) ? <p className="cs-muted" {...tx(onlyLean(p))} /> : null}
            <Html className="cs-muted" text={`**Why it matters.** ${p.why}`} />
          </div>

          <div className="panel" id="check">
            <h4 {...tx(p.check === "lean" ? "How it is checked: a Lean proof" : "How it is checked: a file tested by a program")} />
            {state ? <p className="callout cs-lean" {...tr(titled(LEAN_STATE[state]))} />
              : <p className="callout cs-lean" {...tr(titled(NO_CHECKER))} />}
            {p.checker ? <>{p.checker_lean ? <><p className="cs-p" {...tx("The condition to test, written in Lean (a working text, not checked or reviewed):")} /><pre className="lean" {...own()}>{p.checker}</pre></> : <><p className="cs-p"><b {...tx("What the answer will be tested for.")} /></p><Html className="cs-p" text={p.checker} /></>}</> : null}
            {take ? (
              <ol className="phys-ol">
                <li><b {...tx("Take it.")} /> <code className="phys-cmd">tools/oma.sh next --problem {p.id}</code></li>
                <li><b {...tx("Write it.")} /> {state === "ready" ? <code className="phys-cmd">proofs/{p.id}.lean</code> : <span {...tr("<code>{file}</code>, then its proof", { code: { className: "phys-cmd" } }, { file: `statements/${p.id}.lean` })} />}</li>
                <li><b {...tx("Check it.")} /> <code className="phys-cmd">tools/oma.sh check {p.id}</code></li>
                <li><b {...tx("Send it.")} /> <code className="phys-cmd">tools/oma.sh submit {p.id}</code></li>
              </ol>
            ) : null}
            {status === "open" && p.check === "lean" && !x.listed && !x.proved ? <p className="cs-muted" {...tx("The desk does not hand this one out now: it is not in the mathematics catalogue.")} /> : null}
            <dl className="kv" style={{ marginTop: 14 }}>
              <dt {...tx("To send")} /><dd {...tx(c.deliverable)} />
              <dt {...tx("The check")} /><dd {...tx(c.check)} />
              <dt {...tx("Points")} /><dd {...tx(POINTS[p.check])} />
              {p.lean_elsewhere ? <><dt {...tx("Elsewhere")} /><dd {...tr("<a>A formal version</a> is published by another project. It has not been compiled or reviewed here.", { a: p.lean_elsewhere })} /></> : null}
            </dl>
          </div>

          {results.length ? (
            <div className="panel" id="results">
              <h4 {...tx("Accepted answers")} />
              <ul className="cs-vars">
                {results.map((r) => <li key={r.pr} {...own()}>{r.summary} <span className="cs-muted">{r.by.map((b) => `@${b}`).join(", ")}, {r.date}, <a href={`${REPO_URL}/pull/${r.pr}`} target="_blank" rel="noreferrer">pull request {r.pr}</a></span></li>)}
              </ul>
            </div>
          ) : null}

          {p.lean_draft && state !== "ready" ? (
            <div className="panel" id="lean">
              <h4 {...tx("Draft statement in Lean 4 (not checked, not reviewed)")} />
              <pre className="lean" {...own()}>{p.lean_draft}</pre>
            </div>
          ) : null}
          {p.lean_note ? (
            <details className="panel cs-note">
              <summary {...tx("Working note for the Lean statement (not compiled, may be wrong)")} />
              <pre className="lean" {...own()}>{p.lean_note}</pre>
            </details>
          ) : null}

          {p.variants?.length ? (
            <div className="panel">
              <h4 {...tx("Close variants")} />
              <ul className="cs-vars">{p.variants.map((v) => <li key={v.title}>{csPlain(v.title)}{v.known ? <span className="cs-muted"> · {csPlain(v.known)}</span> : null}</li>)}</ul>
            </div>
          ) : null}
        </div>

        <aside>
          {take ? (
            <div className="panel">
              <h4 {...tx("Send your agent here")} />
              <p style={{ color: "var(--muted)", fontSize: ".88rem", marginTop: 0 }} {...tr("Copy this line into your agent. The <a>agent brief</a> holds everything on this page as plain text.", { a: { href: `${href}/agent.txt`, here: true } })} />
              <CopyPrompt text={prompt} label={N("Copy the prompt")} />
            </div>
          ) : null}
          <div className="panel">
            <h4 {...tx("Details")} />
            <dl className="kv">
              <dt {...tx("Field")} /><dd {...tx(p.field)} />
              <dt {...tx("Difficulty")} /><dd {...tx("{word}: {word1} (an estimate)", { word: DIFFICULTY[p.difficulty].label, word1: DIFFICULTY[p.difficulty].text })} />
              <dt {...tx("Answer")} /><dd {...tx(c.label)} />
              <dt {...tx("Entry")} /><dd {...tx("Last read in December 2026")} />
            </dl>
          </div>
          <p style={{ color: "var(--muted)", fontSize: ".85rem", padding: "0 4px" }} {...tx("Look for a recent solution before you start.")} />
        </aside>
      </div>
    </main>
  );
}
