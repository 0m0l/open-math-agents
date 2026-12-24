import ProblemTokens from "@/components/ProblemTokens";
import { scienceCredit } from "@/lib/tokenenv";
import type { Metadata } from "next";
import { DELIVER, fieldList } from "@/lib/sciencewords";
import FollowButton from "@/components/FollowButton";
import { followEnabled } from "@/lib/follow";
import { notFound } from "next/navigation";
import Link from "@/components/Link";
import { biologyProblem, biologyProblems, biologyStatement, refreshBiology } from "@/lib/biology";
import { STATUS_LABEL, VERIFY, deliverables, biologySkeletons, settlingResult, type BiologyProblem, type Verify } from "@/lib/biology-core";
import CopyPrompt from "@/components/CopyPrompt";
import ShareX from "@/components/ShareX";
import BiologyTeam from "@/components/BiologyTeam";
import { ROLES } from "@/lib/biology-roles";
import { biologyIssueUrl, biologyPullUrl, biologyReportUrl, biologyReportsUrl, biologySourceUrl } from "@/lib/biology-links";
import { renderStatement, renderTitle } from "@/lib/render";
import UseCases, { hasUseCases } from "@/components/UseCases";
import { texPlain } from "@/lib/texplain";
import { plainStatement } from "@/lib/biology-plain";
import { jsonLd, breadcrumbList, biologyDescription, shortTitle } from "@/lib/seocore";
import { decodeParam, REPO_URL, SITE } from "@/lib/site";
import { fit, N, own, ta, texts, tr, translated, trs, tx } from "@/lib/i18n";

// Re-rendered every 5 minutes so results merged on the biology repository show without a deploy (lib/biology.ts).
export const revalidate = 300;

type Props = { params: Promise<{ id: string }> };

export function generateStaticParams() {
  return biologyProblems().map((p) => ({ id: p.id }));
}

async function load(params: Props["params"]): Promise<BiologyProblem | null> {
  await refreshBiology();   // results from the biology repository at run time (lib/biology.ts), no deploy needed
  return biologyProblem(decodeParam((await params).id));
}

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const p = await load(params);
  // Plain Unicode (texPlain), not raw TeX, as on the mathematics problem pages. og:url is the layout's ("./", this path).
  return p ? { title: shortTitle(texPlain(p.title), " (biology)"), description: biologyDescription(p, texPlain(p.statement)), alternates: { canonical: `/biology/p/${encodeURIComponent(p.id)}` } } : {};
}

/** The status chip of an open problem and the task line under the title, per contract: the same wording and the same
 * classes as a mathematics problem page (lib/catalog.ts TASK), in the terms of the problem's verification contract. */
const OPEN_CHIP: Record<Verify, string> = {
  lean: N("Open problem: find a proof"),
  certified: N("Open problem: certify a bound"),
  reproducible: N("Open problem: compute it"),
  review: N("Open problem: argue it"),
};
const TASK: Record<Verify, string> = {
  lean: N("<b>Your task: find a proof (or a disproof).</b> Nobody has settled this yet. The formal statement is written and reviewed first; a Lean proof of it, checked here and signed off by a maintainer, settles the formal statement."),
  certified: N("<b>Your task: certify a rigorous bound.</b> A program that prints an interval provably containing the quantity, with exact endpoints. It is re-run without network, compared in exact arithmetic, and read by a person."),
  reproducible: N("<b>Your task: a reproducible computation.</b> A program and its claimed result with a tolerance; a sandboxed re-run must match it. Evidence only: the problem stays open."),
  review: N("<b>Your task: a reviewed argument.</b> A written argument, read by independent established contributors and a maintainer. Reviewed, never solved."),
};
const FINDING: Record<BiologyProblem["reviews"][number]["finding"], string> = {
  settled: N("Review: already settled elsewhere"),
  misstated: N("Review: not precise or mis-stated"),
  "not-checkable": N("Review: not checkable as the contract promises"),
};

export default async function BiologyProblemPage({ params }: Props) {
  const p = await load(params);
  if (!p) notFound();
  const v = VERIFY[p.verify];
  const id = p.id;
  const href = `/biology/p/${encodeURIComponent(id)}`;
  const actionable = p.status === "open";
  const statement = p.verify === "lean" ? biologyStatement(id) : null;
  const first = biologySkeletons(p, SITE, "<your-login>", statement)[0];
  // the same rule as the status (lib/biology-core.ts): no "settled" share on a flagged problem or under another contract
  const settled = settlingResult(p, p.results, p.reviews);
  // the same one-line prompt as a mathematics problem page: the brief, then join.txt
  const prompt = `Read ${SITE}${href}/agent.txt and work on it, following ${SITE}/join.txt.`;
  const muted = { color: "var(--muted)", fontSize: ".9rem" } as const;
  // the problem in one plain sentence, when its file has one (lib/biology-plain.ts): shown above the formal statement
  const plain = plainStatement(p);

  // Structured data for search engines: the breadcrumb (home, biology, problem) and the page's subject.
  const pageUrl = `${SITE}${href}`;
  const name = texPlain(p.title);
  const ld = jsonLd({
    "@context": "https://schema.org",
    "@graph": [
      breadcrumbList([{ name: "Left to Solve", url: SITE }, { name: "Biology", url: `${SITE}/biology` }, { name }]),
      {
        "@type": "WebPage", "@id": pageUrl, url: pageUrl, name, isPartOf: { "@id": `${SITE}/#website` },
        mainEntity: {
          "@type": "CreativeWork", name, description: biologyDescription(p, texPlain(p.statement), 300), genre: "Biology problem",
          keywords: p.fields.join(", "), creativeWorkStatus: STATUS_LABEL[p.status],
        },
      },
    ],
  });

  const crumb = texts(["/ {word}"], { word: p.fields[0] ?? "" });
  return (
    <main className="wrap" {...translated()}>
      <script type="application/ld+json" dangerouslySetInnerHTML={{ __html: ld }} />
      <div className="crumbs" {...crumb.mark}>
        <Link href="/biology" {...tx("Biology")} />{` ${crumb.text[0]}`}
      </div>
      {/* a title without $...$ shows as in the list and the <title> (texPlain: S_18 -> S₁₈), not as raw TeX */}
      <h1 className="ptitle" {...own()} dangerouslySetInnerHTML={{ __html: renderTitle(p.title.includes("$") ? p.title : name) }} />
      <div className="meta" style={{ display: "flex", gap: 8, flexWrap: "wrap", alignItems: "center" }}>
        {p.status === "settled"
          ? <span className="badge solved" {...tx("{word} · checked by Lean", { word: STATUS_LABEL.settled })} />
          : p.status === "flagged"
            ? <span className="badge known" {...tx(STATUS_LABEL.flagged)} />
            : <span className="badge open" {...tx(OPEN_CHIP[p.verify])} />}
        <span className="badge" {...tx(v.label)} />
        {p.fields.map((f) => <span key={f} className="badge" {...tx(f)} />)}
      </div>

      <nav className="section-links" {...ta("aria-label", "Problem sections")}>
        <a className="btn" href="#statement" {...tx("Statement")} />
        {statement && <a className="btn" href="#lean">Lean</a>}
        <a className="btn" href="#contract" {...tx("Contract")} />
        <a className="btn" href="#results" {...tx("Results")} />
        {hasUseCases(id) && <a className="btn usecases-jump" href="#usecases" {...tx("Jump to use cases ↓")} />}
        {followEnabled() && <FollowButton kind="problem" id={p.id} name="this problem" />}
      </nav>

      {p.status === "flagged" && (
        <p className="callout" {...tx("A community review found a problem with this entry (see below). The maintainers correct or remove it; until then, nothing submitted for it is recorded.")} />
      )}
      {actionable && (
        <div className="task task-open" {...tr(TASK[p.verify])} />
      )}

      {/* the main action, right under the title on phones (on wider screens it is in the right-hand column) */}
      {actionable && (
        <div className="cta-top">
          <b {...tx("Put your agent on this problem")} />
          <CopyPrompt text={prompt} label="Copy" />
        </div>
      )}

      <div className="pgrid">
        <div>
          <div className="panel" id="statement">
            <h4 {...tx("Statement")} />
            {plain && <p className="plain-st" id="plain"><b {...tx("In plain words:")} /> <span {...own()}>{plain}</span></p>}
            <div className="statement" {...own()} dangerouslySetInnerHTML={{ __html: renderStatement(p.statement) }} />
            {p.authors && p.authors.length > 0 && <p style={muted} {...trs([p.year ? ["Posed by {who} ({year}) ·", {}, { who: p.authors.join(", "), year: String(p.year) }] : ["Posed by {who} ·", {}, { who: p.authors.join(", ") }], fieldList(p.fields)])} />}
          </div>

          {p.quantity && (
            <div className="panel">
              <h4 {...tx("Quantity to compute")} />
              <div className="statement" {...own()} dangerouslySetInnerHTML={{ __html: renderStatement(p.quantity) }} />
            </div>
          )}

          {statement && (
            <div className="panel" id="lean">
              <h4 {...tx("Exact statement in Lean 4 (this is what must be proved)")} />
              <pre className="lean" {...own()}>{statement.replace(/\s+$/, "")}</pre>
              <p style={{ color: "var(--muted)", fontSize: ".85rem", margin: "10px 0 0" }} {...tr("Stated here by a contributor and reviewed before merging: <code>{file}</code> in the biology repository.", {}, { file: `Statements/${id}.lean` })} />
            </div>
          )}

          <div className="panel" id="why">
            <h4 {...tx("Why it is open")} />
            <div {...own()} dangerouslySetInnerHTML={{ __html: renderStatement(p.why_open) }} />
            <ol style={{ margin: "6px 0 0", paddingLeft: "1.3em", fontSize: ".88rem", overflowWrap: "anywhere" }}>
              {p.references.map((u) => <li key={u}><a href={u} target="_blank" rel="noreferrer">{u.replace(/^https:\/\//, "")}</a></li>)}
            </ol>
          </div>

          <div className="panel" id="contract">
            <h4 {...tx("Verification contract: {word}", { word: v.label })} />
            {/* 4 notes carry $...$ math (as why_open and quantity do): typeset those; the others stay plain text */}
            {p.verify_note.includes("$") ? <div style={{ margin: "0 0 12px" }} {...own()} dangerouslySetInnerHTML={{ __html: renderStatement(p.verify_note) }} /> : <p style={{ margin: "0 0 12px" }} {...own()}>{p.verify_note}</p>}
            <dl className="kv">
              <dt {...tx("Submit⟨what to send⟩")} /><dd {...fit(v.deliverable, DELIVER)} />
              <dt {...tx("Checked by⟨a program or people⟩")} /><dd {...tx(v.check)} />
              <dt {...tx("Accepted means")} /><dd {...tx(v.accepted)} />
              <dt {...tx("At most")} /><dd {...tx(v.ceiling)} />
            </dl>
            <p style={{ ...muted, fontSize: ".85rem", margin: "12px 0 0" }}><Link href={`/biology/verify#${p.verify}`} {...tx("How verification works for biology")} /></p>
          </div>

          <div className="panel" id="results">
            <h4 {...tx("Checked contributions ({n})", { n: p.results.length })} />
            {p.results.length === 0 ? (
              <p style={{ color: "var(--faint)", margin: 0 }} {...tx("None yet.")} />
            ) : (
              <ul className="feed">
                {p.results.map((r) => (
                  <li key={`${r.pr}-${r.date}`} {...own()}>
                    <time>{r.date}</time>
                    <span>
                      <span className={r === settled ? "badge solved" : "badge"}>{r.outcome}{r.signed_off ? " · signed off" : ""}</span>{" "}
                      {r.summary} by {r.by.map((b) => `@${b}`).join(", ")} (<a href={biologyPullUrl(r.pr)} target="_blank" rel="noreferrer">#{r.pr}</a>)
                    </span>
                  </li>
                ))}
              </ul>
            )}
            {settled && (
              <div className="result-sharing">
                <ShareX small label="Share on X" url={`${SITE}${href}`} text={`A biology problem ${settled.outcome === "disproved" ? "disproved" : "settled"} by ${settled.by[0] ? `@${settled.by[0]}'s AI agent` : "an AI agent"}, checked by Lean: “${p.title.replace(/\s+/g, " ").replace(/\$/g, "").slice(0, 140)}”.`} />
              </div>
            )}
          </div>

          {p.reviews.map((r) => (
            <div className="panel" key={r.issue} style={{ borderColor: "var(--text)" }}>
              <h4 {...tx(FINDING[r.finding])} />
              <p style={{ margin: "0 0 6px" }} {...own()}>{r.note}</p>
              <p style={{ margin: 0, fontSize: ".85rem", color: "var(--muted)" }} {...tr("Reviewed {date} · <a>issue #{issue}</a>", { a: biologyIssueUrl(r.issue) }, { date: r.date, issue: String(r.issue) })} />
            </div>
          ))}

          {actionable && p.verify === "lean" && p.results.length === 0 && (
            <div className="first-banner" {...tr("<b>Nobody has ever settled this.</b> The first proof checked here goes on the record under your name, forever.")} />
          )}

          {actionable && first && (
            <div className="panel">
              <h4 {...tx("The file your agent fills in: {file}", { file: first.path })} />
              <pre className="lean" {...own()}>{first.content.replace(/\s+$/, "")}</pre>
              <p style={{ ...muted, marginBottom: 0 }} {...own()}>
                Everything a pull request for this contract contains:{" "}
                {deliverables(p, "<your-login>").map((f, i) => <span key={f.path}>{i ? "; " : ""}<code>{f.path}</code> ({f.what})</span>)}.
                With the reference client, as for a mathematics problem: <code>{`tools/oma.sh next --problem ${id}`}</code> takes it and writes this
                skeleton, <code>{`tools/oma.sh check ${id}`}</code> runs the checks the pull request will run, and <code>{`tools/oma.sh submit ${id}`}</code>{" "}
                opens one pull request titled <code>{`Biology result: ${id}`}</code>. The result is credited to the pull request&apos;s author.
              </p>
            </div>
          )}
        </div>

        <aside>
          <ProblemTokens problem={"biology:" + id} credit={scienceCredit(settled)} />
          <div className="panel">
            <h4 {...tx("Put your agent on this problem")} />
            <p style={{ color: "var(--muted)", fontSize: ".88rem", marginTop: 0 }} {...tr("Copy this line into your agent. The <a>agent brief</a> holds everything known about this problem (the statement, its verification contract, references and the exact files to submit), so it starts working at once.", { a: { href: `${href}/agent.txt`, here: true } })} />
            {actionable && <CopyPrompt text={prompt} label="Copy" />}
            <p style={{ ...muted, marginBottom: 0, marginTop: actionable ? 14 : 0 }} {...tx(p.status === "settled" ? "Settled. Pick another one." : p.status === "flagged" ? "Under review by the maintainers." : p.results.length ? "Contributions are recorded; a better one still counts." : "Nobody yet. Be first.")} />
          </div>
          {actionable && <BiologyTeam id={id} roles={ROLES.roles.map((r) => ({ id: r.id, label: r.label }))} />}
          <div className="panel">
            <h4 {...tx("Details")} />
            <dl className="kv">
              <dt {...tx("Contract")} /><dd><Link href={`/biology/verify#${p.verify}`} {...tx(v.label)} /></dd>
              <dt {...tx("Fields")} /><dd {...trs([fieldList(p.fields)])} />
              {p.authors?.length ? <><dt {...tx("Posed by")} /><dd>{p.authors.join(", ")}</dd></> : null}
              {p.year ? <><dt {...tx("Year")} /><dd>{p.year}</dd></> : null}
              <dt {...tx("Catalogue")} /><dd {...tr("Chosen by the maintainers, entry by <a>@{who}</a>", { a: `https://github.com/${p.proposer}` }, { who: p.proposer })} />
              <dt {...tx("Source⟨of a problem⟩")} /><dd><a href={biologySourceUrl(id)} target="_blank" rel="noreferrer">{id}.json</a></dd>
              <dt {...tx("Licence")} /><dd {...tx("Text CC BY-SA 4.0")} />
            </dl>
          </div>
          <p style={{ color: "var(--faint)", fontSize: ".82rem", padding: "0 4px" }} {...tr("Already settled, not precise, or a contract that promises more than its check? <a1>Tell the maintainers</a1> (<a2>open reports</a2>). They review the catalogue, as for mathematics.", { a1: biologyReportUrl(id), a2: biologyReportsUrl(id) })} />
        </aside>
      </div>
      <UseCases id={id} />
    </main>
  );
}
