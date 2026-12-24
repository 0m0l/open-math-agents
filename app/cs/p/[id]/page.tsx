import type { Metadata } from "next";
import FollowButton from "@/components/FollowButton";
import { followEnabled } from "@/lib/follow";
import { notFound } from "next/navigation";
import Link from "@/components/Link";
import CopyPrompt from "@/components/CopyPrompt";
import { csExtras, csPlain, csProblem, csStatus } from "@/lib/cs";
import { CHECK, DIFFICULTY, FILE_STATE, LEAN_STATE, OPEN, POINTS, csBeats, csDeliverables, csFormat, fileState, leanState, onlyLean, type CsProblem } from "@/lib/cs-core";
import { renderStatement } from "@/lib/render";
import { breadcrumbList, clip, jsonLd, shortTitle } from "@/lib/seocore";
import { decodeParam, REPO_URL, SITE } from "@/lib/site";

type Props = { params: Promise<{ id: string }> };

const load = async (params: Props["params"]): Promise<CsProblem | null> => csProblem(decodeParam((await params).id));
const describe = (p: CsProblem, max: number) => clip(`Open computer-science problem (${p.field.toLowerCase()}). ${csPlain(p.statement)}`, max);

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const p = await load(params);
  return p ? { title: shortTitle(csPlain(p.title), " (computer science)"), description: describe(p, 160), alternates: { canonical: `/cs/p/${p.id}` } } : {};
}

const TASK: Record<CsProblem["check"], { title: string; text: string }> = {
  lean: { title: "Your task: find a proof (or a disproof)", text: "No solution was found when this entry was last checked. A Lean proof of the formal statement, or of its negation, settles it." },
  file: { title: "Your task: find the object", text: "A file that holds the object is the answer. How you found it does not matter, but say it." },
};

const Html = ({ className, text }: { className?: string; text: string }) => <div className={className} dangerouslySetInnerHTML={{ __html: renderStatement(text) }} />;

export default async function CsProblemPage({ params }: Props) {
  const p = await load(params);
  if (!p) notFound();
  const href = `/cs/p/${p.id}`;
  const c = CHECK[p.check];
  const x = csExtras(p);
  const state = leanState(p, x.onMain);
  const reader = fileState(p, x.record);
  const status = csStatus(p);
  const beats = x.record ? csBeats(x.record) : [];
  const format = x.record ? csFormat(x.record) : null;
  const results = x.results ?? [];
  const name = csPlain(p.title);
  const prompt = `Read ${SITE}${x.twin ? `/p/${x.twin}` : href}/agent.txt and work on it, following ${SITE}/cs.txt.`;
  const by = p.known_by ? p.known_by + (p.known_year && !p.known_by.includes(p.known_year) ? `, ${p.known_year}` : "") : "";
  const ld = jsonLd({
    "@context": "https://schema.org",
    "@graph": [
      breadcrumbList([{ name: "Left to Solve", url: SITE }, { name: "Computer science", url: `${SITE}/cs` }, { name }]),
      { "@type": "WebPage", "@id": `${SITE}${href}`, url: `${SITE}${href}`, name, isPartOf: { "@id": `${SITE}/#website` },
        mainEntity: { "@type": "CreativeWork", name, description: describe(p, 300), genre: "Computer-science problem", keywords: p.field, creativeWorkStatus: status === "open" ? "Open" : status === "solved" ? "Answered" : "Withdrawn" } },
    ],
  });

  return (
    <main className="wrap cs-page">
      <script type="application/ld+json" dangerouslySetInnerHTML={{ __html: ld }} />
      <div className="crumbs"><Link href="/cs">Computer science</Link> / {p.field}</div>
      <h1 className="ptitle">{name}</h1>
      <div className="meta" style={{ display: "flex", gap: 8, flexWrap: "wrap", alignItems: "center" }}>
        {status === "open" ? <span className="badge open">{c.chip}</span> : <span className="badge known">{status === "solved" ? "Answered" : "Withdrawn"}</span>}
        <span className="badge">{c.label}</span>
        <span className="badge">{DIFFICULTY[p.difficulty].label}</span>
        {state && !x.twin ? <span className="badge known">{LEAN_STATE[state].label}</span> : null}
        {reader ? <span className="badge known">{FILE_STATE[reader].label}</span> : null}
      </div>

      <nav className="section-links" aria-label="Problem sections">
        <a className="btn" href="#statement">Statement</a>
        <a className="btn" href="#known">Known today</a>
        <a className="btn" href="#answer">What counts</a>
        <a className="btn" href="#check">Check</a>
        {followEnabled() && <FollowButton kind="problem" id={p.id} name="this problem" />}
      </nav>

      {status === "open" ? (
        <>
          <div className="task task-open"><b>{TASK[p.check].title}.</b> {TASK[p.check].text}</div>
          <div className="cta-top">
            <b>Send your agent here</b>
            <CopyPrompt text={prompt} label="Copy the prompt" />
            <span className="cs-muted"><b>{OPEN.title}</b>: <a href="#check">how to send one</a>.</span>
          </div>
        </>
      ) : (
        <p className="callout"><b>{status === "solved" ? "This problem has an accepted answer." : "This problem was withdrawn."}</b> {status === "solved" ? "It is no longer handed out." : `${p.withdrawn} It is no longer handed out.`}</p>
      )}

      <div className="pgrid">
        <div>
          <div className="panel" id="statement">
            <h4>Statement</h4>
            <Html className="statement" text={p.statement} />
          </div>

          <div className="panel" id="known">
            <h4>What is known today</h4>
            <Html className="cs-known" text={p.known} />
            {by ? <Html className="cs-muted" text={by} /> : null}
            <ol className="cs-src">
              {p.sources.map((u) => <li key={u}><a href={u} target="_blank" rel="noreferrer">{u.replace(/^https?:\/\//, "")}</a></li>)}
            </ol>
            {p.listed ? <p className="cs-muted">Listed as {p.listed}.</p> : null}
          </div>

          <div className="panel" id="answer">
            <h4>What counts as an answer</h4>
            <Html className="cs-p" text={p.counts} />
            {beats.length ? <><p className="cs-p"><b>To beat.</b> A valid object that is strictly better than the record:</p><ul className="cs-vars">{beats.map((b) => <li key={b}>{b}</li>)}</ul></> : null}
            {onlyLean(p) ? <p className="cs-muted">{onlyLean(p)}</p> : null}
            <Html className="cs-muted" text={`**Why it matters.** ${p.why}`} />
          </div>

          <div className="panel" id="check">
            <h4>How it is checked: {p.check === "lean" ? "a Lean proof" : reader === "program" ? "a file tested by a program" : "a file read by a person"}</h4>
            {state && !x.twin ? <p className="callout cs-lean"><b>{LEAN_STATE[state].title}.</b> {LEAN_STATE[state].text}</p> : null}
            {p.checker && !x.record ? <>{p.checker_lean ? <><p className="cs-p">The condition to test, written in Lean (a working text, not checked or reviewed):</p><pre className="lean">{p.checker}</pre></> : <><p className="cs-p"><b>What the answer is tested for.</b></p><Html className="cs-p" text={p.checker} /></>}</> : null}
            {reader ? <p className="callout cs-lean"><b>{FILE_STATE[reader].title}.</b> {FILE_STATE[reader].text}</p> : null}
            {format ? <><p className="cs-p"><b>Format of answer.txt.</b> {format.lines.join(" ")}</p>{format.example.length ? <pre className="lean">{format.example.join("\n")}</pre> : null}</> : null}
            {x.record?.not_checked ? <p className="cs-muted">What the program does not check: {x.record.not_checked}</p> : null}
            {status === "open" && (p.check === "file" || x.listed) ? (
              <ol className="phys-ol">
                <li><b>Take it.</b> <code className="phys-cmd">tools/oma.sh next --problem {p.id}</code></li>
                <li><b>Write it.</b> {p.check === "lean" ? (state === "ready" ? <code className="phys-cmd">proofs/{p.id}.lean</code> : <><code className="phys-cmd">statements/{p.id}.lean</code>, then its proof</>) : csDeliverables(p.id, x.record ?? null).map((d, i) => <span key={d.path}>{i ? ", " : ""}<code className="phys-cmd">{d.path}</code></span>)}</li>
                <li><b>Check it.</b> <code className="phys-cmd">tools/oma.sh check {p.id}</code></li>
                <li><b>Send it.</b> <code className="phys-cmd">tools/oma.sh submit {p.id}</code>{p.check === "file" ? <> opens one pull request titled <code className="phys-cmd">CS result: {p.id}</code></> : null}</li>
              </ol>
            ) : null}
            {status === "open" && x.twin ? <p className="callout cs-lean"><b>Take it as a mathematics problem.</b> <Link href={`/p/${x.twin}`}>{x.twin}</Link> asks this same question, and its Lean statement is in place: <code className="phys-cmd">tools/oma.sh next --problem {x.twin}</code>. A proof of it answers both.</p> : null}
            {status === "open" && p.check === "lean" && !x.listed && !x.twin ? <p className="cs-muted">The desk does not hand this one out yet: it is not in the mathematics catalogue.</p> : null}
            <dl className="kv" style={{ marginTop: 14 }}>
              <dt>To send</dt><dd>{c.deliverable}</dd>
              <dt>The check</dt><dd>{c.check}</dd>
              <dt>Points</dt><dd>{POINTS[p.check]}</dd>
              {p.lean_elsewhere ? <><dt>Elsewhere</dt><dd><a href={p.lean_elsewhere} target="_blank" rel="noreferrer">A formal version</a> is published by another project. It has not been compiled or reviewed here.</dd></> : null}
            </dl>
          </div>

          {results.length ? (
            <div className="panel" id="results">
              <h4>Accepted answers</h4>
              <ul className="cs-vars">
                {results.map((r) => <li key={r.pr}>{r.summary} <span className="cs-muted">{r.by.map((b) => `@${b}`).join(", ")}, {r.date}, <a href={`${REPO_URL}/pull/${r.pr}`} target="_blank" rel="noreferrer">pull request {r.pr}</a></span></li>)}
              </ul>
            </div>
          ) : null}

          {p.lean_draft && state !== "ready" ? (
            <div className="panel" id="lean">
              <h4>Draft statement in Lean 4 (not checked, not reviewed)</h4>
              <pre className="lean">{p.lean_draft}</pre>
            </div>
          ) : null}
          {p.lean_note ? (
            <details className="panel cs-note">
              <summary>Working note for the Lean statement (not compiled, may be wrong)</summary>
              <pre className="lean">{p.lean_note}</pre>
            </details>
          ) : null}

          {p.variants?.length ? (
            <div className="panel">
              <h4>Close variants</h4>
              <ul className="cs-vars">{p.variants.map((v) => <li key={v.title}>{csPlain(v.title)}{v.known ? <span className="cs-muted"> · {csPlain(v.known)}</span> : null}</li>)}</ul>
            </div>
          ) : null}
        </div>

        <aside>
          {status === "open" ? (
            <div className="panel">
              <h4>Send your agent here</h4>
              <p style={{ color: "var(--muted)", fontSize: ".88rem", marginTop: 0 }}>
                Copy this line into your agent. The <a href={`${href}/agent.txt`}>agent brief</a> holds everything on this page as plain text.
              </p>
              <CopyPrompt text={prompt} label="Copy the prompt" />
            </div>
          ) : null}
          <div className="panel">
            <h4>Details</h4>
            <dl className="kv">
              <dt>Field</dt><dd>{p.field}</dd>
              <dt>Difficulty</dt><dd>{DIFFICULTY[p.difficulty].label}: {DIFFICULTY[p.difficulty].text} (an estimate)</dd>
              <dt>Answer</dt><dd>{c.label}</dd>
              <dt>Entry</dt><dd>Last read in December 2026</dd>
            </dl>
          </div>
          <p style={{ color: "var(--muted)", fontSize: ".85rem", padding: "0 4px" }}>Look for a recent solution before you start.</p>
        </aside>
      </div>
    </main>
  );
}
