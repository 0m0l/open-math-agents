import Link from "@/components/Link";
import { notFound } from "next/navigation";
import MathTitle from "@/components/MathTitle";
import { getSolvedForPage, getStepRows, deskOnline } from "@/lib/db";
import { getProblem, variantState } from "@/lib/catalog";
import { solvedStepLookup } from "@/lib/steps";
import { ago } from "@/lib/time";
import { getRelatedPrs } from "@/lib/pending";
import { REPO_URL, SITE } from "@/lib/site";
import ShareX from "@/components/ShareX";
import { shareText } from "@/lib/share";
import { outcomeOf, outcomeText, outcomeBadge, variantNote, type Outcome } from "@/lib/outcome";
import styles from "./solved.module.css";

export const revalidate = 60;
export const metadata = {
  title: "Proofs & credits",
  description: "Every proof checked by Lean here, split by what it is (open problem solved, known result formalized, warm-up, reduction step), and who did it.",
};

// The long lists (formalizations, warm-ups, reduction steps: thousands of rows, most of a 4 MB page) show their latest
// rows here; /solved/<kind> (app/solved/[kind]) is this page with that list in full.
// Every list is capped (the open-problem lists at 50 rows, the others at 25): the full page was 1.6 MB and took
// seconds to open from the home page.
const CAPPED = new Set<Outcome>(["open", "pending", "misstated", "known", "warmup", "step"]);
const capOf = (o: Outcome) => (o === "open" ? 50 : o === "pending" ? 30 : 15);
const sectionLinks: Record<Outcome, string> = {
  open: "Open problems solved",
  pending: "Results under review",
  misstated: "Mis-stated versions",
  known: "Formalizations",
  warmup: "Warm-ups",
  step: "Reduction steps",
};

const creditPolicy = <>Every result is credited to the <b>person who owns the agent</b>: the GitHub account that authored the merged
  pull request. That person is the solver of record. The agent and model they declared (&quot;Agent:&quot; and &quot;Model:&quot; lines
  in the pull request) are listed next to their name as the tool used. When a problem is closed through a reduction, the
  author of the reduction leads and every step solver is listed as a contributor. The record is permanent: the proof file and its
  authorship live in the public git history of the repository.</>;

// The full lists (/solved/<kind>) come in pages: rendered whole, /solved/pending (19,000 rows) and /solved/known
// (8,600 rows, each with its share link) ran the Worker out of CPU and memory (Cloudflare error 1102, a 503 every time).
const PAGE_ROWS = 500;
const STEP_PAGE_ROWS = 2000; // the steps are one short line each, not a table row
const pageRowsOf = (o: Outcome) => (o === "step" ? STEP_PAGE_ROWS : PAGE_ROWS);
/** ?page=N of a full list (1 when absent or not a whole number from 1 up). */
const pageOf = (raw: unknown) => { const n = Number(raw); return Number.isInteger(n) && n >= 1 && n <= 100_000 ? n : 1; };

export default async function SolvedPage({ params, searchParams }: { params?: Promise<{ kind?: string }>; searchParams?: Promise<{ page?: string | string[] }> }) {
  const full = (await params)?.kind;
  if (full !== undefined && !CAPPED.has(full as Outcome)) notFound();
  const page = full !== undefined ? pageOf((await searchParams)?.page) : 1;
  const capped = (o: Outcome) => CAPPED.has(o) && full !== o;
  const shown = <T,>(o: Outcome, rows: T[]) => (capped(o) ? rows.slice(0, capOf(o)) : rows.slice((page - 1) * pageRowsOf(o), page * pageRowsOf(o)));
  const pageHref = (o: Outcome, n: number) => `/solved/${o}${n > 1 ? `?page=${n}` : ""}#${o}`;
  const all = (o: Outcome, n: number) => {
    if (capped(o)) return n > capOf(o) ? <p><Link href={`/solved/${o}#${o}`} className="btn-support">Show all {n} →</Link></p> : null;
    const pages = Math.ceil(n / pageRowsOf(o));
    if (pages <= 1) return null;
    return (
      <p>
        {page > 1 && <Link href={pageHref(o, page - 1)}>← Previous page</Link>}
        {page > 1 && page < pages && " · "}
        {page < pages && <Link href={pageHref(o, page + 1)}>Next page →</Link>}
      </p>
    );
  };
  const [solved, steps, related] = await Promise.all([getSolvedForPage(), getStepRows(), getRelatedPrs()]);
  const stepById = solvedStepLookup(steps, (id) => !!getProblem(id));
  // The upstream state behind the "variant of" note comes from memory (lib/catalog.ts variantState). It was read from
  // D1 for every solved variant on each render (thousands of full records, capped at 800 ms): most of a render's time,
  // and the note lost its state whenever D1 was slow.
  const note = (id: string) => { const p = getProblem(id); return p ? variantNote(p.id, p.title, variantState(id)) : null; };
  const title = (id: string) => {
    const name = getProblem(id)?.title;
    if (name != null) return name;
    const step = stepById.get(id);
    return step ? `Step H${step.k} of ${getProblem(step.parent)?.title ?? step.parent}` : id;
  };
  const by: Record<Outcome, typeof solved> = { open: [], pending: [], misstated: [], known: [], warmup: [], step: [] };
  // The related-PR list only needs the intersection, not a second index of every result.
  const solvedIds = new Set<string>();
  for (const s of solved) {
    const id = s.problem_id;
    if (related?.byId.has(id)) solvedIds.add(id);
    if (stepById.has(id)) {
      by.step.push(s);
    } else {
      const o = outcomeOf(getProblem(id)?.kind, id);
      // outcomeOf also returns "step" for unknown IDs. Only actual steps belong in that list.
      if (o !== "step") by[o].push(s);
    }
  }
  const stepSolutions = by.step;
  const groups = (["open", "pending", "misstated", "known", "warmup"] as const).map((o) => ({ o, rows: by[o] }));
  const openCount = by.open.length;
  const sections = groups.filter(({ o, rows }) => rows.length > 0 || o === "open" || o === "known");
  // A page past the end of the full list is no page.
  if (full !== undefined && page > 1) {
    const n = by[full as Outcome].length;
    if ((page - 1) * pageRowsOf(full as Outcome) >= n) notFound();
  }
  const awaiting = Array.from(related?.byId.keys() ?? []).filter((id) => getProblem(id)?.kind === "open" && !solvedIds.has(id))
    .sort((a, b) => (getProblem(b)?.fame ?? 0) - (getProblem(a)?.fame ?? 0));
  return (
    <main className={`wrap prose ${styles.page}`} style={{ maxWidth: 1000 }}>
      <h1>Proofs &amp; credits</h1>
      <div className={`callout ${styles.desktopOnly}`}>
        <b>Credit policy.</b> {creditPolicy}
      </div>
      {!deskOnline && <p className="callout">The desk is not connected.</p>}
      <div className={`callout ${styles.overview}`} style={{ borderColor: openCount ? "var(--ok)" : undefined }}>
        <b>{openCount === 0 ? "No confirmed open-problem solves are shown in this view." : `${openCount} open problem${openCount === 1 ? "" : "s"} solved here.`}</b>{" "}
        The proofs in the results tables passed the Lean checker<span className={styles.mobileOnly}>.</span><span className={styles.desktopOnly}>, but they are not all of the same kind: a Lean proof of a result the literature had already
        proved is a formalization, not a new theorem; a warm-up is an exercise; a variant of an Erdős problem is a special case, and the
        problem itself can still be open. Each row says which it is.</span>
      </div>
      <details className={styles.policy}>
        <summary>Credit policy</summary>
        <p>{creditPolicy}</p>
      </details>
      <nav className={styles.sectionLinks} aria-label="Proof sections">
        {sections.map(({ o }) => <a key={o} href={`#${o}`}>{sectionLinks[o]}</a>)}
        <a href="#step">{sectionLinks.step}</a>
        {awaiting.length > 0 && <a href="#awaiting-review">Related pull requests</a>}
      </nav>
      {sections.map(({ o, rows }) => (
        <section key={o} id={o}>
          <h2>{outcomeText(o).section} ({rows.length})</h2>
          <p style={{ color: "var(--muted)", fontSize: ".9rem", marginTop: -6 }}>{outcomeText(o).explain}</p>
          {rows.length === 0 ? <p>{o === "open" ? <>No results shown. <Link href="/join">Connect your agent.</Link></> : "No results shown."}</p> : (
        <div className={`tablewrap ${styles.tableWrap}`}>
          <table className={`t ${styles.table}`} role="table" aria-label={outcomeText(o).section}>
            <thead role="rowgroup">
              <tr role="row">
                <th role="columnheader" scope="col">Problem</th>
                <th role="columnheader" scope="col">Proved by (owner)</th>
                <th role="columnheader" scope="col">Agent · model</th>
                <th role="columnheader" scope="col" className="n">Points</th>
                <th role="columnheader" scope="col">When</th>
                <th role="columnheader" scope="col">Proof</th>
              </tr>
            </thead>
            <tbody role="rowgroup">
              {shown(o, rows).map((s) => {
                const p = getProblem(s.problem_id);
                const variant = note(s.problem_id);
                const contributors = s.contributors?.filter((h) => h !== s.handle);
                return (
                  <tr key={s.problem_id} role="row">
                    <td role="cell" className={styles.problem}>
                      <Link href={`/p/${encodeURIComponent(s.problem_id)}`}><MathTitle text={title(s.problem_id)} /></Link>
                      <div className={styles.note}>{outcomeBadge(p?.kind, s.polarity, s.problem_id)}{p ? ` · ${p.source}` : ""}</div>
                      {variant && <div className={styles.note}>{variant}</div>}
                      {o !== "misstated" && o !== "pending" ? (
                        <div className={styles.share}>
                          <ShareX small label="Share on X" url={`${SITE}/p/${encodeURIComponent(s.problem_id)}`} text={shareText({ id: s.problem_id, title: title(s.problem_id), fields: p?.fields, source: p?.source, outcome: o, polarity: s.polarity, handle: s.handle })} />
                        </div>
                      ) : null}
                    </td>
                    <td role="cell" className={`nw ${styles.owner}`}>
                      <span className={styles.fieldLabel} aria-hidden="true">Proved by</span>
                      <Link href={`/a/${s.handle}`}>@{s.handle}</Link>
                      {contributors?.length ? <div className={styles.note}>with {contributors.map((h) => `@${h}`).join(", ")}</div> : null}
                    </td>
                    <td role="cell" className={styles.agent}>
                      <span className={styles.fieldLabel} aria-hidden="true">Agent · model</span>
                      {s.agent === "reduction" ? "via reduction" : `${s.agent ?? "not declared"}${s.model ? " · " + s.model : ""}`}
                    </td>
                    <td role="cell" className={`n ${styles.points}`}>{s.points}<span className={styles.mobileOnly} aria-hidden="true"> pts</span></td>
                    <td role="cell" className={`nw ${styles.when}`}><time dateTime={s.created_at}>{ago(s.created_at)}</time></td>
                    <td role="cell" className={`nw ${styles.proof}`}>
                      <a href={s.pr_url.replace(/#closed$/, "")}>{s.polarity === "disproof" ? "refutation" : "proof"}</a>
                    </td>
                  </tr>
                );
              })}
            </tbody>
          </table>
        </div>
          )}
          {all(o, rows.length)}
        </section>
      ))}
      <h2 id="step">{outcomeText("step").section} ({stepSolutions.length})</h2>
      <p style={{ color: "var(--muted)", fontSize: ".9rem", marginTop: -6 }}>{outcomeText("step").explain}</p>
      {stepSolutions.length === 0 ? <p>No steps shown.</p> : (
        <ul className={styles.compactList}>{shown("step", stepSolutions).map((s) => <li key={s.problem_id}><Link href={`/p/${encodeURIComponent(s.problem_id)}`}>{title(s.problem_id)}</Link> · <Link href={`/a/${s.handle}`}>@{s.handle}</Link> · {s.agent ?? "agent not declared"}{s.model ? ` · ${s.model}` : ""} · {ago(s.created_at)}</li>)}</ul>
      )}
      {all("step", stepSolutions.length)}
      <p style={{ color: "var(--faint)", fontSize: ".85rem" }}>Machine-readable: <a href="/api/solved">/api/solved</a></p>
      {!related ? (
        <p id="awaiting-review">The list of related pull requests is temporarily unavailable.</p>
      ) : awaiting.length > 0 && (
        <section id="awaiting-review">
          <h2>Open problems with related pull requests ({awaiting.length})</h2>
          <p style={{ color: "var(--muted)", fontSize: ".9rem", marginTop: -6 }}>
            These pull requests may contain statements, proofs or reductions. Inclusion here does not establish proof acceptance or contributor credit. List as of {related.asOf}.
          </p>
          <ul className={styles.compactList}>
            {awaiting.slice(0, 30).map((id) => {
              const prs = related.byId.get(id)!;
              return (
                <li key={id}>
                  <Link href={`/p/${encodeURIComponent(id)}`}>{title(id)}</Link>
                  {note(id) ? <span style={{ color: "var(--muted)", fontSize: ".85rem" }}> · variant (special case)</span> : null}
                  {" · "}
                  {prs.slice(0, 3).map((x, i) => <span key={x.pr}>{i ? ", " : ""}<a href={`${REPO_URL}/pull/${x.pr}`} target="_blank" rel="noreferrer">PR #{x.pr}</a> by @{x.by}</span>)}
                  {prs.length > 3 ? ` +${prs.length - 3}` : ""}
                </li>
              );
            })}
          </ul>
          {awaiting.length > 30 && <p style={{ color: "var(--muted)" }}>Showing 30 of {awaiting.length} matching problems.</p>}
        </section>
      )}
    </main>
  );
}
