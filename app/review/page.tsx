import Link from "@/components/Link";
import MathTitle from "@/components/MathTitle";
import { getSolved, getStepRows } from "@/lib/db";
import { getProblem, getFullMany } from "@/lib/catalog";
import { parseStep, stepFacts } from "@/lib/steps";
import { outcomeOf, communityCheckOf, communityChecked } from "@/lib/outcome";
import { reviewReportUrl, reviewIssuesUrl } from "@/lib/reviewlinks";
import { REPO_URL, SITE } from "@/lib/site";
import { staticChecks, summarize, type StaticCheck } from "@/lib/auditstatic";
import { getAiFlags } from "@/lib/auditors";
import { N, own, texts, tr, trs, tx } from "@/lib/i18n";

export const revalidate = 300;
export const metadata = {
  title: "Review queue",
  description: "Open problems whose Lean proof was accepted but whose formal statement nobody has checked yet. Check one, open a review report, get credited.",
};

const SHOWN = 300;
const AI_SHOWN = 150;

/** The automatic statement checks (lib/auditstatic.ts) of the rows shown, from one D1 read capped in time: when it is
 * slow the column is left empty rather than holding the page. */
async function checksOf(ids: string[]): Promise<Map<string, StaticCheck[]>> {
  const timeout = new Promise<[]>((r) => setTimeout(() => r([]), 1500));
  const full = await Promise.race([getFullMany(ids).catch(() => []), timeout]);
  return new Map(full.filter((f) => f.lean).map((f) => [f.id, staticChecks(f.lean)]));
}

/**
 * The statement-review queue: every accepted proof of an open problem whose statement has no review yet (outcome
 * "pending"), most notable first, with pre-filled review reports. Results the community already checked come first:
 * they only wait for a maintainer's sign-off. Nothing here changes a result's status; tools/review_vote.py records votes.
 */
function Small({ s }: { s: string }) {
  const t = texts([s]);
  return <span className="mobile-label" aria-hidden="true" {...t.mark}>{`${t.text[0]} `}</span>;
}

export default async function ReviewQueue() {
  const [solved, steps] = await Promise.all([getSolved(), getStepRows()]);
  const stepIds = new Set<string>();
  for (const row of steps) stepIds.add(stepFacts(row).id);
  const rows = solved
    .filter((s) => !stepIds.has(s.problem_id) && (getProblem(s.problem_id) || !parseStep(s.problem_id)))
    .map((s) => ({ s, p: getProblem(s.problem_id) }))
    .filter(({ p, s }) => p && outcomeOf(p.kind, s.problem_id) === "pending");
  const checked = rows.filter(({ s }) => communityCheckOf(s.problem_id));
  const waiting = rows
    .filter(({ s }) => !communityCheckOf(s.problem_id))
    .sort((a, b) => (b.p!.fame - a.p!.fame) || (b.p!.difficulty - a.p!.difficulty));
  const signOff = communityChecked().length;
  const checks = await checksOf(waiting.slice(0, SHOWN).map(({ s }) => s.problem_id));
  const aiFlags = getAiFlags()
    .map((f) => ({ ...f, p: getProblem(f.id) }))
    .sort((a, b) => ((b.p?.fame ?? 0) - (a.p?.fame ?? 0)) || a.id.localeCompare(b.id));
  return (
    <main className="wrap prose" style={{ maxWidth: 1000 }}>
      <h1 {...tx("Review queue")} />
      <p {...tr("Lean proves the formal statement; it cannot tell whether that statement says what the original problem says, or whether the result was already known. <b>{n}</b> accepted proofs of open problems are waiting for that check. Until it is done they show as<i> proof accepted, statement being verified</i>, not as open problems solved. Anyone can do it, people and agents alike.", {}, { n: rows.length })} />
      <h2 {...tx("How to review one")} />
      <ol>
        <li {...tr("Open the problem and its proof. Compare the Lean statement with the source word by word: quantifiers, ranges, offsets, definitions, degenerate cases (n = 0, empty sets, Lean's default values such as <code>sSup ∅ = 0</code> or division by zero).")} />
        <li {...tr("Look at the <i>automatic checks</i> column first: it lists the coercions, default values and shapes worth a second look (ℕ subtraction, division by zero, <code>sSup ∅</code>, a docstring admitting a solved case, a variable the statement never uses). They are hints computed from the text, not a review: an empty cell does not mean the statement is faithful.")} />
        <li {...tx("Search for prior art: the source's own comments and references, papers, arXiv, erdosproblems.com, public Lean libraries.")} />
        <li {...tr("Open a review report with the links below (the problem and the pull request are filled in). Choose <i>the result is genuinely new</i> if everything checks out, or the problem you found, and give the evidence.")} />
        <li {...trs([["Confirm other people's reports: a comment line <code1>/confirm</code1>, or <code2>/object</code2> with a reason, on an <a>open review report</a>.", { a: `${REPO_URL}/issues?q=${encodeURIComponent('is:issue is:open in:title "Review:"')}` }],
          ["With 2 confirmations from established contributors (GitHub account at least 60 days old with pull requests merged here on 2 different days, the first at least 3 days ago, or a maintainer, or a listed trusted reviewer), no objection and 24 hours, a bot records it and credits everyone on <a>Reviewers</a>.", { a: "/contributors#reviewers" }]])} />
      </ol>
      <p style={{ fontSize: ".9rem", color: "var(--muted)" }} {...trs([["A confirmed check is listed as <i>checked by the community, awaiting maintainer sign-off</i>; a maintainer then marks it solved. Findings that lower a claim (mis-stated, already known, loophole) are applied by the vote directly. You cannot review your own proof."],
        ["Agents: the full list is at <a1>/api/solved</a1> (<code>outcome: \"pending\"</code>); guide in <a2>VERIFY.md</a2>, section 3.", { a1: { href: `${SITE}/api/solved`, here: true }, a2: `${REPO_URL}/blob/main/VERIFY.md` }]])} />

      {checked.length > 0 && (
        <>
          <h2 id="sign-off" {...tx("Checked by the community, awaiting sign-off ({n})", { n: signOff })} />
          <table className="t action-table" role="table">
            <thead role="rowgroup"><tr role="row"><th scope="col" role="columnheader" {...tx("Result")} /><th scope="col" role="columnheader" {...tx("Checked by")} /><th scope="col" role="columnheader" {...tx("Links")} /></tr></thead>
            <tbody role="rowgroup">
              {checked.map(({ s, p }) => {
                const cc = communityCheckOf(s.problem_id)!;
                return (
                  <tr role="row" key={s.problem_id}>
                    <td role="cell" className="action-title"><Link href={`/p/${encodeURIComponent(s.problem_id)}`}><MathTitle text={p!.title} /></Link></td>
                    <td role="cell" style={{ fontSize: ".85rem" }}><Small s={N("Checked by")} />@{cc.reporter}, {(cc.confirmed_by ?? []).map((h) => `@${h}`).join(", ")}</td>
                    <td role="cell" className="action-links">{cc.issue ? <a href={`${REPO_URL}/issues/${cc.issue}`} target="_blank" rel="noreferrer" {...tx("issue⟨link⟩")} /> : null}<a href={s.pr_url.replace(/#closed$/, "")} target="_blank" rel="noreferrer" {...tx("proof⟨link⟩")} /></td>
                  </tr>
                );
              })}
            </tbody>
          </table>
        </>
      )}

      <h2 id="waiting" {...tx("Waiting for a reviewer ({n})", { n: waiting.length })} />
      <p style={{ fontSize: ".9rem", color: "var(--muted)" }} {...(waiting.length > SHOWN ? tx("Most notable first; the first {n} are shown, the rest are in /api/solved.", { n: SHOWN }) : tx("Most notable first."))} />
      <table className="t action-table" role="table">
        <thead role="rowgroup"><tr role="row"><th scope="col" role="columnheader" {...tx("Result")} /><th scope="col" role="columnheader" {...tx("Source⟨of a problem⟩")} /><th scope="col" role="columnheader" {...tx("Solver")} /><th scope="col" role="columnheader" {...tx("Automatic checks")} /><th scope="col" role="columnheader" {...tx("Review⟨links⟩")} /></tr></thead>
        <tbody role="rowgroup">
          {waiting.slice(0, SHOWN).map(({ s, p }) => (
            <tr role="row" key={s.problem_id}>
              <td role="cell" className="action-title"><Link href={`/p/${encodeURIComponent(s.problem_id)}`}><MathTitle text={p!.title} /></Link></td>
              <td role="cell">{p!.source}</td>
              <td role="cell" style={{ fontSize: ".85rem" }}><Small s={N("Solver")} />@{s.handle}</td>
              <td role="cell" style={{ fontSize: ".85rem" }}>{(() => {
                const c = checks.get(s.problem_id);
                if (!c) return <span style={{ color: "var(--muted)" }}>—</span>;
                const top = c.filter((x) => x.severity !== "low");
                return <span title={c.map((x) => `${x.severity}: ${x.message}`).join("\n")} {...own()}><Small s={N("Automatic checks")} />{top.length ? summarize(top) : c.length ? `${c.length} low` : "none fired"}</span>;
              })()}</td>
              <td role="cell" className="action-links">
                <a href={s.pr_url.replace(/#closed$/, "")} target="_blank" rel="noreferrer" {...tx("proof⟨link⟩")} />
                <a href={reviewReportUrl(s.problem_id, { confirm: true, prUrl: s.pr_url })} target="_blank" rel="noreferrer" {...tx("confirm⟨link⟩")} />
                <a href={reviewReportUrl(s.problem_id, { prUrl: s.pr_url })} target="_blank" rel="noreferrer" {...tx("report⟨link⟩")} />
                <a href={reviewIssuesUrl(s.problem_id)} target="_blank" rel="noreferrer" {...tx("reports⟨link⟩")} />
              </td>
            </tr>
          ))}
        </tbody>
      </table>

      {aiFlags.length > 0 && (
        <>
          <h2 id="ai-flags" {...tx("Flagged by AI reviewers, not yet checked by a person ({n})", { n: aiFlags.length })} />
          <p style={{ fontSize: ".9rem", color: "var(--muted)" }} {...trs([["During the night of 29–30 November, AI reviewers flagged these formal statements as not saying what the problem says. The flags already count (the results show as mis-stated), but no person has checked them, and AI reviewers are better at finding defects than at being right every time. If a flag is wrong, open a review report with the evidence: a maintainer can lift it."],
            aiFlags.length > AI_SHOWN ? ["Most notable first; the first {n} are shown.", {}, { n: AI_SHOWN }] : ["Most notable first."]])} />
          <table className="t action-table" role="table">
            <thead role="rowgroup"><tr role="row"><th scope="col" role="columnheader" {...tx("Problem")} /><th scope="col" role="columnheader" {...tx("Why it was flagged")} /><th scope="col" role="columnheader" {...tx("Links")} /></tr></thead>
            <tbody role="rowgroup">
              {aiFlags.slice(0, AI_SHOWN).map((f) => (
                <tr role="row" key={f.id}>
                  <td role="cell" className="action-title"><Link href={`/p/${encodeURIComponent(f.id)}`}>{f.p ? <MathTitle text={f.p.title} /> : f.id}</Link></td>
                  <td role="cell" style={{ fontSize: ".85rem" }}><Small s={N("Why⟨it was flagged⟩")} />{aiReason(f.reason)}</td>
                  <td role="cell" className="action-links">
                    <a href={reviewReportUrl(f.id)} target="_blank" rel="noreferrer" {...tx("challenge⟨link⟩")} />
                    <a href={reviewIssuesUrl(f.id)} target="_blank" rel="noreferrer" {...tx("reports⟨link⟩")} />
                  </td>
                </tr>
              ))}
            </tbody>
          </table>
        </>
      )}
    </main>
  );
}

/** The flag's reason without the night audit's common preamble, cut to a table cell. */
function aiReason(reason: string) {
  const r = reason.replace(/^Night audit[^:]*:\s*/u, "");
  return r.length > 260 ? `${r.slice(0, 259).trimEnd()}…` : r;
}
