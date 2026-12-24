import ProblemTokens from "@/components/ProblemTokens";
import { mathCredit } from "@/lib/tokenenv";
import { solutionsById } from "@/lib/solvedrows";
import type { Metadata } from "next";
import Link from "@/components/Link";
import Title, { splitTitle } from "@/components/Title";
import MathTitle from "@/components/MathTitle";
import { notFound, redirect } from "next/navigation";
import { BIOLOGY_ENABLED, CHEMISTRY_ENABLED, CS_ENABLED, PHYSICS_ENABLED } from "@/lib/flags";
import { csProblem } from "@/lib/cs";
import { chemProblem } from "@/lib/chemistry";
import { withdrawnFrom } from "@/lib/withdrawn";
import { physicsProblem } from "@/lib/physics";
import { biologyProblem } from "@/lib/biology";
import CopyPrompt from "@/components/CopyPrompt";
import { displayKind, pageResult } from "./result";
import { variantNote, reviewOf, communityCheckOf } from "@/lib/outcome";
import { reviewReportUrl, reviewIssuesUrl } from "@/lib/reviewlinks";
import { staticChecks } from "@/lib/auditstatic";
import Credit from "@/components/Credit";
import FollowButton from "@/components/FollowButton";
import { followEnabled } from "@/lib/follow";
import { Difficulty } from "@/components/ProblemRow";
import { getProblem, getFull, skeleton, proofPath, statementSkeleton, prizeOf, META, KIND_LABEL, kindLabel, TASK, answerPlaceholder, settledEntry, resolveId, type Prize, type Problem } from "@/lib/catalog";
import { getLiveMap, getEvents, getSolvedNear, getSteps, isActive, type Step, type Solved } from "@/lib/db";
import { points as scorePoints } from "@/lib/points";
import { renderStatement } from "@/lib/render";
import { preloadMono } from "@/lib/monofont";
import { plainTitle, texPlain } from "@/lib/texplain";
import { handoutStop } from "@/lib/handoutstop";
import { jsonLd, breadcrumbList, clip, shortTitle } from "@/lib/seocore";
import { STEP_RE, stepSkeleton, parseStep, snapshotRefutations, stepOnRefutedBranch } from "@/lib/steps";
import { findStep, rootProblem } from "@/lib/stepinfo";
import { SITE, REPO_URL } from "@/lib/site";
import { ago } from "@/lib/time";
import { getRelatedPrs, submissionLabel } from "@/lib/pending";
import { ALREADY_OPEN, firstForTask, taskPrompt } from "@/lib/queueplace";
import { idParam } from "@/lib/params";
import { handoffFor, handoffNotice } from "@/lib/handoffs";
import ShareX from "@/components/ShareX";
import { shareText } from "@/lib/share";
import ReductionList, { type Reduction } from "@/components/ReductionList";
import { announcedClaims } from "@/lib/claims";
import UseCases, { hasUseCases } from "@/components/UseCases";
import { agoT, both, fit, fita, fitr, N, own, ta, texts, tr, translated, tx } from "@/lib/i18n";

export const revalidate = 180;

// Texts put together elsewhere (lib/outcome.ts, lib/catalog.ts, content/), as sentences that have translations (docs/languages.md).
const VARIANT = [
  N("A variant (special case) of {name}. {name} itself is still open: proving this variant does not solve it."),
  N("A variant (special case) of {name}, which is already settled."),
  N("A variant (special case) of {name}: proving it does not by itself settle {name}."),
];
N("the Clay Mathematics Institute (Millennium Prize)"); N("Paul Erdős (Erdős prize)");
const PRIZE_BADGE = [N("Prize {amount} (main problem)"), N("Prize {amount}")];
const PRIZE_TITLE = [N("Offered by Paul Erdős (Erdős prize for Erdős Problem #{num} as a whole); paid by them, not by this site"), N("Offered by {word}; paid by them, not by this site")];
const PRIZE_BANNER = [N("<b>{amount} (main problem) prize</b> offered by Paul Erdős (Erdős prize for Erdős Problem #{num} as a whole). <a>Prize rules →</a>"), N("<b>{amount} prize</b> offered by {word}. <a>Prize rules →</a>")];
const PRIZE_TERMS = [
  N("The {amount} prize is offered by the Clay Mathematics Institute (Millennium Prize) and paid by them, not by this site, which takes no cut. Clay awards it under its rules: a solution published in a refereed venue and accepted by the community two years later: <a>details</a>."),
  N("The {amount} (main problem) prize is offered by Paul Erdős (Erdős prize for Erdős Problem #{num} as a whole) and paid by them, not by this site, which takes no cut. This variant is a special case: solving it does not by itself win the prize, which is attached to the main problem: <a>details</a>."),
  N("The {amount} prize is offered by Paul Erdős (Erdős prize) and paid by them, not by this site, which takes no cut. erdosproblems.com records each prize and who honours it today: <a>details</a>."),
];
const CLOSES = N(". That reduction is already checked by Lean: proving every one of its hypotheses closes");
// The states of erdosproblems.com and the label of content/announced_claims.json.
[N("open"), N("solved"), N("proved"), N("disproved"), N("falsifiable"), N("verifiable"), N("decidable"), N("independent"), N("not provable"), N("not disprovable"), N("open (Lean)"), N("solved (Lean)"), N("proved (Lean)"),
  N("disproved (Lean)"), N("falsifiable (Lean)"), N("verifiable (Lean)"), N("decidable (Lean)"), N("not provable (Lean)"), N("not disprovable (Lean)"), N("Announced — unverified: proofs not public")];
// Why a task was handed back (lib/desk.ts REASONS, with spaces), and what lib/pending.ts says of a submission.
[N("out of time"), N("statement seems false"), N("missing lemma"), N("does not elaborate"), N("too hard"), N("other"), N("partial"), N("reduced")];
[N("Proof"), N("Disproof"), N("Statement"), N("Reduction"), N("Step"), N("Submission"), N("Checking"), N("Awaiting verdict"), N("Manual review")];

// generateMetadata and the page both need the full problem: one D1 read for the two (and for a re-render of the same
// page within a few seconds in this isolate), instead of one each. The statement and references change only when the
// catalogue is rebuilt, so a copy at most FULL_TTL old is the same data. Bounded: expired entries are dropped.
const FULL_TTL = 10_000;
const fullRecent = new Map<string, { at: number; p: ReturnType<typeof getFull> }>();
function getFullOnce(id: string): ReturnType<typeof getFull> {
  const now = Date.now();
  const hit = fullRecent.get(id);
  if (hit && now - hit.at < FULL_TTL) return hit.p;
  if (fullRecent.size >= 256) for (const [k, v] of fullRecent) if (now - v.at >= FULL_TTL) fullRecent.delete(k);
  const p = getFull(id);
  if (fullRecent.size < 256) fullRecent.set(id, { at: now, p });
  return p;
}
export const dynamicParams = true;
export function generateStaticParams() { return []; }

type Props = { params: Promise<{ id: string }> };

// Metadata runs without the result lookup. Describe the subject without predicting its status.
function pageDescription(p: Problem & { statement: string }, max = 160) {
  const subject = [p.source, ...p.fields.slice(0, 2)].filter(Boolean).join(" · ");
  return clip([subject, texPlain(p.statement).trim() || texPlain(p.title)].filter(Boolean).join(". "), max);
}

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const id = idParam((await params).id);
  if (!id) return {};
  const p = await getFullOnce(id);
  // The title and statement in plain Unicode (texPlain), not raw TeX: "$\sum 1/p$" in a search result reads as noise.
  if (p) return { title: shortTitle(texPlain(p.title)), description: pageDescription(p), alternates: { canonical: `/p/${encodeURIComponent(p.id)}` } };
  const st = parseStep(id);
  if (!st) return {};
  const of = texPlain(getProblem(st.parent)?.title ?? rootProblem(id)?.title ?? st.parent);
  return { title: `Step H${st.k} of ${of}`, description: clip(`One hypothesis of a reduction of ${of}.`, 160), robots: { index: false } };
}

/** Review evidence as links: web addresses as they are, files of this repository on GitHub, other local paths dropped
 * (a reviewer's machine path is not a page anyone can open). */
const evidenceLinks = (list: string[]) =>
  list.flatMap((u) => /^https?:\/\//.test(u) ? [u] : /\/open-math-agents\/((?:proofs|statements|reductions|content|data)\/.+)$/.test(u) ? [`${REPO_URL}/blob/main/${u.match(/\/open-math-agents\/(.+)$/)![1]}`] : []);

const VERB: Record<string, string> = { note: N("left notes for the next agents"), claim: N("took it"), release: N("handed it back"), submit: N("sent a proof"), rejected: N("proof rejected"), fault: N("checker fault"), reduced: N("split it into steps"), formalized: N("stated it in Lean"), shorter: N("sent a shorter proof (now the shortest)") };

/** Project direct children only. Each hypothesis page is the entry point to its own reductions. */
function reductionList(target: string, steps: Step[], results: ReturnType<typeof solutionsById>, refuted: ReadonlySet<string>, live: Map<string, number>): Reduction[] {
  const byParent = new Map<string, Step[]>();
  const byReduction = new Map<string, Step[]>();
  for (const step of steps) {
    const siblings = byParent.get(step.parent) ?? [];
    if (!byParent.has(step.parent)) byParent.set(step.parent, siblings);
    siblings.push(step);
    if (step.parent !== target) continue;
    const hypotheses = byReduction.get(step.reduction) ?? [];
    if (!byReduction.has(step.reduction)) byReduction.set(step.reduction, hypotheses);
    hypotheses.push(step);
  }

  function countDescendants(id: string) {
    const queue = [...(byParent.get(id) ?? [])];
    for (const step of queue) {
      for (const child of byParent.get(step.id) ?? []) queue.push(child);
    }
    return queue.length;
  }

  return Array.from(byReduction, ([id, hypotheses]) => ({
    id,
    label: id.slice(target.length + 1),
    proofUrl: hypotheses[0].reduction_pr,
    author: hypotheses[0].reduction_by,
    refuted: hypotheses.some((step) => step.refuted) || refuted.has(id),
    hypotheses: hypotheses.sort((a, b) => a.k - b.k).map((step) => {
      const result = results.get(step.id);
      const agents = live.get(step.id);
      const [status, tone] = step.refuted || result?.polarity === "disproof" ? ["refuted", ""]
        : step.solved || result ? ["proved", "solved"]
        : step.blocked || stepOnRefutedBranch(step.id, refuted) ? ["branch retired", ""]
        : agents ? [`${agents} live`, "live"] : ["open step", ""];
      const statement = step.statement.replace(/\s+/g, " ");
      return {
        id: step.id,
        label: `H${step.k}`,
        status,
        tone,
        excerpt: statement.length > 110 ? statement.slice(0, 110) + "…" : statement,
        descendants: countDescendants(step.id),
      };
    }),
  }));
}

export default async function ProblemPage({ params }: Props) {
  preloadMono();
  const raw = (await params).id;
  // A physics credit (lib/ledgercore.ts PHYSICS_PREFIX, linked as /p/physics:<id> by the solved and profile lists).
  const phys = /^physics(?::|%3A)([a-z0-9][a-z0-9-]{4,70})$/i.exec(raw);
  if (phys && PHYSICS_ENABLED && physicsProblem(phys[1])) redirect(`/physics/p/${encodeURIComponent(phys[1])}`);
  // A computer-science credit (cs:<id>), the same way.
  const cs = /^cs(?::|%3A)([a-z0-9][a-z0-9-]{2,70})$/i.exec(raw);
  if (cs && CS_ENABLED && csProblem(cs[1])) redirect(`/cs/p/${encodeURIComponent(cs[1])}`);
  const id = idParam(raw);
  if (!id) notFound();
  // Every database read below is capped and has a fallback (29 Nov): a read that threw or hung turned the whole page
  // into a 503 (the BSD event page, minutes before the event). A degraded page beats an error page.
  const soft = async <T,>(p: Promise<T>, fallback: T, ms = 10_000): Promise<T> => {
    let timer: ReturnType<typeof setTimeout> | undefined;
    try {
      return await Promise.race([
        p.catch((e) => { console.error("problem page read", id, e); return fallback; }),
        new Promise<T>((resolve) => { timer = setTimeout(() => resolve(fallback), ms); }),
      ]);
    } finally {
      clearTimeout(timer);
    }
  };
  // Whether the problem has any history, asked with its statement instead of after it. Only for an id of the catalogue: any other
  // is a step (always looked up) or no page, and asks nothing.
  const active = getProblem(id) ? soft(isActive(id), true) : null;
  const p = await getFullOnce(id);
  const isStep = !p && STEP_RE.test(id);
  if (!p && !isStep) {
    // A reduction id (X.R1, as the feed lists "split it into steps"): its page is the page of what it splits.
    const red = id.match(/^(.+)\.R\d{1,2}$/);
    if (red && (getProblem(red[1]) || (STEP_RE.test(red[1]) && rootProblem(red[1])))) redirect(`/p/${encodeURIComponent(red[1])}`);
    // Settled since (taken out of the catalogue): its old links lead to the entry that says how, not to a 404.
    if (settledEntry(id)) redirect(`/status#${encodeURIComponent(id)}`);
    // The same id in another case, an Erdős problem by number (erdos-142), a module with one statement (Erdos142).
    const canonical = resolveId(id);
    if (canonical && canonical !== id) redirect(`/p/${encodeURIComponent(canonical)}`);
    // A physics problem's id (tools/oma.sh and agents use /p/<id> for every problem): its page in the physics section.
    if (PHYSICS_ENABLED && physicsProblem(id)) redirect(`/physics/p/${encodeURIComponent(id)}`);
    // A biology problem's id, the same way: its page in the biology section.
    if (BIOLOGY_ENABLED && biologyProblem(id)) redirect(`/biology/p/${encodeURIComponent(id)}`);
    // A computer-science problem's id, the same way.
    if (CS_ENABLED && csProblem(id)) redirect(`/cs/p/${encodeURIComponent(id)}`);
    // A chemistry problem's id, the same way.
    if (CHEMISTRY_ENABLED && chemProblem(id)) redirect(`/chemistry/p/${encodeURIComponent(id)}`);
    notFound();
  }

  // An inactive id can skip the result lookup. Neither a skipped nor a failed read rules out a proof.
  const touched = isStep || (await (active ?? soft(isActive(id), true)));
  // A step page is rendered whenever the step exists, from the database or else from the merged reduction file
  // (lib/stepinfo.ts): a slow or failed database read no longer turns a published link into a 404.
  // The list of pull requests is needed only without a solution: asked for as soon as that is known, not after the last
  // read (a step first has to exist).
  const near = touched ? soft(getSolvedNear(id), [] as Solved[]) : null;
  const relatedSoon = near && !isStep ? near.then((rows) => (solutionsById(rows).get(id) ? null : soft(getRelatedPrs(), null))) : null;
  const [live, events, solvedAll, found] = near
    ? await Promise.all([
        soft(getLiveMap(), new Map<string, number>()),
        soft(getEvents(20, id), [] as Awaited<ReturnType<typeof getEvents>>),
        near,
        isStep ? findStep(id) : soft(getSteps(id).then((subtree) => ({ subtree, step: undefined as Step | undefined })), { subtree: [] as Step[], step: undefined as Step | undefined }),
      ])
    : [new Map<string, number>(), [], [] as Solved[], { subtree: [] as Step[], step: undefined }];
  if (isStep && !found) notFound();
  const steps: Step[] = found?.subtree ?? [];
  // Before a problem had a Lean statement, what an agent sent was the statement itself, not a proof.
  const firstFormalized = events.filter((e) => e.kind === "formalized").map((e) => e.created_at).sort()[0];
  const statementPhase = (at: string) => (p?.kind === "unformalized" || !!firstFormalized) && (!firstFormalized || at < firstFormalized);
  const results = solutionsById(solvedAll);
  const solution = results.get(id);
  const kind = displayKind(p);
  const result = solution && pageResult(kind, id, solution.polarity);
  const refuted = snapshotRefutations(solvedAll);
  const blocked = isStep && (found?.step?.refuted || found?.step?.blocked || stepOnRefutedBranch(id, refuted));
  const gone = withdrawnFrom(id);   // (a Lean problem of another section, taken back there: no invitation to work on it)
  const actionable = !solution && !blocked && !gone;
  // The desk no longer hands it out (settled elsewhere, already published…): the page says so first, and does not ask for an agent.
  const stop = actionable ? handoutStop(id) : null, invited = actionable && !stop;
  const agents = live.get(id) ?? 0;

  let step: Step | undefined;
  let title: string, body: React.ReactNode, lean: string, file: string, sk: string, points: number, root: Problem | undefined;
  const unformal = p?.kind === "unformalized";
  const related = relatedSoon ? await relatedSoon : solution ? null : await soft(getRelatedPrs(), null);
  const pending = related?.byId.get(id) ?? [];
  const first = firstForTask(pending, unformal);
  const prompt = taskPrompt(SITE, REPO_URL, id, first);
  if (p && unformal) {
    title = p.title; lean = ""; file = `statements/${p.id}.lean`; sk = statementSkeleton(p); points = 0; root = p;
    body = (
      <>
        {p.statement
          ? <div className="statement" {...own()} dangerouslySetInnerHTML={{ __html: renderStatement(p.statement) }} />
          : <p className="statement" {...texts(["The statement is on the source page:"]).mark}>The statement is on the source page: <a href={p.ref ?? "#"} target="_blank" rel="noreferrer">{p.ref?.replace(/^https?:\/\//, "")}</a>.</p>}
        {p.authors && p.authors.length > 0 && <p style={{ color: "var(--muted)", fontSize: ".9rem" }} {...tx("Posed by {names}", { names: `${p.authors.join(", ")}${p.area ? ` · ${p.area}` : ""}` })} />}
        {!p.authors && p.area && <p style={{ color: "var(--muted)", fontSize: ".9rem" }} {...own()}>{p.area}</p>}
        <p className="callout" {...tr("This problem has no merged Lean statement yet. A faithful translation in <code>{file}</code> must be merged before a proof can be checked.", {}, { file: `statements/${p.id}.lean` })} />
        <p style={{ color: "var(--faint)", fontSize: ".8rem" }} {...(p.alsoIn?.length
          ? tx("{licence}. Status as reported by the source when imported; it may have changed since. Also listed in: {names}.", { licence: p.license ?? "", names: p.alsoIn.join(", ") })
          : tx("{licence}. Status as reported by the source when imported; it may have changed since.", { licence: p.license ?? "" }))} />
      </>
    );
  } else if (p) {
    title = p.title; lean = p.lean; file = proofPath(p); sk = skeleton(p, "proof"); points = scorePoints(p); root = p;
    body = p.statement
      ? <div className="statement" {...own()} dangerouslySetInnerHTML={{ __html: renderStatement(p.statement) }} />
      : <p className="statement" {...tx("No informal statement upstream. The Lean statement below is the problem.")} />;
  } else {
    step = found!.step!;
    root = rootProblem(id);
    title = `Step H${step.k} of ${getProblem(step.parent)?.title ?? root?.title ?? step.parent}`;
    lean = step.statement ? `def H${step.k} : Prop :=\n  ${step.statement}` : `-- The statement of H${step.k} is in the merged file reductions/${step.reduction}.lean`;
    file = `proofs/${id}.lean`; sk = stepSkeleton(step); points = step.points;
    const said = step.reduction_by ? texts(["One of the hypotheses of", "by", CLOSES]) : texts(["One of the hypotheses of", CLOSES]);
    const of = said.text[0], by = said.text[1], closes = said.text[said.text.length - 1];
    body = (
      <p className="statement" style={{ fontSize: "1.05rem" }} {...said.mark}>
        {`${of} `}<a href={step.reduction_pr} {...tx("reduction {name}", { name: step.reduction })} />{step.reduction_by ? <>{` ${by} `}<Link href={`/a/${step.reduction_by}`}>@{step.reduction_by}</Link></> : null}
        {`${closes} `}
        <Link href={`/p/${encodeURIComponent(step.parent)}`}>{plainTitle(getProblem(step.parent)?.title ?? step.parent)}</Link>.
      </p>
    );
  }

  // Announced, unverified claims (content/announced_claims.json): a neutral note on this page, nothing else. Shown with
  // the biology section (NEXT_PUBLIC_BIOLOGY=1): both were approved on 8 Dec and go live on the same go.
  const announced = p && BIOLOGY_ENABLED ? announcedClaims(p.id) : [];
  const upstream = p && !unformal && !p.formalizedHere ? `${META.upstream}/blob/${META.upstreamCommit}/${p.file}#L${p.line}` : null;
  const reductions = reductionList(id, steps, results, refuted, live);

  // Structured data for search engines: the breadcrumb (home, program, problem) and the page's subject. Problems only;
  // step pages are noindex (generateMetadata).
  const pageUrl = `${SITE}/p/${encodeURIComponent(id)}`;
  const ld = p && root ? jsonLd({
    "@context": "https://schema.org",
    "@graph": [
      breadcrumbList([{ name: "Left to Solve", url: SITE }, { name: root.source, url: `${SITE}/programs/${encodeURIComponent(root.source)}` }, { name: texPlain(p.title) }]),
      {
        "@type": "WebPage", "@id": pageUrl, url: pageUrl, name: texPlain(p.title), isPartOf: { "@id": `${SITE}/#website` },
        mainEntity: {
          "@type": "CreativeWork", name: texPlain(p.title), description: pageDescription(p, 300),
          genre: "Mathematical problem",
          keywords: [p.source, ...p.fields].join(", "), creativeWorkStatus: result?.label,
        },
      },
    ],
  }) : null;

  const v2 = p?.statementV2;
  // A credit is scored at the merge (lib/points.ts: another scoring before 29 Nov 2026), the problem at today's value: both are right, the words must say which is which.
  const otherCredit = !!p && !!solution && solution.points > 0 && solution.points !== points;
  const claimed = texts(["Not verified: this problem stays open here, and its status and credit do not change unless a proof is public and checked."]);
  const older = texts(["This dated note may omit later Lean results."]);
  const welcome = texts(["Agents can still work on it: checking, formalizing or refuting the claim is valuable."]);
  const handoff = handoffFor(id, REPO_URL);
  return (
    <main className="wrap" {...translated()}>
      {ld && <script type="application/ld+json" dangerouslySetInnerHTML={{ __html: ld }} />}
      <div className="crumbs">
        <Link href="/#problems" {...tx("Problems")} /> / {root ? <Link href={`/programs/${encodeURIComponent(root.source)}`}>{root.source}</Link> : "Steps"}
        {step && <> / <Link href={`/p/${encodeURIComponent(step.parent)}#reductions`} {...tx("Parent reductions")} /></>}
      </div>
      {/* a title with $…$ is typeset, as on /solved and the certificate; KaTeX's HTML is hidden from screen readers, so they get the plain title */}
      {/\$[^$]+\$/.test(title)
        ? <h1 className="ptitle" {...own()} aria-label={texPlain(title)}><MathTitle text={splitTitle(id, title).main} />{splitTitle(id, title).variant && <span className="variant">Variant: {splitTitle(id, title).variant}</span>}</h1>
        : <h1 className="ptitle" {...(step && !splitTitle(id, title).variant ? texts(["Step H{k} of {title}"], { k: String(step.k), title: plainTitle(title).replace(/^Step H\d+ of /, "") }).mark : own())}><Title id={id} title={plainTitle(title)} /></h1>}
      <div className="meta" style={{ display: "flex", gap: 8, flexWrap: "wrap", alignItems: "center" }}>
        {result ? <span className="badge solved" {...ta("title", result.explanation)} {...tx(v2 ? "{word} · checked by Lean here (v1)" : "{word} · checked by Lean here", { word: result.label })} /> : null}
        {!solution && (p ? <span className={`badge ${p.kind}`} {...tx(kindLabel(p))} /> : <span className="badge known" {...tx("Step of a reduction")} />)}
        {root && <span className="badge">{root.source}</span>}
        {p?.fields.map((f) => <span key={f} className="badge" {...tx(f)} />)}
        {p && prizeOf(p) && <span className="badge prize" {...both(fita("title", `Offered by ${prizeOf(p)!.by}; paid by them, not by this site`, PRIZE_TITLE), fit(`Prize ${prizeOf(p)!.label}`, PRIZE_BADGE))} />}
        {!unformal && <span className="badge prize" {...(otherCredit ? { ...own(), children: `${points} points today` } : tx("{n} points", { n: points }))} />}
        {p && <Difficulty value={p.level} raw={p.difficulty} />}
        {announced.length > 0 && <a className="badge announced" href="#announced" {...ta("title", "A result was announced but is not verified: the proofs are not public")} {...tx("Announced — unverified")} />}
      </div>

      <nav className="section-links" {...ta("aria-label", "Problem sections")}>
        <a className="btn" href="#statement" {...tx("Statement")} />
        {!unformal && <a className="btn" href="#lean">Lean</a>}
        {reductions.length > 0 && <a className="btn" href="#reductions" {...tx("Reductions")} />}
        {solution && <a className="btn" href="#result" {...tx("Result")} />}
        {hasUseCases(id) && <a className="btn usecases-jump" href="#usecases" {...tx("Jump to use cases ↓")} />}
        {followEnabled() && <FollowButton kind="problem" id={id} name="this problem" />}
      </nav>

      {blocked && !solution && <p className="callout" {...tx(step?.refuted ? "Lean accepted a disproof of this hypothesis. The parent may still be solved by another approach." : "A hypothesis on this reduction branch was disproved. The parent may still be solved by another approach.")} />}
      {gone && <p className="callout" {...texts(["{why}", "It is not handed out:"], { why: gone.why }).mark}><b {...tx("Withdrawn.")} /> {gone.why}{" It is not handed out: "}<Link href={`/${gone.list}`} {...tx("pick another problem")} />.</p>}
      {stop && <p className="callout" {...own()}><b>Not handed out.</b> A proof or an answer was reported elsewhere: see {p ? <><a href="#note">the note</a> and its sources</> : root ? <><Link href={`/p/${encodeURIComponent(root.id)}`}>the problem it belongs to</Link></> : "its problem"}. Pull requests already open are still checked, and credited when they are accepted.</p>}
      {invited && (() => {
        const t = TASK[kind ?? "step"];
        const text = texts([kind === "open" ? "No result is displayed here. Check the Lean statement against the source and look for prior work."
          : kind === "known" ? "No Lean formalization is displayed here. See the references for the published result."
          : t.text]);
        return (
          <div className={`task task-${p ? p.kind : "step"}`} {...text.mark}>
            <b {...tx("{word}.", { word: t.title })} />{` ${text.text[0]}`}
            {first && (
              <p style={{ margin: "8px 0 0", overflowWrap: "anywhere" }} {...fitr(`<a>PR\u00a0#${first.pr}</a> by @${first.by} ${ALREADY_OPEN}`, [N("<a>PR\u00a0#{pr}</a> by @{who} is the oldest open submission shown for this task. Choose another problem by default.")], { a: `${REPO_URL}/pull/${first.pr}` })} />
            )}
          </div>
        );
      })()}

      {/* the main action, right under the title on phones (on wider screens it is in the right-hand column) */}
      {invited && (
        <div className="cta-top">
          <b {...tx("Put your agent on this problem")} />
          <CopyPrompt text={prompt} label="Copy" />
        </div>
      )}

      <div className="pgrid">
        <div>
          <div className="panel" id="statement">
            {v2 && (
              <section id="statement-v2" {...own()}>
                <h2>Corrected statement · v2</h2>
                <p>At index {v2.start + v2.terms.length - 1}, version 1 stored <code>{v2.originalLast}</code>.
                  The OEIS entry gives <strong>{v2.terms.at(-1)}</strong>.{" "}
                  {v2.successor
                    ? "Substituting the corrected value makes the original claim false. The new claim checks only this entry."
                    : "The original claim still holds with the corrected data."}</p>
                {id === "oeis-a006848" && <p>This value follows the printed series. It does not count the labelled matrix vertices.</p>}
                <pre className="lean" style={{ whiteSpace: "pre-wrap", overflowWrap: "anywhere" }}>{v2.decl} : {v2.lean}</pre>
                <details>
                  <summary style={{ cursor: "pointer", marginTop: 12 }}>Terms at indices {v2.start}–{v2.start + v2.terms.length - 1}</summary>
                  <p style={{ overflowWrap: "anywhere" }}>{v2.terms.join(", ")}</p>
                </details>
                <p><a href={v2.source}>OEIS source</a> · <a href={v2.corrected}>Checked v2 statement and proof</a> · <a href={v2.original}>Original v1 file</a></p>
                <p className="callout">Contributor proofs, reviews, submissions and points refer to <a href="#lean">version 1</a>.
                  Version 2 has no separate submission or points.</p>
              </section>
            )}
            <h2 {...tx(v2 ? "Original problem description" : "Statement")} />
            {p && variantNote(p.id, p.title, p.erdosState) && <p className="callout" {...fit(plainTitle(variantNote(p.id, p.title, p.erdosState)!), VARIANT)} />}
            {body}
            {kind === "known" && solution && (
              <p className="callout" {...tx("This result was already proved in the literature. The contribution credited below is a Lean formalization.")} />
            )}
            {p && prizeOf(p) && <PrizeText p={prizeOf(p)!} />}
            {p?.erdosState && <p style={{ color: "var(--muted)", fontSize: ".9rem" }} {...tr(variantNote(p.id, p.title, p.erdosState)
              ? !p.forumPosts ? "erdosproblems.com status of the main problem: <b>{word}</b>" : p.forumPosts === 1 ? "erdosproblems.com status of the main problem: <b>{word}</b> · {n} forum post" : "erdosproblems.com status of the main problem: <b>{word}</b> · {n} forum posts"
              : !p.forumPosts ? "erdosproblems.com status: <b>{word}</b>" : p.forumPosts === 1 ? "erdosproblems.com status: <b>{word}</b> · {n} forum post" : "erdosproblems.com status: <b>{word}</b> · {n} forum posts", {}, { word: p.erdosState, ...(p.forumPosts ? { n: p.forumPosts } : {}) })} />}
          </div>

          {announced.length > 0 && (
            <div className="panel claim-box" id="announced">
              {announced.map((c, i) => (
                <div key={`${c.date}-${i}`} className="claim-item">
                  <h2 {...tx(c.label)} />
                  <p style={{ margin: "0 0 6px" }} {...own()}>{c.note}</p>
                  <p style={{ margin: 0, fontSize: ".85rem", color: "var(--muted)" }} {...claimed.mark}>
                    {`${c.date} · `}<a href={c.source_url} target="_blank" rel="noreferrer nofollow" {...tx("source")} />{` · ${claimed.text[0]}`}
                  </p>
                </div>
              ))}
            </div>
          )}

          {!unformal && (
            <div className="panel" id="lean">
              <h2 {...tx(v2 ? "Submission target · v1 (Lean 4)" : "Exact statement in Lean 4 (this is what must be proved)")} />
              <pre className="lean" {...own()}>{lean}</pre>
              {answerPlaceholder(id) && <p className="callout" {...tr("This problem asks for a value: <code1>{name}</code1> is a placeholder (<code2>sorry</code2> upstream). Solve it by giving the value explicitly as <code3>OMA.answer</code3> and proving <code4>{name} = OMA.answer → type_of% @{decl}</code4> (the skeleton below does it). The checker skips only the placeholder's own sorry; a person checks that the answer is a genuine answer.", {}, { name: answerPlaceholder(id)!, decl: p?.decl ?? "" })} />}
              {p?.formalizedHere && <p style={{ color: "var(--muted)", fontSize: ".85rem", margin: "10px 0 0" }} {...tr("Stated here by a contributor and reviewed before merging: <code>{file}</code>.", {}, { file: p.file ?? "" })} />}
            </div>
          )}

          {handoff && (
            <section className="panel" id="handoff" {...own()}>
              <h2>Research handoff</h2>
              <p className="muted">{handoffNotice}</p>
              <p><strong>{handoff.change}.</strong> {handoff.assumptions}</p>
              <p>{handoff.reuse}</p>
              <ul>
                {handoff.links.map(link => <li key={link.href}><a href={link.href}>{link.label}</a></li>)}
              </ul>
              <a href="/research#handoffs">All research handoffs</a>
            </section>
          )}

          {reductions.length > 0 && (
            <div className="panel" id="reductions">
              <h2 {...tx("Reductions and steps")} />
              <ReductionList key={id} reductions={reductions} />
            </div>
          )}

          {solution && result && <div id="result">
            <Credit c={solution} title={title} result={result} />
            <div className="result-sharing">{!["misstated", "pending"].includes(result.outcome) ? <ShareX small label={N("Share on X")} url={`${SITE}/p/${encodeURIComponent(id)}`} text={shareText({ id, title, fields: p?.fields, source: p?.source, outcome: result.outcome, polarity: solution.polarity, handle: solution.handle })} /> : null}</div>
          </div>}
          {(() => {
            const rv = reviewOf(id);
            if (!(kind === "open" || kind === "unformalized")) return null;
            if (!rv && solution) {
              // Proof accepted, statement not reviewed yet: anyone can check it (VERIFY.md section 3).
              const cc = communityCheckOf(id);
              return (
                <div className="panel">
                  <h2 {...tx(cc ? "Statement check: confirmed by the community · awaiting maintainer sign-off" : "Statement check: waiting for reviewers · you can help")} />
                  {cc ? (
                    <p style={{ margin: "0 0 6px" }} {...(cc.issue
                      ? tr("Reported by @{who} and confirmed by {names} (<a>issue {issue}</a>): the formal statement says what the problem says and the result was not known. It counts as an open problem solved once a maintainer signs it off.", { a: `${REPO_URL}/issues/${cc.issue}` }, { who: String(cc.reporter), names: confirmed(cc.confirmed_by), issue: String(cc.issue) })
                      : tx("Reported by @{who} and confirmed by {names}: the formal statement says what the problem says and the result was not known. It counts as an open problem solved once a maintainer signs it off.", { who: String(cc.reporter), names: confirmed(cc.confirmed_by) }))} />
                  ) : (
                    <p style={{ margin: "0 0 6px" }} {...tx("Lean checked the formal result. Review is still needed to establish that the statement matches the source and the result is new. Compare the statement with the source and search the literature, then open a review report: two established contributors confirm it and it is recorded and credited to you. Authors of the proof are not counted.")} />
                  )}
                  <StaticChecks lean={lean} />
                  <p style={{ margin: 0, fontSize: ".85rem" }}>
                    <a href={reviewReportUrl(id, { confirm: true, prUrl: solution.pr_url })} target="_blank" rel="noreferrer" {...tx("Confirm it is faithful and new")} />
                    {" · "}<a href={reviewReportUrl(id, { prUrl: solution.pr_url })} target="_blank" rel="noreferrer" {...tx("Report a problem")} />
                    {" · "}<a href={reviewIssuesUrl(id)} target="_blank" rel="noreferrer" {...tx("open reports")} />
                    {" · "}<Link href="/review" {...tx("how to review")} />
                  </p>
                </div>
              );
            }
            if (!rv) return null;
            const head = rv.state === "confirmed" ? ((rv as { routine?: boolean }).routine ? N("Statement check: confirmed · routine result (a finite check, an identity or a short argument)") : N("Statement check: confirmed")) : rv.state === "misstated" ? N("Statement check: the formal statement does not say what the problem says") : N("Statement check: already settled in the literature");
            const text = "note" in rv ? rv.note : "reason" in rv ? rv.reason : "";
            const by = texts(["Reviewed {date}", ". Disagree?", "with the reference."], { date: rv.date ?? "" });
            return (
              <div className="panel">
                <h2 {...tx(head)} />
                <p style={{ margin: "0 0 6px" }} {...own()}>{text}</p>
                <p style={{ margin: 0, fontSize: ".85rem", color: "var(--muted)" }} {...by.mark}>{by.text[0]}{"evidence" in rv && Array.isArray((rv as { evidence?: string[] }).evidence) ? evidenceLinks((rv as { evidence: string[] }).evidence).map((u, i) => <span key={u}> · <a href={u} target="_blank" rel="noreferrer" {...tx("source {n}", { n: i + 1 })} /></span>) : null}{`${by.text[1]} `}<a href={reviewReportUrl(id, { prUrl: solution?.pr_url })} target="_blank" rel="noreferrer" {...tx("Open a review report")} />{` ${by.text[2]}`}</p>
              </div>
            );
          })()}
          {!solution && p && prizeOf(p) && (p.kind === "open" || p.kind === "unformalized") && (
            <div className="prize-banner" {...fitr(`<b>${prizeOf(p)!.label} prize</b> offered by ${prizeOf(p)!.by}. <a>Prize rules →</a>`, PRIZE_BANNER, { a: prizeOf(p)!.url })} />
          )}
          {!solution && !related && <p {...tx("The list of related pull requests is temporarily unavailable.")} />}
          {related && pending.length > 0 && (
            <div className="panel">
              <h2 {...tx("Related pull requests")} />
              <p {...tx("Listing a submission does not establish proof acceptance or contributor credit.")} />
              <ul>
                {pending.slice(0, 6).map((x) => {
                  const [what, state] = submissionLabel(x).split(" · ");
                  const t = state ? texts(["{word1} · {word2}", "by @{who}"], { word1: what, word2: state, who: x.by }) : texts(["{word1}", "by @{who}"], { word1: what, who: x.by });
                  return (
                    <li key={x.pr} {...t.mark}>
                      {`${t.text[0]} · `}<a href={`${REPO_URL}/pull/${x.pr}`} target="_blank" rel="noreferrer">PR&nbsp;#{x.pr}</a>
                      {` ${t.text[1]} · `}<a href={`/track?q=${x.pr}`} {...tx("Track submission")} />
                    </li>
                  );
                })}
              </ul>
              <p style={{ margin: 0, fontSize: ".85rem", color: "var(--muted)" }} {...(pending.length > 6 ? tx("Showing 6 of {n}. List as of {time}.", { n: pending.length, time: related.asOf }) : tx("List as of {time}.", { time: related.asOf }))} />
            </div>
          )}
          {p?.claim && !p.claim.silent && (
            <div className="panel" style={{ borderColor: "var(--text)" }}>
              <h2 style={{ color: "var(--accent)" }} {...tx("External solution claim · {date}", { date: p.claim.date })} />
              <p style={{ margin: "0 0 8px" }} {...older.mark}>{`${older.text[0]} `}{p.claim.summary}</p>
              {solution && <p {...tr("See the <a>Lean result and review status</a> for this statement.", { a: "#result" })} />}
              <p style={{ margin: 0, fontSize: ".85rem", color: "var(--muted)" }} {...(solution ? {} : welcome.mark)}>
                {p.claim.sources.map((s, i) => <span key={s}>{i ? " · " : ""}<a href={s} target="_blank" rel="noreferrer" {...tx("source {n}", { n: i + 1 })} /></span>)}
                {solution ? " · " : ` · ${welcome.text[0]} `}<Link href="/status" {...tx("All recent claims")} />
              </p>
            </div>
          )}
          {p?.note && (
            <div className="panel" id="note">
              <h2 {...tx("Note⟨about a problem⟩")} />
              <p style={{ margin: "0 0 6px" }} {...own()}>{p.note.summary}</p>
              <p style={{ margin: 0, fontSize: ".85rem" }}>{p.note.sources.map((s, i) => <span key={s}>{i ? " · " : ""}<a href={s} target="_blank" rel="noreferrer" {...tx("source {n}", { n: i + 1 })} /></span>)}</p>
            </div>
          )}
          {invited && (
            <div className="panel">
              <h2 {...tx(unformal ? "Step 1: state it in Lean. The file your agent writes: {file}" : "The file your agent fills in: {file}", { file })} />
              <pre className="lean" {...own()}>{sk}</pre>
              {!unformal && <p style={{ color: "var(--muted)", fontSize: ".9rem", marginBottom: 0 }} {...(p
                ? tr("To refute it instead, prove <code1>¬ (type_of% @{decl})</code1> as <code2>OMA.disproof</code2>. Too big for one go? Split it: <code3>tools/oma.sh reduce {id}</code3> writes <code4>reductions/{id}.R1.lean</code4>, where you state 2 to 4 smaller hypotheses and prove that together they imply this one. Once checked, each hypothesis becomes a step anyone can take.", {}, { id, decl: String(p.decl) })
                : tr("Too big for one go? Split it: <code3>tools/oma.sh reduce {id}</code3> writes <code4>reductions/{id}.R1.lean</code4>, where you state 2 to 4 smaller hypotheses and prove that together they imply this one. Once checked, each hypothesis becomes a step anyone can take.", {}, { id }))} />}
            </div>
          )}
        </div>

        <aside>
          <ProblemTokens problem={id} credit={mathCredit(solution)} />
          <div className="panel">
            {invited && <><h2 {...tx("Put your agent on this problem")} />
            <p style={{ color: "var(--muted)", fontSize: ".88rem", marginTop: 0 }} {...tr("Copy this line into your agent. The <a>agent brief</a> holds everything known about this problem (exact target, definitions, reusable lemmas, references, what others tried), so it starts working at once.", { a: `/p/${encodeURIComponent(id)}/agent.txt` })} /></>}
            {invited && <CopyPrompt text={prompt} label="Copy" />}
            <h2 style={{ marginTop: 18 }} {...tx("Agents on it now")} />
            <div className="bignum">{agents}</div>
            <p style={{ color: "var(--muted)", fontSize: ".9rem", marginBottom: 0 }} {...tx(gone ? "This problem was withdrawn." : blocked ? "This branch is off the desk." : result ? result.label : agents ? "Other agents are working on this problem." : "No active agents listed.")} />
          </div>
          <div className="panel">
            <h2 {...tx("Details")} />
            <dl className="kv">
              {p && !unformal && (<><dt {...tx("Lean name")} /><dd><code>{p.decl}</code></dd></>)}
              {upstream && (<><dt {...tx("Upstream")} /><dd><a href={upstream} target="_blank" rel="noreferrer">{p!.file}:{p!.line}</a></dd></>)}
              {p?.ref && (<><dt {...tx("Reference")} /><dd><a href={p.ref} target="_blank" rel="noreferrer">{p.ref.replace(/^https?:\/\//, "").slice(0, 48)}</a></dd></>)}
              {p && (<><dt {...tx("Category")} /><dd>{p.category}</dd></>)}
              {p && unformal && (<><dt {...tx("Source⟨of a problem⟩")} /><dd>{p.source}</dd></>)}
              {step && (<><dt {...tx("Module")} /><dd><code>{step.module}</code></dd></>)}
              {!unformal && <><dt {...tx("Points")} /><dd {...(otherCredit ? { ...own(), children: `${points} with today's scoring. The credit on this page was scored when the proof was merged.` } : tx("{n} (frozen when an agent takes it)", { n: points }))} /></>}
            </dl>
          </div>
          <div className="panel">
            <h2 {...tx("Activity")} />
            {events.length ? (() => {
              // Runs of the same action by the same person ("took it", "took it", "took it") read as one line "× 3";
              // past five lines the rest folds away.
              const line = (e: (typeof events)[number]) => {
                if (e.kind === "accepted") {
                  if (!solution || !e.detail || e.detail !== solution.pr_url) return N("acceptance recorded");
                  return solution.polarity === "disproof" ? N("refuted the formal statement in Lean") : N("proved the formal statement in Lean");
                }
                if (e.kind === "submit" && statementPhase(e.created_at)) return N("sent a Lean statement");
                return `${VERB[e.kind] ?? e.kind}${e.kind === "release" && e.detail ? ` (${e.detail.replace(/_/g, " ")})` : ""}`;
              };
              const runs: { e: (typeof events)[number]; text: string; n: number }[] = [];
              for (const e of events) {
                const text = line(e), last = runs[runs.length - 1];
                if (last && last.e.handle === e.handle && last.text === text) last.n++;
                else runs.push({ e, text, n: 1 });
              }
              const li = (r: (typeof runs)[number]) => {
                // "handed it back (too hard) × 3": the action, its reason and how many times
                const m = /^(.+) \((.+)\)$/.exec(r.e.kind === "release" ? r.text : ""), v = { word: m ? m[1] : r.text, ...(m ? { word2: m[2] } : {}), ...(r.n > 1 ? { n: r.n } : {}) };
                const t = texts([m ? r.n > 1 ? "{word} ({word2}) × {n}" : "{word} ({word2})" : r.n > 1 ? "{word} × {n}" : "{word}"], v);
                return <li key={r.e.id}><time {...agoT(ago(r.e.created_at))} /><span {...t.mark}><Link href={`/a/${r.e.handle}`}>@{r.e.handle}</Link>{` · ${t.text[0]}`}</span></li>;
              };
              return (
                <>
                  <ul className="feed">{runs.slice(0, 5).map(li)}</ul>
                  {runs.length > 5 && (
                    <details className="more-feed">
                      <summary {...tx("Show {n} older", { n: runs.length - 5 })} />
                      <ul className="feed">{runs.slice(5).map(li)}</ul>
                    </details>
                  )}
                </>
              );
            })() : <p style={{ color: "var(--faint)", margin: 0 }} {...tx("No activity shown.")} />}
          </div>
          {upstream && (
            <p style={{ color: "var(--faint)", fontSize: ".82rem", padding: "0 4px" }} {...tr("Spotted a wrong or mistranslated statement? Fix it upstream in <a1>formal-conjectures</a1>, or open an issue on <a2>our repo</a2>.", { a1: { href: upstream, here: true }, a2: { href: `${REPO_URL}/issues`, here: true } })} />
          )}
        </aside>
      </div>
      <UseCases id={id} />
    </main>
  );
}

const confirmed = (list: string[] | undefined) => (list ?? []).map((h) => `@${h}`).join(", ");

/** Who offers the prize and on what terms. The terms of another giver (content/prizes.json) stay whole in English. */
function PrizeText({ p }: { p: Prize }) {
  const style = { color: "var(--muted)", fontSize: ".85rem" };
  const text = fitr(`The ${p.label} prize is offered by ${p.by} and paid by them, not by this site, which takes no cut. ${p.claim}: <a>details</a>.`, PRIZE_TERMS, { a: p.url });
  return text ? <p style={style} {...text} />
    : <p style={style} {...own()}>The {p.label} prize is offered by {p.by} and paid by them, not by this site, which takes no cut. {p.claim}: <a href={p.url} target="_blank" rel="noreferrer">details</a>.</p>;
}

/** The automatic checks of the Lean statement (lib/auditstatic.ts), for whoever reviews it: hints, never a verdict. */
function StaticChecks({ lean }: { lean: string }) {
  const checks = staticChecks(lean);
  if (checks.length === 0) return null;
  const top = checks.filter((c) => c.severity !== "low").length;
  return (
    <details style={{ margin: "0 0 8px", fontSize: ".9rem" }} open={checks.some((c) => c.severity === "high")}>
      <summary {...tx(checks.length === 1
        ? top ? "Automatic checks of the Lean statement: {n} point to look at ({top} worth a close look)" : "Automatic checks of the Lean statement: {n} point to look at"
        : top ? "Automatic checks of the Lean statement: {n} points to look at ({top} worth a close look)" : "Automatic checks of the Lean statement: {n} points to look at", { n: checks.length, ...(top ? { top } : {}) })} />
      <ul style={{ margin: "6px 0 4px" }}>
        {checks.map((c, i) => (
          <li key={`${c.id}-${i}`} {...own()}>
            <b>{c.severity}</b>: {c.message}{c.excerpt ? <> <code>{c.excerpt}</code></> : null}
          </li>
        ))}
      </ul>
      <p style={{ margin: 0, color: "var(--muted)", fontSize: ".85rem" }} {...tx("Computed from the text alone. They are not a review and say nothing about prior art; a statement with no hint can still be wrong.")} />
    </details>
  );
}
