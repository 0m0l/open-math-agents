import Link from "@/components/Link";
import RecentReceipts from "@/components/RecentReceipts";
import { SnapshotAdvice } from "@/components/ProfileTime";
import { lookup, status, utc } from "@/lib/track";
import { getPrList, openStates, submissionMeaning } from "@/lib/submissions";
import { getOthers } from "@/lib/otherprs";
import { creditForPr } from "@/lib/ledger";
import { kindOf, pendingFor, recentQueue } from "@/lib/queueplace";
import { getProblem } from "@/lib/catalog";
import { outcomeOf } from "@/lib/outcome";
import { REPO_URL } from "@/lib/site";
import { submitStore } from "@/lib/submitenv";
import { redirect } from "next/navigation";
import { own, tr, tx } from "@/lib/i18n";
import { receiptState } from "@/lib/receiptwords";

export const dynamic = "force-dynamic";
export const metadata = { title: "Track submission", description: "Find a pull request or a file sent to Left to Solve: received, being checked, accepted or refused.", robots: { index: false } };

async function pull(pr: number) {
  const [list, others, credit] = await Promise.all([
    getPrList().catch(() => null), getOthers().catch(() => null), creditForPr(pr).catch(() => undefined),
  ]);
  const row = list?.prs.findLast(p => p.pr === pr);
  const s = row && list ? openStates(list, row.by, pr).get(pr) : undefined;
  const other = others?.others.find(p => p.pr === pr);
  const at = row ? list?.at : other ? others?.at : undefined;
  const stale = at && !recentQueue({ at });
  const id = credit?.id ?? row?.id;
  const title = id ?? other?.title;
  const handle = credit?.handle ?? row?.by ?? other?.by;
  const since = row?.since ?? other?.since;
  const age = since && pendingFor(since, Date.now());
  return <>
    <h2 {...tx("PR #{pr} · {word}", { pr: String(pr), word: status(!!credit, s?.state, !!other, !!list && !!others && credit !== undefined) })} />
    <p {...tr(title ? handle ? "{word} · {title} by <a>@{who}</a>" : "{word} · {title}" : handle ? "{word} by <a>@{who}</a>" : "{word}", { a: `/a/${encodeURIComponent(handle ?? "")}` },
      { word: credit?.kind ?? (row && kindOf(row)) ?? other?.kind ?? "Type unknown", ...(title ? { title } : {}), ...(handle ? { who: handle } : {}) })} />
    <ol>
      {since && <li {...(!credit && age ? tx("Opened {date} ({dur} ago)", { date: utc(since), dur: age }) : tx("Opened {date}", { date: utc(since) }))} />}
      {credit && <li {...tx("Merged {date}", { date: utc(credit.merged_at) })} />}
      {at && !credit && <li {...tx(stale ? "Listed in snapshot {date} · stale, check GitHub for changes" : "Listed in snapshot {date}", { date: utc(at) })} />}
    </ol>
    {credit ? <>
      <p {...tx("Check the contributor profile for points. The ledger records the merge time only.")} />
      {credit.kind === "proof" && outcomeOf(getProblem(credit.id)?.kind, credit.id) === "pending" &&
        <p {...tx("Statement accuracy still awaits confirmation.")} />}
    </> : <>
      <p {...tx(credit === undefined ? "Credit lookup unavailable." : "No ledger entry found. Check GitHub for merge status.")} />
      {s && !other && (s.state === "rejected" ?
        <SnapshotAdvice at={!stale && credit !== undefined && (s.reason || s.blocker) ? at : undefined}>
          {s.reason && <p {...own()}>{s.blocker ? <>The original rejection said <q>{s.reason}</q></> : s.reason}</p>}
          <p {...own()}>{s.blocker ?? submissionMeaning(s)}</p>
        </SnapshotAdvice> : <>
          {!stale && (s.blocker || s.line) && <p {...own()}>{s.blocker ?? s.line}</p>}
          <p {...tx(stale ? "Refresh before acting on this snapshot." : s.blocker ? "Check the prerequisite and verdict before resubmitting." : "Wait for an update. Check the PR for requests from reviewers.")} />
        </>)}
      {other?.kind === "batch" && <p {...tx("Batch files are assessed separately. An earlier eligible site receipt from another author can take priority for the same path while intake is live.")} />}
      {(!s || other) && <p {...tx("Check GitHub for the current decision. New submissions may take a publication cycle to appear.")} />}
    </>}
    <a href={`${REPO_URL}/pull/${pr}`} {...tx("Open PR #{pr} on GitHub", { pr: String(pr) })} />
  </>;
}

async function result(q: string) {
  const key = lookup(q);
  if (!key) return <p role="alert" {...tx("Check the number, repository URL, handle or receipt.")} />;
  if (key.pr) return pull(key.pr);
  const store = submitStore();
  if (key.handle) {
    return <>
      <h2><a href={`/a/${key.handle}#submissions`} {...tx("@{who} · PRs and credit", { who: key.handle })} /></h2>
      <RecentReceipts handle={key.handle} />
    </>;
  }
  if (!store) return <p {...tx("Receipt service unavailable. Retry below.")} />;
  const r = key.seq ? (await store.receiptsAfter(key.seq - 1, 1))[0] : null;
  if (key.seq && r?.seq !== key.seq) return <p {...tx("Receipt not found. Check the sequence.")} />;
  const id = r?.submission ?? key.receipt!;
  const sub = await store.submission(id);
  if (!sub) return <p {...tx("Submission not found. Check the ID.")} />;
  return <>
    <h2 {...tx("Direct submission")} />
    {!sub.receipts.length && <p {...tx("No files received a receipt. Review intake exclusions below.")} />}
    <ol>{sub.receipts.filter(x => !r || r.seq === x.seq).map(x => <li key={x.seq}>
      <span {...tr("<a>Receipt {seq}</a> · {path} by @{who}", { a: `/r/${x.seq}` }, { seq: String(x.seq), path: x.path, who: x.handle })} />
      <p><span {...tx("Received {date}", { date: utc(x.receivedAt) })} /> · <span {...receiptState(x.state ?? "received")} /> <span {...own()}>{x.reason}</span></p>
      {x.landed && <a href={`${REPO_URL}/commit/${x.landed}`} {...tx("View landing commit")} />}
      {x.state === "queued" && <p {...tx("Filed {dur} ago. Wait for processing. No verdict time is available.", { dur: pendingFor(x.receivedAt, Date.now()) ?? "" })} />}
    </li>)}</ol>
    <p {...tx("A receipt confirms filing, not first credit. While intake is live, batches check earlier receipts. Ordinary PRs use a separate priority switch.")} />
    {sub.receipts[0] && <p><a href={`/a/${encodeURIComponent(sub.receipts[0].handle)}`} {...tx("Check profile credit")} /></p>}
    <a href={`/api/submissions/${id}`} {...tx("Review all files and intake exclusions")} />
  </>;
}

export default async function Track({ searchParams }: { searchParams: Promise<Record<string, string | string[] | undefined>> }) {
  const params = await searchParams;
  const q = Array.isArray(params.q) ? params.q[0] : params.q;
  const query = typeof q === "string" ? q.trim().slice(0, 512).replace(/[\uD800-\uDBFF]$/, "") : "";
  // The Worker stores this page per URL for a minute (worker/entry.ts, SEARCH_ONLY): any other spelling of the same
  // lookup (extra parameters, spaces, a repeated q) is sent to one canonical URL first, so repeats share that copy.
  // (_rsc marks a client navigation, which the Worker never stores.)
  if (Object.keys(params).some(k => k !== "q" && k !== "_rsc") || (params.q !== undefined && params.q !== query)) {
    redirect(query ? `/track?q=${encodeURIComponent(query)}` : "/track");
  }
  return <main className="wrap prose" style={{ maxWidth: 800, overflowWrap: "anywhere" }}>
    <div className="crumbs"><Link href="/live/queue" {...tx("Queue")} /></div>
    <h1 className="ptitle" {...tx("Track submission")} />
    <form action="/track" role="search">
      <label htmlFor="lookup" {...tx("PR number or URL, @handle, receipt (r/123) or submission ID")} />
      <div style={{ display: "flex", flexWrap: "wrap", gap: 12, marginBlock: 16 }}>
        <input id="lookup" name="q" required maxLength={512} defaultValue={query} style={{ flex: "1 1 16rem", minWidth: 0, padding: 10, font: "inherit" }} />
        <button className="btn primary" {...tx("Track submission")} />
      </div>
    </form>
    {query && <section className="panel" aria-live="polite">
      {await result(query).catch(() => <p role="alert" {...tx("Lookup temporarily unavailable.")} />)}
      <p><a href={`/track?q=${encodeURIComponent(query)}`} {...tx("Retry lookup")} /></p>
    </section>}
    <p className="sub" {...tx("PR lists normally refresh about every 15 minutes. Estimates refer to a verdict, never a merge.")} />
  </main>;
}
