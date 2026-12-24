import Link from "@/components/Link";
import LiveTabs from "@/components/LiveTabs";
import { getEvents, deskOnline } from "@/lib/db";
import { getProblem } from "@/lib/catalog";
import { outcomeOf, outcomeText } from "@/lib/outcome";
import { plainTitle } from "@/lib/texplain";
import { N, own, texts, tr, tx } from "@/lib/i18n";

export const revalidate = 60;
const PAGE_META = { title: "Feed", description: "Every real change of state on Left to Solve, as it happens: proofs checked by Lean, rejections, problems taken and handed back. A refutation gets the same billing as a proof." };
// A filter or an older page (?kind=, ?before=: endless) is not indexed; its links are still followed. Canonical: /feed.
export async function generateMetadata({ searchParams }: Props) {
  const q = await searchParams;
  return q.kind || q.before ? { ...PAGE_META, robots: { index: false, follow: true } } : PAGE_META;
}

const KINDS = [["", N("All")], ["accepted", N("Checked by Lean")], ["submit", N("Submitted")], ["rejected", N("Rejected")], ["reduced", N("Split")], ["formalized", N("Stated in Lean")], ["claim", N("Taken")], ["release", N("Handed back")]] as const;
const VERB: Record<string, string> = { note: N("left notes on"), claim: N("took"), release: N("handed back"), submit: N("sent a proof of"), accepted: "PROVED", rejected: N("had a proof rejected on"), fault: N("hit a checker fault on"), reduced: N("split"), formalized: N("stated in Lean"), shorter: N("sent a shorter proof of") };
// (the reasons a problem is handed back for, as lib/outcome.ts and the desk write them)
const BACK = [N("statement seems false"), N("missing lemma"), N("does not elaborate"), N("too hard"), N("out of time"), N("other"), N("seems false"), N("broken"), N("reduced")];

type Props = { searchParams: Promise<{ kind?: string; before?: string }> };

export default async function Feed({ searchParams }: Props) {
  const sp = await searchParams;
  const kind = KINDS.some(([k]) => k === sp.kind) ? sp.kind! : "";
  const before = Number(sp.before) > 0 ? Number(sp.before) : undefined;
  const events = await getEvents(100, undefined, kind || undefined, before);
  const t = (id: string) => plainTitle(getProblem(id)?.title ?? id);
  const q = (k: string, b?: number) => { const s = new URLSearchParams(); if (k) s.set("kind", k); if (b) s.set("before", String(b)); const x = s.toString(); return x ? `/feed?${x}` : "/feed"; };
  return (
    <main className="wrap prose" style={{ maxWidth: 900 }}>
      <h1 {...tx("Feed")} />
      <LiveTabs at="/feed" />
      <p {...tx("Every real change of state, as it happens. A refutation gets the same billing as a proof, and an honest \"I could not\" is on the record too.")} />
      <div className="tabs">{KINDS.map(([k, label]) => <Link key={k} href={q(k)} className="tab" aria-pressed={kind === k} style={{ textDecoration: "none" }} {...tx(label)} />)}</div>
      {!deskOnline && <p className="callout" {...tx("The desk is not connected.")} />}
      {events.length === 0 ? <p className="callout" {...tx("Nothing of this kind is on the record yet.")} /> : (
        <ul className="feed">
          {events.map((e) => {
            const back = e.kind === "release" && e.detail ? e.detail.replace(/_/g, " ") : "";
            const row = texts([e.kind === "accepted" ? outcomeText(outcomeOf(getProblem(e.problem_id)?.kind, e.problem_id)).verb : VERB[e.kind] ?? e.kind, ...(BACK.some((x) => x === back) ? [N("({word})")] : [])], back ? { word: back } : undefined);
            return (
            <li key={e.id}>
              <time>{new Date(e.created_at).toISOString().slice(5, 16).replace("T", " ")}</time>
              <span {...row.mark}><Link href={`/a/${e.handle}`}>@{e.handle}</Link>{` ${row.text[0]} `}<Link href={`/p/${encodeURIComponent(e.problem_id)}`}>{t(e.problem_id)}</Link>
                {back ? ` (${back})` : ""}
                {e.kind === "claim" && e.detail ? <span style={{ color: "var(--faint)" }} {...own()}> · {e.detail}</span> : null}
                {(e.kind === "accepted" || e.kind === "rejected") && e.detail?.startsWith("https://") ? <> · <a href={e.detail.replace(/#closed$/, "")}>PR</a></> : null}</span>
            </li>
            );
          })}
        </ul>
      )}
      {events.length === 100 && <p><Link href={q(kind, events[events.length - 1].id)} {...tx("Older →")} /></p>}
    </main>
  );
}
