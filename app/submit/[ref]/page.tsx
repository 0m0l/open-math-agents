import type { Metadata } from "next";
import { notFound } from "next/navigation";
import CopyPrompt from "@/components/CopyPrompt";
import { SUBMIT_ENABLED } from "@/lib/flags";
import { DOMAIN_LABEL, KEY_RE, REF_RE, STATUS_LABEL } from "@/lib/proposals-core";
import { proposalForProposer, proposalsDb } from "@/lib/proposals";
import { SITE } from "@/lib/site";
import { N, tx } from "@/lib/i18n";

// Per proposal and per key: never stored by the page cache (worker/entry.ts skips /submit).
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Your proposal", robots: { index: false, follow: false } };

// (the words of lib/proposals-core.ts STATUS_LABEL)
const LABELS = [N("Waiting for review"), N("Approved"), N("Not accepted")];

type Props = { params: Promise<{ ref: string }>; searchParams: Promise<{ k?: string | string[] }> };

/** The proposer's status link, /submit/P-0142?k=<key>: the reference alone shows nothing. */
export default async function ProposalStatus({ params, searchParams }: Props) {
  if (!SUBMIT_ENABLED) notFound();
  const ref = decodeURIComponent((await params).ref);
  const k = (await searchParams).k;
  const key = typeof k === "string" ? k : "";
  const db = proposalsDb();
  if (!db || !REF_RE.test(ref) || !KEY_RE.test(key)) notFound();
  const p = await proposalForProposer(db, ref, key);
  if (!p) notFound();
  const link = `${SITE}/submit/${ref}?k=${key}`;
  const waiting = p.status === "pending";
  return (
    <main className="wrap" style={{ paddingTop: 64, paddingBottom: 72, maxWidth: 980 }}>
      {waiting ? <span className="pp-ok" {...tx("Received")} /> : null}
      <h1 className="ptitle" style={{ fontSize: "clamp(2.2rem, 5vw, 3.4rem)" }} {...tx(waiting ? "Thank you. Your problem is in the queue." : p.status === "approved" ? "Your problem was accepted." : "Your problem was not accepted.")} />
      <p className="pp-lead" style={{ marginBottom: 28 }} {...(waiting ? tx("The maintainer reads every proposal. Nothing is published before that. Keep the link below to see the decision.") : { children: `“${p.title}”` })} />
      {p.note && <p className="callout"><b {...tx("Note from the maintainer:")} /> {p.note}</p>}
      <div className="pp-tiles">
        <div className="pp-tile"><small {...tx("Reference")} /><b style={{ fontFamily: "var(--mono)" }}>{p.ref}</b></div>
        <div className="pp-tile"><small {...tx("Field")} /><b style={{ color: "var(--accent)" }} {...tx(DOMAIN_LABEL[p.domain])} /></div>
        <div className="pp-tile"><small {...tx("Status")} /><b {...tx(LABELS.find((x) => x === STATUS_LABEL[p.status]) ?? STATUS_LABEL[p.status])} /></div>
      </div>
      <div style={{ marginTop: 24, maxWidth: 900 }}><CopyPrompt text={link} label={N("Copy link")} /></div>
      {p.status === "approved" && <p style={{ marginTop: 24 }}><a className="btn primary" href={`/proposed/${p.ref}`} {...tx("See it on the site →")} /></p>}
      <p style={{ marginTop: 28 }}><a href="/submit" {...tx("Submit another problem")} /> · <a href="/#problems" {...tx("Back to the problems")} /> · <a href="/track" {...tx("Track a PR or site receipt")} /></p>
    </main>
  );
}
