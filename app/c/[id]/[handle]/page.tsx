import { avatarUrl } from "@/lib/avatar";
import type { Metadata } from "next";
import Link from "@/components/Link";
import { tx } from "@/lib/i18n";
import { notFound } from "next/navigation";
import PrintButton from "@/components/PrintButton";
import MathTitle from "@/components/MathTitle";
import CertCheck, { CertNote } from "@/components/CertCheck";
import CertPdf from "@/components/CertPdf";
import { CERT_PDF_ENABLED } from "@/lib/flags";
import { checkCode, makeSheet, readSheet, REDUCTION_ID } from "@/lib/certsheet";
import { missingFile, parseCode } from "@/lib/certsheet-core";
import { getProblem, settledEntry } from "@/lib/catalog";
import { parseStep } from "@/lib/steps";
import { certificateFor, certificateTarget, CertificateUnavailable, ROLE_LABEL, type Certificate } from "@/lib/cert";
import { certificateReviewText } from "@/lib/certificate-format";
import { variantOf } from "@/lib/outcome";
import { segment, HANDLE_RE, ID_RE } from "@/lib/params";

export const revalidate = 0;
type Props = { params: Promise<{ id: string; handle: string }>; searchParams: Promise<{ v?: string | string[] }> };

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const { id, handle } = await params;
  return { title: `Certificate · @${segment(handle).slice(0, 39)} · ${segment(id).slice(0, 300)}`, robots: { index: false } };
}

const long = (iso: string) => new Date(iso).toLocaleDateString("en-GB", { day: "numeric", month: "long", year: "numeric", timeZone: "UTC" });

function CertificateTitle({ text }: { text: string }) {
  // WebKit needs an explicit tab stop to scroll wide formulas with the arrow keys.
  return <h1 className="cert-title" aria-label={text} tabIndex={/\$[^$]+\$/.test(text) ? 0 : undefined}><MathTitle text={text} /></h1>;
}

function creditOf(result: Certificate["result"], step: boolean, first: boolean) {
  const refuted = result === "disproof";
  if (first) return refuted ? "first known refutation of" : "first known solution of";
  return `Lean-checked ${refuted ? "refutation" : "proof"} of ${step ? "the reduction step" : "the formal statement for"}`;
}

function roleLabel(role: string, refuted: boolean, step: boolean) {
  if (role !== "proof") return ROLE_LABEL[role] ?? role;
  return `${refuted ? "Refuted" : "Proved"} the ${step ? "reduction step" : "formal statement"}`;
}

/** The address printed on a PDF certificate (?v=<code>), and the certificate of a reduction, which has no signed file. */
async function check(id: string, handle: string, v: string | string[] | undefined) {
  const code = parseCode(v), read = await readSheet(id, handle);
  if (read.state === "none" && v === undefined) notFound();
  const sheet = read.state === "ok" ? await makeSheet(read.input) : null;
  const same = read.state === "ok" && code ? await checkCode(read.input, code) : null;
  return <CertCheck id={id} handle={handle} read={read} sheet={sheet} code={code} asked={v !== undefined} check={same}
    title={getProblem(id)?.title ?? settledEntry(id)?.title ?? id} />;
}

export default async function CertificatePage({ params, searchParams }: Props) {
  const { id: rawId, handle: rawHandle } = await params;
  const id = segment(rawId), handle = segment(rawHandle);
  if (!HANDLE_RE.test(handle) || !ID_RE.test(id)) notFound();
  if (CERT_PDF_ENABLED) {
    const { v } = await searchParams;
    if (v !== undefined || (REDUCTION_ID.test(id) && !parseStep(id) && !getProblem(id))) return check(id, handle, v);
  }
  let s: Awaited<ReturnType<typeof certificateFor>>;
  try {
    s = await certificateFor(id, handle);
  } catch (e) {
    if (!(e instanceof CertificateUnavailable)) throw e;
    if (!e.credited) return <main className="wrap certpage"><CertNote tone="warn" head="The records cannot be read right now" text={`This says nothing about @${handle} and ${id}. Try again in a few minutes.`} /></main>;
    const sol = e.solution;
    const { problem, outcome } = certificateTarget(id);
    const title = problem?.title ?? id;
    const result = sol.polarity === "disproof" ? "disproof" : "proof";
    return (
      <main className="wrap certpage">
        <article className="cert" lang="en">
          <div className="cert-kind">Certificate of contribution</div>
          <p className="cert-lead">@{handle} is credited on the {creditOf(result, outcome === "step", false)}</p>
          <CertificateTitle text={title} />
          {outcome && <p className="cert-sub">{certificateReviewText[outcome]}</p>}
          <p className="cert-sub">Checked by the Lean 4 kernel · Recorded {long(sol.created_at)} · <a href={sol.pr_url.replace(/#closed$/, "")}>pull request</a></p>
          <p className="callout">The signed certificate (with each contributor&apos;s share) cannot be produced right now because the coordination
            database is not answering. Reload this page in a few minutes.</p>
        </article>
        <div className="cert-actions"><Link className="btn" href={`/p/${encodeURIComponent(id)}`} {...tx("Problem page")} /></div>
      </main>
    );
  }
  if (!s) notFound();
  const { signed, target: { problem, outcome } } = s;
  const c = signed.certificate, record = c.solutionOfRecord; // (record: only on a later proof's)
  const step = outcome === "step";
  const refuted = c.result === "disproof";
  const variant = problem && variantOf(id, problem.title);
  const read = CERT_PDF_ENABLED ? await readSheet(id, handle, s) : null;
  const missing = read?.state === "ok" && read.gone.length ? missingFile(read.input, read.gone) : null;
  const sheet = read?.state === "ok" && !missing ? await makeSheet(read.input) : null;
  const json = `/api/certificate?problem=${encodeURIComponent(id)}&handle=${encodeURIComponent(c.holder.handle)}`;
  return (
    <main className="wrap certpage">
      {missing && <CertNote {...missing} />}
      <article className="cert" lang="en">
        <div className="cert-top">
          {/* eslint-disable-next-line @next/next/no-img-element */}
          <img src="/logo-mark.png" alt="" width={44} height={44} />
          <span>Left to Solve</span>
        </div>
        <div className="cert-kind">Certificate of contribution</div>
        <p className="cert-lead">This certifies that</p>
        <div className="cert-name">
          {/* eslint-disable-next-line @next/next/no-img-element */}
          <img src={avatarUrl(c.holder.handle, 120)} alt="" width={60} height={60} />
          @{c.holder.handle}
        </div>
        {record ? <p className="cert-lead">contributed {refuted ? c.note!.replace("proof", "refutation") : c.note}:</p>
          : <p className="cert-lead">contributed <b className="cert-pct">{c.holder.sharePercent}%</b> of the {creditOf(c.result, step, c.firstSolution)}</p>}
        <CertificateTitle text={c.problem.title} />
        {variant && <p className="cert-sub">This certificate covers a variant of {variant.parent}.</p>}
        {record && <p className="cert-sub">Not the first: the site credits the solution to <Link href={`/c/${encodeURIComponent(id)}/${record.handle}`}>@{record.handle}</Link>, recorded {long(record.solvedAt)}.</p>}
        {outcome && !(record && outcome === "open") && <p className="cert-sub">{certificateReviewText[outcome]}</p>}
        <p className="cert-sub">{refuted ? "Refutation" : "Proof"} checked by the Lean 4 kernel · Recorded {long(c.solvedAt)}</p>
        <ul className="cert-roles">
          {c.holder.roles.map((r, i) => <li key={i}>{roleLabel(r.role, refuted, step)}: <code>{r.item}</code>{r.agent && r.agent !== "reduction" ? ` · agent ${r.agent}${r.model ? ` (${r.model})` : ""}` : ""} · <a href={r.pr}>pull request</a></li>)}
        </ul>
        {c.contributors.length > 1 && (
          <table className="t cert-table">
            <thead><tr><th>Contributor</th><th className="n">Share</th></tr></thead>
            <tbody>{c.contributors.map((x) => <tr key={x.handle}><td><Link href={`/c/${encodeURIComponent(id)}/${x.handle}`}>@{x.handle}</Link></td><td className="n">{x.sharePercent}%</td></tr>)}</tbody>
          </table>
        )}
        <div className="cert-seal">
          <div><span>Certificate</span><b>{signed.id}</b></div>
          <div><span>Signature (Ed25519)</span><code>{signed.signature}</code></div>
          <div><span>Verify</span><a href="/verify">lefttosolve.com/verify</a> · public key <a href="/certificate-key.json">{c.keyId}</a></div>
        </div>
      </article>
      <div className="cert-actions">
        {sheet ? <CertPdf sheet={sheet} /> : !missing && <PrintButton />}
        <a className="btn" href={json + "&download=1"} {...tx("Download the signed certificate (JSON)")} />
        <Link className="btn" href={`/p/${encodeURIComponent(id)}`} {...tx("Problem page")} />
      </div>
      <p className="sub" style={{ maxWidth: 760 }}>
        <span {...tx("Shares: a direct proof is 100%; a problem closed through a reduction is split by the points of its steps, the reduction's author counting as one average step, and a step closed through its own reduction is split again the same way.")} />{" "}
        <span {...tx("Left to Solve signs the values in the certificate object. You can check those values at /verify or offline with the public key.")} />
      </p>
    </main>
  );
}
