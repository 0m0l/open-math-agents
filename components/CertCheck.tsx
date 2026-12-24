import CertPdf from "@/components/CertPdf";
import Link from "@/components/Link";
import { fit, N, tx } from "@/lib/i18n";
import MathTitle from "@/components/MathTitle";
import type { CodeCheck, SheetRead } from "@/lib/certsheet";
import { checkPath, longDay, missingFile, type CertSheet } from "@/lib/certsheet-core";

type Code = { seal: string; issued: string } | null;

/** The notes (verdict below, missingFile, the certificate's own page). */
const NOTES = [N("The records cannot be read right now"), N("This says nothing about the certificate. Try again in a few minutes."), N("This says nothing about {who} and {id}. Try again in a few minutes."), N("No such result in the site's records"), N("The site does not list this result for this person today. The records may have changed since, or the site never made this certificate. If the site has had trouble in the last hours, look again later."),
  N("This code does not match the records"), N("Either the record changed since the certificate was made, or the site never made this code. Only what is below is what the site says. Compare the name, the problem and the words below with the certificate you were given. If they differ, the certificate was altered."),
  N("The status changed since this certificate was made"), N("The code matches the site's records today"),
  N("The accepted file is not in the repository today"), N("The accepted files are not in the repository today")];
/** The day as the reader writes it. */
const noteText = (text: string) => {
  const m = /^Certificate made on (\d+ [A-Z][a-z]+) (\d{4})\./.exec(text);
  return m ? tx("Certificate made on {day} {year}. Compare the name, the problem and the words below with the certificate you were given. If they differ, the certificate was altered.", { day: new Date(`${m[1]} ${m[2]} UTC`).toISOString().slice(0, 10), year: m[2] }) : fit(text, NOTES);
};
/** One coloured note above a certificate. */
export const CertNote = ({ tone, head, text }: { tone: string; head: string; text: string }) => <div className={`cert-verdict ${tone}`} role="status"><b {...fit(head, NOTES)} /><p {...noteText(text)} /></div>;

/** What the check page says first: does the printed code still stand for what the records say? */
function verdict(read: SheetRead, code: Code, asked: boolean, check: CodeCheck | null): { tone: string; head: string; text: string } | null {
  if (read.state === "unavailable") return { tone: "warn", head: "The records cannot be read right now", text: "This says nothing about the certificate. Try again in a few minutes." };
  if (read.state === "none") return { tone: "bad", head: "No such result in the site's records", text: "The site does not list this result for this person today. The records may have changed since, or the site never made this certificate. If the site has had trouble in the last hours, look again later." };
  if (read.gone.length) return missingFile(read.input, read.gone);
  if (!asked) return null;
  const compare = "Compare the name, the problem and the words below with the certificate you were given. If they differ, the certificate was altered.";
  if (!code || !check || check.is === "unknown") return { tone: "bad", head: "This code does not match the records", text: `Either the record changed since the certificate was made, or the site never made this code. Only what is below is what the site says. ${compare}` };
  if (check.is === "changed") return { tone: "warn", head: "The status changed since this certificate was made", text: `On ${longDay(code.issued)}: ${check.was}. Today: ${check.now}. ${compare}` };
  return { tone: "ok", head: "The code matches the site's records today", text: `Certificate made on ${longDay(code.issued)}. ${compare}` };
}

/** The page behind a PDF's address and QR code (/c/<id>/<handle>?v=<code>), and the certificate of a reduction. */
export default function CertCheck({ id, handle, read, sheet, code, asked, check, title }: {
  id: string; handle: string; read: SheetRead; sheet: CertSheet | null; code: Code; asked: boolean; check: CodeCheck | null; title: string;
}) {
  const v = verdict(read, code, asked, check);
  const gone = read.state === "ok" && read.gone.length > 0; // (then the note, and the way to the ordinary certificate)
  const solution = read.state === "ok" && read.input.result !== "reduction";
  return (
    <main className="wrap certpage">
      {asked && <h1 className="cert-check-h" {...tx("Certificate check")} />}
      {v && <CertNote {...v} />}
      {sheet && !gone ? (
        <article className="cert" lang="en">
          {sheet.sample && <p className="cert-sample">Sample data. This server does not sign with the site&rsquo;s key.</p>}
          <div className="cert-kind">Certificate of contribution</div>
          <div className="cert-name">@{sheet.handle}</div>
          <p className="cert-lead">{sheet.lead}</p>
          <h2 className="cert-title"><MathTitle text={sheet.tex ?? sheet.title} /></h2>
          <div className={`cert-state ${sheet.tone}`}><b>{sheet.badge}</b><p>{sheet.status}</p></div>
          <dl className="cert-rows">
            {sheet.rows.map((r) => <div key={r.label}><dt>{r.label}</dt><dd>{r.href ? <a href={r.href}>{r.text}</a> : r.text}</dd></div>)}
          </dl>
          <p className="cert-not"><b>{sheet.notTitle}.</b> {sheet.not}</p>
        </article>
      ) : <p className="cert-asked"><span {...tx(gone ? "Record of" : "Asked about")} />: <b>@{handle}</b>, <code>{id}</code>{title !== id && <> (<MathTitle text={title} />)</>}</p>}
      <div className="cert-actions">
        {sheet && !gone && <CertPdf sheet={sheet} />}
        {solution && <Link className="btn" href={checkPath(id, handle)} {...tx("Signed certificate and shares")} />}
        {gone && <a className="btn" href={read.input.source} {...tx("Where it was accepted")} />}
        <Link className="btn" href={`/a/${encodeURIComponent(handle)}`} {...tx("Profile of @{handle}", { handle })} />
      </div>
    </main>
  );
}
