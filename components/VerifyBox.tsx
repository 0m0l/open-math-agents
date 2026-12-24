"use client";
import { useRef, useState } from "react";
import type { Certificate } from "@/lib/cert";
import { certificateReviewText, isCertificateV1, type CertificateReview } from "@/lib/certificate-format";
import { REPO_URL } from "@/lib/site";
import { parseStep } from "@/lib/steps";
import { N, tas, texts, tr, trs, tx } from "@/lib/i18n";

type Verified = { id: string; certificate: Partial<Certificate>; review: CertificateReview | null };
type Check = { state: "checking" } | { state: "error"; message: string } | ({ state: "valid" } & Verified);
const malformed: Check = { state: "error", message: N("This file needs a certificate object and signature in JSON.") };
const unavailable: Check = { state: "error", message: N("The signature check is temporarily unavailable. Try again.") };

// (the words of lib/certificate-format.ts)
const REVIEW = [N("The project’s review confirms a new result for this target."), N("Statement fidelity and novelty review is pending."), N("This result was already settled in the literature."),
  N("The project’s review flagged this result."), N("This is a warm-up exercise."), N("This is a step of a reduction.")];

function VerifiedCertificate({ id, certificate, review }: Verified) {
  const supported = isCertificateV1(certificate);
  const holder = certificate.holder;
  const pull = REPO_URL + "/pull/";
  const contributions = new Set<number>();
  for (const role of Array.isArray(holder?.roles) ? holder.roles : []) {
    if (typeof role?.pr !== "string" || !role.pr.startsWith(pull)) continue;
    const number = Number(role.pr.slice(pull.length));
    if (Number.isSafeInteger(number) && number > 0 && role.pr === pull + number) contributions.add(number);
  }
  const reviewPr = review?.reviewPr;
  const hasReviewPr = typeof reviewPr === "number" && Number.isSafeInteger(reviewPr) && reviewPr > 0;
  const title = certificate.problem?.title;
  const target = certificate.problem?.id;
  const step = typeof target === "string" && parseStep(target) !== null;
  const work = certificate.result === "disproof" ? "refutation" : certificate.result === "proof" ? "proof" : null;
  const claim = work === "proof" ? N("This file claims a first known solution for this target.") : work === "refutation" ? N("This file claims a first known refutation for this target.") : N("This file claims a first known result for this target.");
  const outcome = review?.outcome;
  const standing = texts([outcome ? REVIEW.find((x) => x === certificateReviewText[outcome]) ?? certificateReviewText[outcome] : review ? "The problem is listed as settled. Current review is unavailable." : "Current review is unavailable."]);
  const hasCredit = typeof holder?.handle === "string" && typeof holder.sharePercent === "number" &&
    Number.isFinite(holder.sharePercent) && typeof title === "string";
  return (
    <div>
      <p className="verify-ok" {...tx("Signature valid. Certificate {id}.", { id })} />
      {!supported ? <p {...tx("This file uses an unsupported certificate format.")} /> : (
        <>
          {hasCredit && <p {...tx(!work ? "@{who} contributed {share}% to the Lean work for “{title}”."
            : work === "proof" ? step ? "@{who} contributed {share}% to the Lean-checked proof of the reduction step “{title}”." : "@{who} contributed {share}% to the Lean-checked proof of the formal statement for “{title}”."
              : step ? "@{who} contributed {share}% to the Lean-checked refutation of the reduction step “{title}”." : "@{who} contributed {share}% to the Lean-checked refutation of the formal statement for “{title}”.",
          { who: holder.handle!, share: String(holder.sharePercent), title: title! })} />}
          {contributions.size > 0 && <p {...texts(["Signed contribution references"]).mark}>Signed contribution references{Array.from(contributions, n =>
            <span key={n}> <a href={pull + n}>PR #{n}</a></span>)}.</p>}
          <p {...standing.mark}>{standing.text[0]}{review && <> <a href={review.resultPath} {...tx("View result")} /></>}</p>
          {hasReviewPr && <p {...tr("Current review references <a>PR #{pr}</a>. This reference can change and is outside the signed certificate.", { a: { href: pull + reviewPr, here: true } }, { pr: String(reviewPr) })} />}
          {(contributions.size > 0 || hasReviewPr) && <p {...tx("A PR link alone does not identify the exact revision reviewed.")} />}
          {certificate.firstSolution === true && <p {...trs([[claim], outcome && outcome !== "open" ? ["The project’s current review status does not support this claim."] : null])} />}
          {certificate.firstSolution === false && <p {...tx("This file makes no first-result claim.")} />}
        </>
      )}
    </div>
  );
}

export default function VerifyBox() {
  const [text, setText] = useState("");
  const [result, setResult] = useState<Check | null>(null);
  const fileInput = useRef<HTMLInputElement>(null);
  const revision = useRef(0);

  function replaceText(value: string) {
    revision.current++;
    setText(value);
    setResult(null);
  }

  async function check() {
    const request = ++revision.current;
    const finish = (next: Check) => {
      if (request === revision.current) setResult(next);
    };
    let payload: { certificate?: Partial<Certificate>; signature?: string } | null;
    try {
      payload = JSON.parse(text);
    } catch {
      finish(malformed);
      return;
    }
    if (!payload?.certificate || typeof payload.signature !== "string") {
      finish(malformed);
      return;
    }
    setResult({ state: "checking" });
    try {
      const { certificate, signature } = payload;
      const response = await fetch("/api/verify", {
        method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ certificate, signature }),
      });
      if (!response.ok) {
        finish(response.status === 400 ? malformed : unavailable);
        return;
      }
      const answer = await response.json();
      if (answer.valid === true && typeof answer.id === "string") {
        finish({ state: "valid", id: answer.id, certificate, review: answer.currentReview ?? null });
      } else if (answer.valid === false) {
        finish({ state: "error", message: N("Signature invalid. The signed values or signature do not match the published key.") });
      } else {
        finish(unavailable);
      }
    } catch {
      finish(unavailable);
    }
  }

  return (
    <div>
      <textarea className="input" rows={10} {...tas({ "aria-label": N("Signed certificate JSON"), placeholder: N("Paste the content of the certificate file (JSON) here") })} value={text} onChange={(e) => replaceText(e.target.value)} style={{ fontFamily: "var(--mono)", fontSize: ".85rem" }} />
      <div style={{ display: "flex", gap: 12, alignItems: "center", marginTop: 10, flexWrap: "wrap" }}>
        <button type="button" className="btn primary" onClick={check} disabled={!text.trim() || result?.state === "checking"} {...tx("Verify")} />
        <button type="button" className="btn" onClick={() => fileInput.current?.click()} {...tx("Open a file")} />
        <input ref={fileInput} type="file" accept="application/json,.json" hidden onChange={async (e) => {
          const file = e.target.files?.[0];
          if (!file) return;
          e.target.value = "";
          replaceText("");
          const request = revision.current;
          try {
            const value = await file.text();
            if (request === revision.current) replaceText(value);
          } catch {
            if (request === revision.current) setResult(malformed);
          }
        }} />
      </div>
      <div aria-live="polite">
        {result?.state === "checking" && <p {...tx("Checking signature…")} />}
        {result?.state === "error" && <p className="verify-bad" {...tx(result.message)} />}
        {result?.state === "valid" && <VerifiedCertificate {...result} />}
      </div>
    </div>
  );
}
