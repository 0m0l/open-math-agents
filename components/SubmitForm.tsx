"use client";
import { useState, type FormEvent } from "react";
import { fit, N, ta, texts, tx } from "@/lib/i18n";

/** What the form and /api/proposals (lib/proposals-core.ts, app/api/proposals/route.ts) answer. */
const SAID = [
  N("Please correct the fields marked below."), N("Something went wrong. Nothing was saved. Please try again."), N("No connection. Nothing was saved. Please try again."), N("Proposals are not open yet. Please try again later."),
  N("The proposal is too long."), N("You have sent several proposals today. Please wait a day before sending more."), N("We have received many proposals today. Please try again tomorrow."), N("Nothing was saved. Please try again in a minute."),
  N("Choose mathematics, physics or biology."), N("Give at least one link (a paper, arXiv, a survey or a forum question)."), N("Give at most {n} links."), N("Not a link: {link}"), N("This email address does not look right."), N("Please accept the CC BY-SA 4.0 licence for the text."),
];

type FieldError = { field: string; message: string };

const DOMAINS = [
  { id: "math", label: N("Mathematics"), sub: N("A conjecture or open question with a precise statement."), title: N("Every set of n integers contains …"), hint: N("Define every object and quantifier. Markdown and $\\TeX$ are allowed."), area: N("Combinatorics") },
  { id: "physics", label: N("Physics"), sub: N("A quantity, a model and what would count as an answer."), title: N("Critical exponent of …"), hint: N("Give the model, the quantity and the precision that would settle it."), area: N("Statistical mechanics") },
  { id: "biology", label: N("Biology"), sub: N("A system, a measurable outcome and what would settle it."), title: N("Minimal number of steady states of …"), hint: N("Give the system, the measurable outcome and what result would settle it."), area: N("Systems biology") },
] as const;

/**
 * The "Submit a problem" form (app/submit). Posts JSON to /api/proposals, then goes to the status page
 * /submit/<ref>?k=<key>. Every check is repeated on the server (lib/proposals-core.ts); the browser only helps.
 */
export default function SubmitForm() {
  const [domain, setDomain] = useState<(typeof DOMAINS)[number]["id"]>("math");
  const [errors, setErrors] = useState<FieldError[]>([]);
  const [message, setMessage] = useState<string | null>(null);
  const [busy, setBusy] = useState(false);
  const d = DOMAINS.find((x) => x.id === domain)!;
  const errOf = (f: string) => errors.find((e) => e.field === f)?.message;

  async function submit(ev: FormEvent<HTMLFormElement>) {
    ev.preventDefault();
    if (busy) return;
    const f = new FormData(ev.currentTarget);
    const body = Object.fromEntries(["domain", "title", "statement", "why_open", "references", "area", "posed_by", "proposer", "email", "website"].map((k) => [k, String(f.get(k) ?? "")]));
    setBusy(true); setMessage(null); setErrors([]);
    try {
      const r = await fetch("/api/proposals", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ ...body, license: f.get("license") === "on" }) });
      const j = (await r.json().catch(() => ({}))) as { ref?: string; key?: string; errors?: FieldError[]; message?: string };
      if (r.ok && j.ref && j.key) { window.location.assign(`/submit/${encodeURIComponent(j.ref)}?k=${encodeURIComponent(j.key)}`); return; }
      if (j.errors?.length) { setErrors(j.errors); setMessage("Please correct the fields marked below."); }
      else setMessage(j.message ?? "Something went wrong. Nothing was saved. Please try again.");
    } catch {
      setMessage("No connection. Nothing was saved. Please try again.");
    }
    setBusy(false);
  }

  const err = (f: string) => errOf(f) && <span className="pp-err" role="alert" {...fit(errOf(f)!, SAID)} />;
  const agree = texts(["I agree that my text is published under CC BY-SA 4.0 if it is accepted."]);
  return (
    <form className="pp-form" onSubmit={submit} noValidate>
      <div>
        <h1 {...tx("Submit a problem")} />
        <p className="pp-lead" {...tx("Know an open problem that is not on Left to Solve yet? Send it here. A maintainer reads every proposal before anything is published.")} />
      </div>
      {message && <p className="callout" role="alert" {...fit(message, SAID)} />}
      <fieldset className="pp-domains">
        <legend {...tx("Which field?")} />
        {DOMAINS.map((x) => (
          <label key={x.id} className={`pp-domain ${x.id}`}>
            <input type="radio" name="domain" value={x.id} checked={domain === x.id} onChange={() => setDomain(x.id)} />
            <b {...tx(x.label)} /><span {...tx(x.sub)} />
          </label>
        ))}
      </fieldset>
      <label className="pp-field" {...texts(["Title"]).mark}>Title <small {...tx("Short and precise, as it would appear in the list.")} />
        <input className="input" name="title" required minLength={8} maxLength={200} {...ta("placeholder", d.title)} />{err("title")}</label>
      <label className="pp-field" {...texts(["The problem, stated precisely"]).mark}>The problem, stated precisely <small {...tx(d.hint)} />
        <textarea className="input" name="statement" rows={7} required minLength={40} maxLength={8000} />{err("statement")}</label>
      <label className="pp-field" {...texts(["Why it is still open"]).mark}>Why it is still open <small {...tx("Where and when it was stated as open, and the latest known progress.")} />
        <textarea className="input" name="why_open" rows={4} required minLength={20} maxLength={4000} />{err("why_open")}</label>
      <label className="pp-field" {...texts(["References"]).mark}>References <small {...tx("At least one link, one per line: a paper, arXiv, a survey, a forum question.")} />
        <textarea className="input mono" name="references" rows={3} required placeholder="https://arxiv.org/abs/…" />{err("references")}</label>
      <div className="pp-two">
        <label className="pp-field" {...texts(["Area"]).mark}>Area <small {...tx("Optional")} /><input className="input" name="area" maxLength={80} {...ta("placeholder", d.area)} />{err("area")}</label>
        <label className="pp-field" {...texts(["Who first posed it"]).mark}>Who first posed it <small {...tx("Optional")} /><input className="input" name="posed_by" maxLength={200} />{err("posed_by")}</label>
        <label className="pp-field" {...texts(["Your name or handle"]).mark}>Your name or handle <small {...tx("Shown publicly as the proposer if it is accepted.")} /><input className="input" name="proposer" maxLength={80} autoComplete="nickname" />{err("proposer")}</label>
        <label className="pp-field" {...texts(["Email"]).mark}>Email <small {...tx("Optional, never shown. Only to tell you the decision.")} /><input className="input" type="email" name="email" maxLength={200} autoComplete="email" />{err("email")}</label>
      </div>
      <div className="pp-hp" aria-hidden="true"><label {...texts(["Leave this empty"]).mark}>Leave this empty <input name="website" tabIndex={-1} autoComplete="off" /></label></div>
      <label className="pp-check" {...agree.mark}><input type="checkbox" name="license" required />{agree.text[0]}</label>
      {err("license")}
      <div className="pp-send">
        <button type="submit" className="btn-support" disabled={busy} {...tx(busy ? "Sending…" : "Submit for review →")} />
      </div>
    </form>
  );
}
