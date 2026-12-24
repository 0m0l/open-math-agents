import { PasswordField } from "@/components/PasswordFields";
import { authSettings } from "@/lib/auth";
import { mailReady, mailSettings, mailState } from "@/lib/accountmail";

const NOTES: Record<string, string> = {
  check: "Look in your inbox: a message with a confirmation link is on its way. It works for 24 hours.",
  bad_email: "This does not look like an email address.",
  rate_limited: "Too many tries or messages. Please try again later.",
  unavailable: "This could not be done just now. Please try again in a few minutes.",
  bad_password: "The password is not right. Nothing was changed.",
  login_again: "Nothing was changed: this needs your password, or a login with GitHub or Google less than 15 minutes ago.",
  removed: "Your address is removed.",
  on: "Saved: you will get an email when your pull requests and proofs are accepted.",
  off: "Saved: no more emails about your pull requests and proofs.",
};

/** The email part of /account/settings, for its signed-in owner only: the address, its confirmation, and the box for the
 * "accepted" emails (not ticked until its owner does). Adding, changing or removing it asks for the password, unless this login was just made with
 * GitHub or Google (the database decides: oma_auth_who). Nothing while mail is off. `session`: its SHA-256. `github`: a GitHub login is linked. `query`: the page's searchParams (?mail=). */
export default async function AccountMail({ session, github, query }: { session: string; github: boolean; query: Promise<object> }) {
  if (!mailReady()) return null;
  const s = await mailState(session), note = ((await query) as { mail?: unknown }).mail;
  const message = typeof note === "string" && Object.hasOwn(NOTES, note) ? NOTES[note] : null;
  const ask = Boolean(s?.password) && authSettings().passwords && !s?.recent, may = Boolean(s?.recent) || ask;
  return (<>
    <h2 id="email">Email</h2>
    {message && <p className="callout" role="status">{message}</p>}
    {s?.email && <p style={{ overflowWrap: "anywhere" }}><b>{s.email}</b>, confirmed. {s.hidden ? "Log in with GitHub, Google or your password to see it whole." : "Only you see it here."}</p>}
    {s?.pending && <p style={{ overflowWrap: "anywhere" }}><b>{s.pending}</b> is waiting for its confirmation link to be opened.</p>}
    {!s?.email && !s?.pending && <p>Optional. With a confirmed address you can reset your password, and be told by email when your pull requests and proofs are accepted. It is never shown to anybody else.</p>}
    {!s ? <p>Your address cannot be read just now. Please try again in a few minutes.</p> : may ? (
      // one form, so that the password is typed once: the button pressed says what to do
      <form method="post" action="/api/account/mail">
        <label style={{ display: "flex", flexDirection: "column", gap: 6, maxWidth: 420, margin: "0 0 14px" }}>
          <span>{s.email ? "New address" : "Email address"}</span>
          <input className="input" type="email" name="email" required maxLength={254} autoComplete="email" defaultValue={!s.email && s.pending && !s.hidden ? s.pending : ""} />
        </label>
        {!s.email && github && mailSettings().accepted && <><input type="hidden" name="asked" value="1" /><TellMe on={s.wanted === true} /></>}
        {ask && <PasswordField />}
        <div style={{ display: "flex", flexWrap: "wrap", gap: 10 }}>
          <button type="submit" name="do" value="save" className="btn">{s.email ? "Change address" : s.pending ? "Send again" : "Add address"}</button>
          {(s.email || s.pending) && <button type="submit" name="do" value="remove" formNoValidate className="btn">Remove address</button>}
        </div>
        {s.email && <p className="sub" style={{ marginTop: 10 }}>Your current address is told of a change or a removal.</p>}
      </form>
    ) : <p>{s.signin
      ? `To ${s.email || s.pending ? "change or remove your" : "add an"} address, log out and log in again with GitHub or Google first: it must be done within 15 minutes of logging in.`
      : `To ${s.email || s.pending ? "change or remove your" : "add an"} address, link GitHub${authSettings().passwords ? " or add a password" : ""} first, then log in with it.`}</p>}
    {s?.email && mailSettings().accepted && (github ? (
      <form method="post" action="/api/account/mail" style={{ marginTop: 18 }}>
        <TellMe on={s.accepted} />
        <button type="submit" name="do" value="prefs" className="btn">Save</button>
      </form>
    ) : <p className="sub">Link GitHub to be told when your pull requests and proofs are accepted: they are credited to GitHub accounts.</p>)}
  </>);
}

/** The box of the "accepted" emails: ticked, they are sent; not ticked, they are not. */
function TellMe({ on }: { on: boolean }) {
  return (
    <label style={{ display: "flex", gap: 10, alignItems: "flex-start", maxWidth: 520, margin: "0 0 14px" }}>
      <input type="checkbox" name="accepted" value="1" defaultChecked={on} style={{ marginTop: 5 }} />
      <span>Email me when my pull requests and proofs are accepted. <span className="sub">The first at once, then at most one email every 6 hours. Every email has a link to stop them.</span></span>
    </label>
  );
}
