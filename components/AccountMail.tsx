import { PasswordField } from "@/components/PasswordFields";
import { authSettings } from "@/lib/auth";
import { mailReady, mailSettings, mailState } from "@/lib/accountmail";
import { N, tr, tx } from "@/lib/i18n";

const NOTES: Record<string, string> = {
  check: N("Look in your inbox: a message with a confirmation link is on its way. It works for 24 hours."),
  bad_email: N("This does not look like an email address."),
  rate_limited: N("Too many tries or messages. Please try again later."),
  unavailable: N("This could not be done just now. Please try again in a few minutes."),
  bad_password: N("The password is not right. Nothing was changed."),
  login_again: N("Nothing was changed: this needs your password, or a login with GitHub or Google less than 15 minutes ago."),
  removed: N("Your address is removed."),
  on: N("Saved: you will get an email when your pull requests and proofs are accepted."),
  off: N("Saved: no more emails about your pull requests and proofs."),
};

/** Where accounts have no password (AUTH_PASSWORDS off), none is asked for. */
const LOGIN_AGAIN = N("Nothing was changed: this needs a login with GitHub or Google less than 15 minutes ago.");

/** What ?mail= says, or null: also at the top of the page (components/AccountSettings.tsx AccountSaid). */
export const mailNote = (note: unknown): string | null => (note === "login_again" && !authSettings().passwords ? LOGIN_AGAIN : typeof note === "string" && Object.hasOwn(NOTES, note) ? NOTES[note] : null);

/** The email part of the account settings, for its signed-in owner only: the address, its confirmation, and the box for the
 * "accepted" emails (not ticked until its owner does). Adding, changing or removing it asks for the password, unless this login was just made with
 * GitHub or Google (the database decides: oma_auth_who). Nothing while mail is off. `session`: its SHA-256. `github`: a GitHub login is linked. `query`: the page's searchParams (?mail=). */
export default async function AccountMail({ session, github, query }: { session: string; github: boolean; query: Promise<object> }) {
  if (!mailReady()) return null;
  const s = await mailState(session), message = mailNote(((await query) as { mail?: unknown }).mail);
  const ask = Boolean(s?.password) && authSettings().passwords && !s?.recent, may = Boolean(s?.recent) || ask;
  return (<>
    <h2 id="email" {...tx("Email")} />
    {message && <p className="callout" role="status" {...tx(message)} />}
    {s?.email && <p style={{ overflowWrap: "anywhere" }}><span {...tr("<b>{email}</b>, confirmed.", {}, { email: s.email })} />{" "}<span {...tx(s.hidden ? "Log in with GitHub, Google or your password to see it whole." : "Only you see it here.")} /></p>}
    {s?.pending && <p style={{ overflowWrap: "anywhere" }} {...tr("<b>{email}</b> is waiting for its confirmation link to be opened.", {}, { email: s.pending })} />}
    {s && !s.email && !s.pending && <p {...tx(authSettings().passwords
      ? "Optional. With a confirmed address you can reset your password, and be told by email when your pull requests and proofs are accepted. It is never shown to anybody else."
      : "Optional. With a confirmed address you can be told by email when your pull requests and proofs are accepted. It is never shown to anybody else.")} />}
    {!s ? <p {...tx("Your address cannot be read just now. Please try again in a few minutes.")} /> : may ? (
      // one form, so that the password is typed once: the button pressed says what to do
      <form method="post" action="/api/account/mail">
        <label style={{ display: "flex", flexDirection: "column", gap: 6, maxWidth: 420, margin: "0 0 14px" }}>
          <span {...tx(s.email ? "New address" : "Email address")} />
          <input className="input" type="email" name="email" required maxLength={254} autoComplete="email" defaultValue={!s.email && s.pending && !s.hidden ? s.pending : ""} />
        </label>
        {!s.email && github && mailSettings().accepted && <><input type="hidden" name="asked" value="1" /><TellMe on={s.wanted === true} /></>}
        {ask && <PasswordField />}
        <div style={{ display: "flex", flexWrap: "wrap", gap: 10 }}>
          <button type="submit" name="do" value="save" className="btn" {...tx(s.email ? "Change address" : s.pending ? "Send again" : "Add address")} />
          {(s.email || s.pending) && <button type="submit" name="do" value="remove" formNoValidate className="btn" {...tx("Remove address")} />}
        </div>
        {s.email && <p className="sub" style={{ marginTop: 10 }} {...tx("Your current address is told of a change or a removal.")} />}
      </form>
    ) : <p {...tx(s.signin
      ? "To add, change or remove your address, log out and log in again with GitHub or Google first: it must be done within 15 minutes of logging in."
      : authSettings().passwords ? "To add, change or remove your address, link GitHub or add a password first, then log in with it." : "To add, change or remove your address, link GitHub first, then log in with it.")} />}
    {s?.email && mailSettings().accepted && (github ? (
      <form method="post" action="/api/account/mail" style={{ marginTop: 18 }}>
        <TellMe on={s.accepted} />
        <button type="submit" name="do" value="prefs" className="btn" {...tx("Save")} />
      </form>
    ) : <p className="sub" {...tx("Link GitHub to be told when your pull requests and proofs are accepted: they are credited to GitHub accounts.")} />)}
  </>);
}

/** The box of the "accepted" emails: ticked, they are sent; not ticked, they are not. */
function TellMe({ on }: { on: boolean }) {
  return (
    <label style={{ display: "flex", gap: 10, alignItems: "flex-start", maxWidth: 520, margin: "0 0 14px" }}>
      <input type="checkbox" name="accepted" value="1" defaultChecked={on} style={{ marginTop: 5 }} />
      <span><span {...tx("Email me when my pull requests and proofs are accepted.")} />{" "}<span className="sub" {...tx("The first at once, then at most one email every 6 hours. Every email has a link to stop them.")} /></span>
    </label>
  );
}
