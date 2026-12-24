import AccountMail, { mailNote } from "@/components/AccountMail";
import AccountLang from "@/components/AccountLang";
import AccountPassword from "@/components/AccountPassword";
import Link from "@/components/Link";
import { PasswordField } from "@/components/PasswordFields";
import SignOut from "@/components/SignOut";
import { linkState, type Account } from "@/lib/auth";
import { claimedHandle, errorMessage, isProvider, linkRefusal, PROVIDER_IDS, PROVIDERS, publicSocial, unlinkRefusal, type AuthConfig } from "@/lib/authcore";
import type { AccountQuery } from "@/lib/accounthome";
import { N, tr, tx } from "@/lib/i18n";
import { pwAccount } from "@/lib/passwordauth";
import { followSwitch } from "@/lib/followcore";
import { signOutOn } from "@/lib/signout";

const DONE: Record<string, string> = {
  signup: N("Your account is ready."),
  add: N("You can now also log in with your identifier and password."),
  change: N("Your password is changed. Every other browser was logged out."),
  reset: N("Your new password is set and every other browser was logged out."),
  unlink: N("That login is removed. Every other browser was logged out."),
};

type Me = { idHash: string; account: Account };

/** What the settings show, read once for the whole page and only for the session it is given: two small calls of the database (the email part makes one more). */
export async function readSettings(me: Me, cfg: AuthConfig) {
  const ids = me.account.identities;
  const has = new Set(ids.map((i) => i.provider));
  const enabled = new Set(cfg.providers.map((p) => p.id));
  const toLink = PROVIDER_IDS.filter((id) => enabled.has(id) && PROVIDERS[id].linkable && !has.has(id));
  // (asked at the same time: after a change the page waits for both)
  const [password, state] = await Promise.all([cfg.passwords ? pwAccount(me.idHash) : null, ids.length + toLink.length > 0 ? linkState(me.idHash) : null]);
  const toUnlink = ids.map((i) => i.provider).filter(isProvider).filter((id) => !unlinkRefusal(id, [...has], Boolean(password?.identifier)));
  const kept = ids.map((i) => i.provider).filter(isProvider).find((id) => unlinkRefusal(id, [...has], Boolean(password?.identifier)) === "last_proof");
  // adding or removing a way in takes more than an open session (038 oma_auth_may): what this one has, or must type
  const proof = toLink.length + toUnlink.length > 0 ? state : null;
  return { ids, password, has, enabled, toLink, toUnlink, kept, proof, ask: !proof?.may && Boolean(proof?.password) && cfg.passwords };
}
export type Settings = Awaited<ReturnType<typeof readSettings>>;

/** What a change ended with, at the top of the page: the routes answer to /account, which leads here with it. */
export function AccountSaid({ s: { ids, password }, q }: { s: Settings; q: AccountQuery }) {
  const message = errorMessage(typeof q.error === "string" ? q.error : null);
  const linked = typeof q.linked === "string" && isProvider(q.linked) && ids.some((i) => i.provider === q.linked) ? PROVIDERS[q.linked].label : null; // (an old or made-up address: nothing is said)
  const done = typeof q.done === "string" && Object.hasOwn(DONE, q.done) ? DONE[q.done] : null;
  const mail = mailNote(q.mail);
  return (<>
    {message && <p className="callout" role="alert" {...tx(message)} />}
    {linked && !message && <p className="callout" role="status" {...tx("{provider} is now linked.", { provider: linked })} />}
    {done && !message && (
      <p className="callout" role="status">
        <span {...tx(done)} />
        {q.done === "reset" && (<>
          {" "}<span {...(password?.identifier ? tr("This is the account of the identifier <b>{id}</b>: if it is not yours, log out and do not use it.", {}, { id: password.identifier }) : tx("This is the account whose link you opened: if it is not yours, log out and do not use it."))} />
          {ids.length > 0 && <>{" "}<span {...tx("Check the linked logins below, and unlink any that you do not know: each of them opens this account.")} /></>}
        </>)}
      </p>
    )}
    {mail && !message && <p className="callout" role="status" {...tx(mail)} />}
    {q.language === "saved" && !message && <p className="callout" role="status" {...tx("Your language is saved.")} />}
    {q.language === "unavailable" && !message && <p className="callout" role="alert" {...tx("The language cannot be read or changed just now. Please try again in a few minutes.")} />}
  </>);
}

/** The settings of an account, folded at the end of its page: linked logins, link GitHub (claims the profile), then X and LinkedIn (shown on
 * it), unlink, password, email, sign out everywhere. Plain details and forms: nothing here needs a script. The ids #settings and #email
 * are inside, so that a link to them opens it. */
export default function AccountSettings({ me, cfg, s, query, open }: { me: Me; cfg: AuthConfig; s: Settings; query: Promise<AccountQuery>; open: boolean }) {
  const { ids, password, has, enabled, toLink, toUnlink, kept, proof, ask } = s;
  const handle = claimedHandle(ids), social = publicSocial(ids), out = signOutOn();
  return (
    <details className="panel account-settings" open={open}>
      <summary><h2 {...tx("Account settings")} /></summary>
      <div id="settings" className="prose">
        {followSwitch() && <p><Link href="/account/following" className="btn" {...tx("Following: problems and people, and what is new")} /></p>}
        <h2 {...tx("Profile")} />
        {handle ? (
          <p>
            <span {...tr("Your GitHub account <b>@{handle}</b> is linked: <a>your profile</a> is the one credited for its pull requests.", { a: `/a/${encodeURIComponent(handle)}` }, { handle })} />
            {social.x || social.linkedin ? <>{" "}<span {...(social.x && social.linkedin ? tx("It shows your verified X and LinkedIn accounts (within a few minutes of a change).") : tx("It shows your verified {provider} account (within a few minutes of a change).", { provider: social.x ? "X" : "LinkedIn" }))} /></> : null}
          </p>
        ) : has.has("github") ? (
          <p {...tr("Your GitHub account is linked, but it claims no profile here: its name changed, or was first used here by another GitHub account. Log out and log in with GitHub again. If this stays, ask us to check it: see <a>About</a>.", { a: "/about" })} />
        ) : (
          <p {...tx(enabled.has("x") || enabled.has("linkedin")
            ? "No GitHub account is linked, so this login claims no profile. Credits and points belong to GitHub handles: link your GitHub account to claim yours, then add X or LinkedIn to show them on it."
            : "No GitHub account is linked, so this login claims no profile. Credits and points belong to GitHub handles: link your GitHub account to claim yours.")} />
        )}

        {ids.length > 0 && <h2 {...tx("Linked logins")} />}
        <dl className="kv">
          {ids.map((i) => {
            const label = isProvider(i.provider) ? PROVIDERS[i.provider].label : i.provider;
            const shown = i.handle ? `@${i.handle}` : i.name;
            return (
              <div key={i.provider} style={{ display: "contents" }}>
                <dt>{label}</dt>
                <dd style={{ display: "flex", flexWrap: "wrap", gap: 12, alignItems: "center" }}>
                  <span {...(shown ? { children: shown } : tx("linked"))} />
                </dd>
              </div>
            );
          })}
        </dl>
        {toUnlink.length > 0 && proof && (proof.may || ask ? (
          <form method="post" action="/api/auth/unlink" style={{ marginTop: 14 }}>
            {ask && <PasswordField label={N("Password, to unlink")} />}
            <div style={{ display: "flex", flexWrap: "wrap", gap: 10 }}>
              {toUnlink.map((id) => <button key={id} type="submit" name="provider" value={id} className="btn" {...tx("Unlink {provider}", { provider: PROVIDERS[id].label })} />)}
            </div>
            <p className="sub" style={{ marginTop: 10 }} {...tx("Every other browser logged in to this account is then logged out.")} />
          </form>
        ) : <p className="sub" {...tx("To unlink one, log out and log in again first (with GitHub or Google if your account has one): it must be done within 15 minutes of logging in.")} />)}

        {kept && <p className="sub" {...tx(cfg.passwords
          ? "{provider} stays linked: X or LinkedIn alone cannot prove that this account is yours. Add a password first to unlink it."
          : "{provider} stays linked: X or LinkedIn alone cannot prove that this account is yours. Link another account first to unlink it.", { provider: PROVIDERS[kept].label })} />}

        {toLink.length > 0 && (<>
          <h2 {...tx("Link another account")} />
          {!proof ? <p {...tx("This cannot be read just now. Please try again in a few minutes.")} /> : proof.may || ask ? (
            // one form, so that the password is typed once: the button pressed says which account
            <form method="post">
              <input type="hidden" name="mode" value="link" />
              {ask && <PasswordField />}
              <div style={{ display: "flex", flexDirection: "column", alignItems: "flex-start", gap: 10 }}>
                {toLink.map((id) => linkRefusal("link", id, true, [...has]) ? (
                  <p key={id} className="sub" style={{ margin: 0 }} {...tx("{provider}: link GitHub first.", { provider: PROVIDERS[id].label })} />
                ) : (
                  <button key={id} type="submit" formAction={`/api/auth/${id}/start`} className={id === "github" ? "btn primary" : "btn"} {...tx("Link {provider}", { provider: PROVIDERS[id].label })} />
                ))}
              </div>
            </form>
          ) : <p {...tx("To link another account ({names}), log out and log in again first (with GitHub or Google if your account has one): it must be done within 15 minutes of logging in.", { names: toLink.map((id) => PROVIDERS[id].label).join(", ") })} />}
          <p className="sub" style={{ marginTop: 10 }} {...tx("Each account is verified by logging in with it; nothing is typed. Only the account id, handle or name and picture address are kept.")} />
        </>)}

        {password && <AccountPassword me={password} />}
        <AccountMail session={me.idHash} github={Boolean(handle)} query={query} />
        <AccountLang session={me.idHash} query={query} />

        <h2 {...tx(out ? "Sign out everywhere" : "Log out")} />
        {out && <p {...tx("This ends your logins on every browser and device, this one included.")} />}
        {out ? <SignOut everywhere /> : (
          <form method="post" action="/api/auth/logout">
            <div style={{ display: "flex", flexWrap: "wrap", gap: 10 }}>
              <button type="submit" className="btn" {...tx("Log out")} />
              <button type="submit" name="all" value="1" className="btn" {...tx("Log out everywhere")} />
            </div>
          </form>
        )}
        {ids.some((i) => i.provider === "x" || i.provider === "linkedin") && (
          <p className="sub" style={{ marginTop: 10 }} {...tx("If you logged in with X or LinkedIn, \"everywhere\" means the logins made the same way. To end all of them, log in with GitHub, Google or your password first.")} />
        )}
      </div>
    </details>
  );
}
