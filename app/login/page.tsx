import type { Metadata } from "next";
import { cookies } from "next/headers";
import { notFound } from "next/navigation";
import ProviderLogo from "@/components/ProviderLogo";
import { EmailField, IdentifierField, PasswordField } from "@/components/PasswordFields";
import SignedIn from "@/components/SignedIn";
import SignOut from "@/components/SignOut";
import { mailReady } from "@/lib/accountmail";
import { authOn, authSettings, sessionFromCookieValue } from "@/lib/auth";
import { errorMessage, PROVIDERS, SESSION_COOKIE } from "@/lib/authcore";
import { PICKERS, signedOutNote, signOutOn } from "@/lib/signout";
import { N, texts, tr, tx } from "@/lib/i18n";

// Per visitor (reads the session cookie): never stored by the page cache (worker/entry.ts skips /login and /account).
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Log in", description: "Log in to Left to Solve to see your proofs, your points and your profile in one place.", robots: { index: false, follow: false } };

/** The database did not answer: the login of this browser may be open (lib/auth.ts sessionFromCookieValue). */
const UNREAD = N("We could not check just now whether you are logged in: our database did not answer. If you were, you still are. Reload in a minute.");
/** Whoever sent a form or pressed a button of their page after their login had ended (another tab, 7 days). */
const ENDED = N("You are not logged in any more, so nothing was changed. Log in, then do it again.");
/** The same form while the login could not be read (now, or when it was sent and no longer): it was not taken. */
const LOST = N("This could not be done just now. Please try again in a few minutes.");

type Props = { searchParams: Promise<{ error?: string | string[]; new?: string | string[]; out?: string | string[]; pick?: string | string[] }> };

/**
 * The login page: one button per enabled provider (lib/authcore.ts authConfig), then identifier and password when they
 * are on (?new=1: the form that makes an account). 404 while login is off. ?out=: where signing out leads (lib/signout.ts); it says
 * so only to a browser that has no login cookie. ?pick=1, and after signing out: GitHub and Google ask which account to use.
 */
export default async function Login({ searchParams }: Props) {
  const cfg = authSettings();
  if (!authOn(cfg)) notFound();
  const cookie = (await cookies()).get(SESSION_COOKIE)?.value;
  const { me, unread } = await sessionFromCookieValue(cookie, cfg);
  const q = await searchParams;
  const left = signOutOn() && !cookie ? signedOutNote(q.out) : null;
  const pickers = signOutOn() ? cfg.providers.filter((p) => PICKERS.includes(p.id)).map((p) => PROVIDERS[p.id].label).join(" and ") : "";
  const pick = Boolean(pickers) && (left !== null || q.pick === "1");
  const err = q.error;
  const making = cfg.passwords && q.new === "1";
  const on = new Set(cfg.providers.map((p) => p.id));
  const github = on.has("github");
  const shown = [on.has("x") && "X", on.has("linkedin") && "LinkedIn"].filter(Boolean).join(" and ");
  const mail = mailReady();
  // "unread": sent here by a page of theirs that could not read the login (app/account). Opened again once it can be read, there is nothing left to say.
  const said = err === "unread" ? null : err === "not_signed_in" ? me || unread ? LOST : ENDED : errorMessage(typeof err === "string" ? err : null);
  // The names of a sentence: "GitHub" alone, or "GitHub" and "Google".
  const [one, two] = pickers.split(" and "), names = { provider: one, ...(two ? { provider2: two } : {}) };
  const link = on.size > 1 || cfg.passwords;
  const fine = texts([...(cfg.providers.length > 0 ? [N("Of {list} the site keeps only the account id, handle or name and picture address: never your password, email address or access tokens there.")] : []),
    N("A password made here is stored only as a salted hash, which cannot be turned back into it. A login lasts 7 days. It uses one cookie, a second one that says only that you are logged in, so that the menu shows your page, and a third that remembers for 180 days that this browser has logged in here, so that other people's wrong tries do not block you.")],
  { list: cfg.providers.map((p) => PROVIDERS[p.id].label).join(", ").replace(/, (\w+)$/, " and $1") });
  const plain = texts(["We keep only the account id, handle or name and picture address each provider returns, never your password, email address or access tokens. A login lasts 7 days and uses two cookies: one needed for the login itself, and one that says only that you are logged in, so that the menu shows your page."]);
  const legal = <><a href="/privacy" {...tx("Privacy")} /> · <a href="/terms" {...tx("Terms")} /></>;
  return (
    <main className="wrap prose login">
      {!unread && <SignedIn on={Boolean(me)} />}
      <div className="login-card">
        <div className="login-head">
          <img src="/logo-mark.png" alt="" width={48} height={48} />
          <h1 {...tx(me ? "You are logged in" : unread ? "Temporarily unavailable" : left ? "You are signed out" : "Log in to Left to Solve")} />
          {!me && !unread && <p {...tx(left ?? "Your proofs, points and profile in one place.")} />}
        </div>
        {left && pickers && <p className="login-hint" style={{ marginTop: 14 }} {...tx("This does not log you out of {provider} itself. On a shared computer, log out there too.", { provider: pickers.replace(" and ", " / ") })} />}
        {said && <p className="callout" role="alert" {...tx(said)} />}
        {unread && <p className="callout" role="alert" {...tx(UNREAD)} />}
        {unread && signOutOn() && <div style={{ marginTop: 14 }}><SignOut /></div>}
        {me || unread ? (
          <div className="login-providers"><a className="login-btn" href="/account" {...tx("Go to your account")} /></div>
        ) : (<>
        {cfg.providers.length > 0 && <div className="login-providers">
          {cfg.providers.map((p) => (
            <form key={p.id} method="post" action={`/api/auth/${p.id}/start`}>
              <input type="hidden" name="mode" value="login" />
              {pick && PICKERS.includes(p.id) && <input type="hidden" name="pick" value="1" />}
              <button type="submit" className={`login-btn ${p.id}`} {...texts(["Continue with {provider}"], { provider: PROVIDERS[p.id].label }).mark}><ProviderLogo id={p.id} />{`Continue with ${PROVIDERS[p.id].label}`}</button>
            </form>
          ))}
        </div>}
        {pickers && (pick
          ? <p className="login-hint" style={{ marginBottom: 14 }} {...tx(two ? "{provider} and {provider2} will ask which account to use." : "{provider} will ask which account to use.", names)} />
          : <p className="login-hint" style={{ marginBottom: 14 }}><a href="/login?pick=1" {...tx(two ? "Use another {provider} or {provider2} account" : "Use another {provider} account", names)} /></p>)}
        <p className="login-hint" {...(!github ? tx("Logging in with GitHub, which claims a profile, is not available yet: a login made here claims none for now.")
          : shown.includes(" and ") ? tx(link ? "Points and profiles are tied to your GitHub account. With another login, link GitHub afterwards to claim yours. You can then add your X and LinkedIn accounts, shown on your public profile." : "Points and profiles are tied to your GitHub account. You can then add your X and LinkedIn accounts, shown on your public profile.")
          : shown ? tx(link ? "Points and profiles are tied to your GitHub account. With another login, link GitHub afterwards to claim yours. You can then add your {provider} account, shown on your public profile." : "Points and profiles are tied to your GitHub account. You can then add your {provider} account, shown on your public profile.", { provider: shown })
          : tx(link ? "Points and profiles are tied to your GitHub account. With another login, link GitHub afterwards to claim yours." : "Points and profiles are tied to your GitHub account."))} />
        {cfg.passwords && (making ? (<>
          <h2 {...tx("Create an account")} />
          <form method="post" action="/api/auth/password/signup">
            <IdentifierField fresh />
            <PasswordField fresh help />
            {mail ? <EmailField /> : (
              <p className="sub" style={{ maxWidth: 420 }} {...tx(github ? "A lost password cannot be recovered: the account is then lost, unless you linked GitHub to it. Keep it in a password manager." : "A lost password cannot be recovered: the account is then lost. Keep it in a password manager.")} />
            )}
            <button type="submit" className="btn" {...tx("Create the account")} />
          </form>
          <p {...tr("You have one already? <a>Log in</a>.", { a: "/login" })} />
        </>) : (<>
          <h2 {...tx(cfg.providers.length > 0 ? "Or with an identifier and a password" : "Identifier and password")} />
          <form method="post" action="/api/auth/password/signin">
            <IdentifierField />
            <PasswordField />
            <button type="submit" className="btn" {...tx("Log in")} />
          </form>
          <p {...(mail ? tr("No account yet? <a1>Create one</a1>. <a2>Forgot your password?</a2>", { a1: "/login?new=1", a2: "/login/forgot" }) : tr("No account yet? <a1>Create one</a1>.", { a1: "/login?new=1" }))} />
        </>))}
      </>)}
      </div>
      {!me && (cfg.passwords ? (
        <p className="login-fine" {...fine.mark}>
          {cfg.providers.length > 0 && `${fine.text[0]} `}{`${fine.text[fine.text.length - 1]} `}{legal}
        </p>
      ) : (
        <p className="login-fine" {...plain.mark}>{`${plain.text[0]} `}{legal}</p>
      ))}
    </main>
  );
}
