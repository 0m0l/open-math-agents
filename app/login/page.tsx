import type { Metadata } from "next";
import { cookies } from "next/headers";
import { notFound } from "next/navigation";
import ProviderLogo from "@/components/ProviderLogo";
import { EmailField, IdentifierField, PasswordField } from "@/components/PasswordFields";
import SignedIn from "@/components/SignedIn";
import SignOut from "@/components/SignOut";
import { mailReady } from "@/lib/accountmail";
import { accountFromCookieValue, authOn, authSettings } from "@/lib/auth";
import { errorMessage, PROVIDERS, SESSION_COOKIE } from "@/lib/authcore";
import { PICKERS, signedOutNote, signOutOn } from "@/lib/signout";
import { tx } from "@/lib/i18n";

// Per visitor (reads the session cookie): never stored by the page cache (worker/entry.ts skips /login and /account).
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Log in", robots: { index: false, follow: false } };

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
  const me = await accountFromCookieValue(cookie, cfg);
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
  const message = errorMessage(typeof err === "string" ? err : null);
  return (
    <main className="wrap prose login">
      <SignedIn on={Boolean(me)} />
      <div className="login-card">
        <div className="login-head">
          <img src="/logo-mark.png" alt="" width={48} height={48} />
          <h1 {...tx(me ? "You are logged in" : left ? "You are signed out" : "Log in to Left to Solve")} />
          {!me && <p {...tx(left ?? "Your proofs, points and profile in one place.")} />}
        </div>
        {left && pickers && <p className="login-hint" style={{ marginTop: 14 }} {...tx("This does not log you out of {provider} itself. On a shared computer, log out there too.", { provider: pickers.replace(" and ", " / ") })} />}
        {message && <p className="callout" role="alert" {...tx(message)} />}
        {/* A login cookie that opens nothing: ended elsewhere, or the database does not answer. "My page" leads here then, and its button is the only one. */}
        {!me && cookie && signOutOn() && <div className="signout-row"><span {...tx("This browser still has a login that we cannot confirm just now.")} /><SignOut /></div>}
        {me ? (
          <div className="login-providers"><a className="login-btn" href="/account" {...tx("Go to your account")} /></div>
        ) : (<>
        {cfg.providers.length > 0 && <div className="login-providers">
          {cfg.providers.map((p) => (
            <form key={p.id} method="post" action={`/api/auth/${p.id}/start`}>
              <input type="hidden" name="mode" value="login" />
              {pick && PICKERS.includes(p.id) && <input type="hidden" name="pick" value="1" />}
              <button type="submit" className={`login-btn ${p.id}`}><ProviderLogo id={p.id} />Continue with {PROVIDERS[p.id].label}</button>
            </form>
          ))}
        </div>}
        {pickers && <p className="login-hint" style={{ marginBottom: 14 }}>
          {pick ? `${pickers} will ask which account to use.` : <a href="/login?pick=1">Use another {pickers.replace(" and ", " or ")} account</a>}
        </p>}
        <p className="login-hint">
          {github
            ? <>Points and profiles are tied to your GitHub account{on.size > 1 || cfg.passwords ? ". With another login, link GitHub afterwards to claim yours." : "."}{shown && ` You can then add your ${shown} account${shown.includes(" and ") ? "s" : ""}, shown on your public profile.`}</>
            : "Logging in with GitHub, which claims a profile, is not available yet: a login made here claims none for now."}
        </p>
        {cfg.passwords && (making ? (<>
          <h2>Create an account</h2>
          <form method="post" action="/api/auth/password/signup">
            <IdentifierField fresh />
            <PasswordField fresh help />
            {mail ? <EmailField /> : (
              <p className="sub" style={{ maxWidth: 420 }}>
                A lost password cannot be recovered: the account is then lost{github ? ", unless you linked GitHub to it" : ""}. Keep it in a password manager.
              </p>
            )}
            <button type="submit" className="btn">Create the account</button>
          </form>
          <p>You have one already? <a href="/login">Log in</a>.</p>
        </>) : (<>
          <h2>{cfg.providers.length > 0 ? "Or with an identifier and a password" : "Identifier and password"}</h2>
          <form method="post" action="/api/auth/password/signin">
            <IdentifierField />
            <PasswordField />
            <button type="submit" className="btn">Log in</button>
          </form>
          <p>No account yet? <a href="/login?new=1">Create one</a>.{mail && <> <a href="/login/forgot">Forgot your password?</a></>}</p>
        </>))}
      </>)}
      </div>
      {!me && (cfg.passwords ? (
        <p className="login-fine">
          {cfg.providers.length > 0 && `Of ${cfg.providers.map((p) => PROVIDERS[p.id].label).join(", ").replace(/, (\w+)$/, " and $1")} the site keeps only the account id, handle or name and picture address: never your password, email address or access tokens there. `}
          A password made here is stored only as a salted hash, which cannot be turned back into it. A login lasts 7 days.
          It uses one cookie, a second one that says only that you are logged in, so that the menu shows your page, and a third
          that remembers for 180 days that this browser has logged in here, so that other people&apos;s wrong tries do not block you. <a href="/privacy">Privacy</a> · <a href="/terms">Terms</a>
        </p>
      ) : (
        <p className="login-fine">
          We keep only the account id, handle or name and picture address each provider returns, never your password,
          email address or access tokens. A login lasts 7 days and uses two cookies: one needed for the login
          itself, and one that says only that you are logged in, so that the menu shows your page.{" "}
          <a href="/privacy">Privacy</a> · <a href="/terms">Terms</a>
        </p>
      ))}
    </main>
  );
}
