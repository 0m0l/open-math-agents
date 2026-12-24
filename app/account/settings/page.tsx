import type { Metadata } from "next";
import { cookies } from "next/headers";
import { notFound, redirect } from "next/navigation";
import AccountMail from "@/components/AccountMail";
import AccountPassword from "@/components/AccountPassword";
import Link from "@/components/Link";
import { PasswordField } from "@/components/PasswordFields";
import SignedIn from "@/components/SignedIn";
import SignOut from "@/components/SignOut";
import { accountFromCookieValue, authOn, authSettings, linkState } from "@/lib/auth";
import { claimedHandle, errorMessage, isProvider, linkRefusal, PROVIDER_IDS, PROVIDERS, publicSocial, SESSION_COOKIE, unlinkRefusal } from "@/lib/authcore";
import { pwAccount } from "@/lib/passwordauth";
import { followSwitch } from "@/lib/followcore";
import { signOutOn, SIGN_OUT_ALL } from "@/lib/signout";
import { workEnabled } from "@/lib/workflag";

// Per visitor (reads the session cookie): never stored by the page cache (worker/entry.ts skips /login and /account).
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Account settings", robots: { index: false, follow: false } };

type Props = { searchParams: Promise<{ error?: string | string[]; linked?: string | string[]; done?: string | string[] }> };

const DONE: Record<string, string> = {
  signup: "Your account is ready.",
  add: "You can now also log in with your identifier and password.",
  change: "Your password is changed. Every other browser was logged out.",
  reset: "Your new password is set and every other browser was logged out.",
  unlink: "That login is removed. Every other browser was logged out.",
};

/** The settings of an account: linked logins, link GitHub (claims the profile), then X and LinkedIn (shown on it), unlink, password,
 * email, sign out. What a change ended with is said here: the routes answer to /account, which leads here with it (lib/accounthome.ts). */
export default async function AccountSettings({ searchParams }: Props) {
  const cfg = authSettings();
  if (!authOn(cfg)) notFound();
  const me = await accountFromCookieValue((await cookies()).get(SESSION_COOKIE)?.value, cfg);
  if (!me) redirect("/login");
  const q = await searchParams;
  const message = errorMessage(typeof q.error === "string" ? q.error : null);
  const linked = typeof q.linked === "string" && isProvider(q.linked) ? PROVIDERS[q.linked].label : null;
  const done = typeof q.done === "string" ? DONE[q.done] ?? null : null;
  const ids = me.account.identities;
  const password = cfg.passwords ? await pwAccount(me.idHash) : null;
  const has = new Set(ids.map((i) => i.provider));
  const handle = claimedHandle(ids);
  const social = publicSocial(ids);
  const enabled = new Set(cfg.providers.map((p) => p.id));
  const toLink = PROVIDER_IDS.filter((id) => enabled.has(id) && PROVIDERS[id].linkable && !has.has(id));
  const toUnlink = ids.map((i) => i.provider).filter(isProvider).filter((id) => !unlinkRefusal(id, [...has], Boolean(password?.identifier)));
  const kept = ids.map((i) => i.provider).filter(isProvider).find((id) => unlinkRefusal(id, [...has], Boolean(password?.identifier)) === "last_proof");
  // adding or removing a way in takes more than an open session (038 oma_auth_may): what this one has, or must type
  const proof = toLink.length + toUnlink.length > 0 ? await linkState(me.idHash) : null;
  const ask = !proof?.may && Boolean(proof?.password) && cfg.passwords;
  const out = signOutOn();
  const who = handle ? `@${handle}` : ids.find((i) => i.name)?.name ?? password?.identifier ?? null;
  return (
    <main className="wrap prose" style={{ maxWidth: 720 }}>
      <SignedIn on />
      <h1>Account settings</h1>
      {out && <div className="signout-row"><p>{who ? <>Logged in as <b>{who}</b></> : "You are logged in"}</p><SignOut /></div>}
      {message && <p className="callout" role="alert">{message}</p>}
      {linked && !message && <p className="callout" role="status">{linked} is now linked.</p>}
      {done && !message && (
        <p className="callout" role="status">
          {done}
          {q.done === "reset" && (<>
            {" "}This is the account {password?.identifier ? <>of the identifier <b>{password.identifier}</b></> : "whose link you opened"}: if it is not yours, log out and do not use it.
            {ids.length > 0 && " Check the linked logins below, and unlink any that you do not know: each of them opens this account."}
          </>)}
        </p>
      )}

      {workEnabled() && handle && <p><Link href="/account/work" className="btn">Back to your work</Link></p>}
      {followSwitch() && <p><Link href="/account/following" className="btn">Following: problems and people, and what is new</Link></p>}

      <h2>Profile</h2>
      {handle ? (
        <p>
          Your GitHub account <b>@{handle}</b> is linked: <Link href={`/a/${encodeURIComponent(handle)}`}>your profile</Link> is
          the one credited for its pull requests.
          {social.x || social.linkedin ? <> It shows your verified {[social.x && "X", social.linkedin && "LinkedIn"].filter(Boolean).join(" and ")} account{social.x && social.linkedin ? "s" : ""} (within a few minutes of a change).</> : null}
        </p>
      ) : has.has("github") ? (
        <p>
          Your GitHub account is linked, but it claims no profile here: its name changed, or was first used here by another GitHub
          account. Log out and log in with GitHub again. If this stays, ask us to check it: see <Link href="/about">About</Link>.
        </p>
      ) : (
        <p>
          No GitHub account is linked, so this login claims no profile. Credits and points belong to GitHub handles:
          link your GitHub account to claim yours{enabled.has("x") || enabled.has("linkedin") ? ", then add X or LinkedIn to show them on it" : ""}.
        </p>
      )}

      {ids.length > 0 && <h2>Linked logins</h2>}
      <dl className="kv">
        {ids.map((i) => {
          const label = isProvider(i.provider) ? PROVIDERS[i.provider].label : i.provider;
          const shown = i.handle ? `@${i.handle}` : i.name ?? "linked";
          return (
            <div key={i.provider} style={{ display: "contents" }}>
              <dt>{label}</dt>
              <dd style={{ display: "flex", flexWrap: "wrap", gap: 12, alignItems: "center" }}>
                <span>{shown}</span>
              </dd>
            </div>
          );
        })}
      </dl>
      {toUnlink.length > 0 && proof && (proof.may || ask ? (
        <form method="post" action="/api/auth/unlink" style={{ marginTop: 14 }}>
          {ask && <PasswordField label="Password, to unlink" />}
          <div style={{ display: "flex", flexWrap: "wrap", gap: 10 }}>
            {toUnlink.map((id) => <button key={id} type="submit" name="provider" value={id} className="btn">Unlink {PROVIDERS[id].label}</button>)}
          </div>
          <p className="sub" style={{ marginTop: 10 }}>Every other browser logged in to this account is then logged out.</p>
        </form>
      ) : <p className="sub">To unlink one, log out and log in again first (with GitHub or Google if your account has one): it must be done within 15 minutes of logging in.</p>)}

      {kept && <p className="sub">{PROVIDERS[kept].label} stays linked: X or LinkedIn alone cannot prove that this account is yours. {cfg.passwords ? "Add a password" : "Link another account"} first to unlink it.</p>}

      {toLink.length > 0 && (<>
        <h2>Link another account</h2>
        {!proof ? <p>This cannot be read just now. Please try again in a few minutes.</p> : proof.may || ask ? (
          // one form, so that the password is typed once: the button pressed says which account
          <form method="post">
            <input type="hidden" name="mode" value="link" />
            {ask && <PasswordField />}
            <div style={{ display: "flex", flexDirection: "column", alignItems: "flex-start", gap: 10 }}>
              {toLink.map((id) => linkRefusal("link", id, true, [...has]) ? (
                <p key={id} className="sub" style={{ margin: 0 }}>{PROVIDERS[id].label}: link GitHub first.</p>
              ) : (
                <button key={id} type="submit" formAction={`/api/auth/${id}/start`} className={id === "github" ? "btn primary" : "btn"}>Link {PROVIDERS[id].label}</button>
              ))}
            </div>
          </form>
        ) : <p>To link {toLink.map((id) => PROVIDERS[id].label).join(", ").replace(/, ([^,]+)$/, " or $1")}, log out and log in again first (with GitHub or Google if your account has one): it must be done within 15 minutes of logging in.</p>}
        <p className="sub" style={{ marginTop: 10 }}>
          Each account is verified by logging in with it; nothing is typed. Only the account id, handle or name and picture address are kept.
        </p>
      </>)}

      {password && <AccountPassword me={password} />}
      <AccountMail session={me.idHash} github={Boolean(handle)} query={searchParams} />

      <h2>{out ? SIGN_OUT_ALL : "Log out"}</h2>
      {out && <p>This ends your logins on every browser and device, this one included.</p>}
      {out ? <SignOut everywhere /> : (
        <form method="post" action="/api/auth/logout">
          <div style={{ display: "flex", flexWrap: "wrap", gap: 10 }}>
            <button type="submit" className="btn">Log out</button>
            <button type="submit" name="all" value="1" className="btn">Log out everywhere</button>
          </div>
        </form>
      )}
      {ids.some((i) => i.provider === "x" || i.provider === "linkedin") && (
        <p className="sub" style={{ marginTop: 10 }}>If you logged in with X or LinkedIn, &quot;everywhere&quot; means the logins made the same way. To end all of them, log in with GitHub, Google or your password first.</p>
      )}
    </main>
  );
}
