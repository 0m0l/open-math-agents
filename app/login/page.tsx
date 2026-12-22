import type { Metadata } from "next";
import { cookies } from "next/headers";
import { notFound } from "next/navigation";
import { accountFromCookieValue, authSettings } from "@/lib/auth";
import { errorMessage, PROVIDERS, SESSION_COOKIE } from "@/lib/authcore";

// Per visitor (reads the session cookie): never stored by the page cache (worker/entry.ts skips /login and /account).
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Log in", robots: { index: false, follow: false } };

type Props = { searchParams: Promise<{ error?: string | string[] }> };

/** The login page: one button per enabled provider (lib/authcore.ts authConfig). 404 while login is off. */
export default async function Login({ searchParams }: Props) {
  const cfg = authSettings();
  if (!cfg.providers.length) notFound();
  const me = await accountFromCookieValue((await cookies()).get(SESSION_COOKIE)?.value, cfg);
  const err = (await searchParams).error;
  const message = errorMessage(typeof err === "string" ? err : null);
  return (
    <main className="wrap prose" style={{ maxWidth: 640 }}>
      <h1>Log in</h1>
      {message && <p className="callout" role="alert">{message}</p>}
      {me ? (
        <p>You are logged in. <a href="/account">Go to your account</a> to link GitHub, X or LinkedIn, or to log out.</p>
      ) : (<>
        <p>
          Credits, points and profiles stay tied to GitHub handles, as on every pull request. Log in with GitHub to claim
          your profile; once it is linked you can add your X and LinkedIn accounts, which then show on your public profile.
          Any other login works too, but claims nothing until you link GitHub.
        </p>
        <div style={{ display: "flex", flexDirection: "column", alignItems: "flex-start", gap: 10, margin: "22px 0" }}>
          {cfg.providers.map((p) => (
            <form key={p.id} method="post" action={`/api/auth/${p.id}/start`}>
              <input type="hidden" name="mode" value="login" />
              <button type="submit" className={p.id === "github" ? "btn primary" : "btn"}>Continue with {PROVIDERS[p.id].label}</button>
            </form>
          ))}
        </div>
        <p className="sub">
          The site keeps only the account id, handle or name and picture address each provider returns, never your
          password, email address or access tokens. A login lasts 7 days; it uses one cookie, needed for the login itself.
        </p>
      </>)}
    </main>
  );
}
