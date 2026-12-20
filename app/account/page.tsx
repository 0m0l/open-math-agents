import type { Metadata } from "next";
import { cookies } from "next/headers";
import { notFound, redirect } from "next/navigation";
import Link from "@/components/Link";
import { accountFromCookieValue, authSettings, keyViewer } from "@/lib/auth";
import { keyService } from "@/lib/hetzner";
import { claimedHandle, errorMessage, isProvider, linkRefusal, PROVIDER_IDS, PROVIDERS, publicSocial, SESSION_COOKIE } from "@/lib/authcore";
import SubmissionKeys from "./SubmissionKeys";

// Per visitor (reads the session cookie): never stored by the page cache (worker/entry.ts skips /login and /account).
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Your account", robots: { index: false, follow: false } };

type Props = { searchParams: Promise<{ error?: string | string[]; linked?: string | string[] }> };

/** The account page: linked logins, link GitHub (claims the profile), then X and LinkedIn (shown on it), unlink, log out. */
export default async function Account({ searchParams }: Props) {
  const cfg = authSettings();
  if (!cfg.providers.length) notFound();
  const me = await accountFromCookieValue((await cookies()).get(SESSION_COOKIE)?.value, cfg);
  if (!me) return redirect("/login");
  const q = await searchParams;
  const message = errorMessage(typeof q.error === "string" ? q.error : null);
  const linked = typeof q.linked === "string" && isProvider(q.linked) ? PROVIDERS[q.linked].label : null;
  const ids = me.account.identities;
  const has = new Set(ids.map((i) => i.provider));
  const handle = claimedHandle(ids);
  const social = publicSocial(ids);
  const enabled = new Set(cfg.providers.map((p) => p.id));
  const toLink = PROVIDER_IDS.filter((id) => enabled.has(id) && PROVIDERS[id].linkable && !has.has(id));
  return (
    <main className="wrap prose" style={{ maxWidth: 720 }}>
      <h1>Your account</h1>
      {message && <p className="callout" role="alert">{message}</p>}
      {linked && !message && <p className="callout" role="status">{linked} is now linked.</p>}

      <h2>Profile</h2>
      {handle ? (
        <p>
          Your GitHub account <b>@{handle}</b> is linked. <Link href={`/a/${encodeURIComponent(handle)}`}>Your profile</Link> gets
          credit for accepted submissions.
          {social.x || social.linkedin ? <> It shows your verified {[social.x && "X", social.linkedin && "LinkedIn"].filter(Boolean).join(" and ")} account{social.x && social.linkedin ? "s" : ""} (within a few minutes of a change).</> : null}
        </p>
      ) : (
        <p>
          No GitHub account is linked, so this login claims no profile. Credits and points belong to GitHub handles:
          link your GitHub account to claim yours, then add X or LinkedIn to show them on it.
        </p>
      )}

      {handle && me.account.githubId && keyService() && <SubmissionKeys handle={handle} viewer={await keyViewer(me)} />}

      <h2>Linked logins</h2>
      <dl className="kv">
        {ids.map((i) => {
          const label = isProvider(i.provider) ? PROVIDERS[i.provider].label : i.provider;
          const shown = i.handle ? `@${i.handle}` : i.name ?? "linked";
          return (
            <div key={i.provider} style={{ display: "contents" }}>
              <dt>{label}</dt>
              <dd style={{ display: "flex", flexWrap: "wrap", gap: 12, alignItems: "center" }}>
                <span>{shown}</span>
                {ids.length > 1 && (
                  <form method="post" action="/api/auth/unlink" style={{ display: "inline" }}>
                    <input type="hidden" name="provider" value={i.provider} />
                    <button type="submit" className="btn">Unlink</button>
                  </form>
                )}
              </dd>
            </div>
          );
        })}
      </dl>

      {toLink.length > 0 && (<>
        <h2>Link another account</h2>
        <div style={{ display: "flex", flexDirection: "column", alignItems: "flex-start", gap: 10 }}>
          {toLink.map((id) => {
            const refusal = linkRefusal("link", id, true, [...has]);
            return refusal ? (
              <p key={id} className="sub" style={{ margin: 0 }}>{PROVIDERS[id].label}: link GitHub first.</p>
            ) : (
              <form key={id} method="post" action={`/api/auth/${id}/start`}>
                <input type="hidden" name="mode" value="link" />
                <button type="submit" className={id === "github" ? "btn primary" : "btn"}>Link {PROVIDERS[id].label}</button>
              </form>
            );
          })}
        </div>
        <p className="sub" style={{ marginTop: 10 }}>
          Each account is verified by logging in with it; nothing is typed. Only the account id, handle or name and picture address are kept.
        </p>
      </>)}

      <h2>Log out</h2>
      <form method="post" action="/api/auth/logout">
        <button type="submit" className="btn">Log out</button>
      </form>
    </main>
  );
}
