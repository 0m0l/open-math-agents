import "server-only";
import { deskAside, deskCall, deskOnline } from "@/lib/db";
import {
  authConfig, authOn, claimedHandle, decodeJwt, idTokenClaims, identityFromProfile, PROVIDERS, readCookie, redirectUri, sessionIdHash,
  socialFromDb, tokenRequest, SESSION_COOKIE, type AuthConfig, type EnabledProvider, type Flow, type Identity, type Social,
  type StoredIdentity,
} from "@/lib/authcore";

/**
 * Log in with GitHub, Google, X or LinkedIn: the Worker side (environment, provider calls, database). The rules and
 * the crypto are in lib/authcore.ts; the setup is in docs/auth-setup.md.
 *
 * Off unless configured: SESSION_SECRET plus OAUTH_<PROVIDER>_CLIENT_ID and _CLIENT_SECRET (Worker secrets), and the
 * desk's database (sessions and linked accounts live in Supabase, supabase/migrations/030_social_login.sql). With none
 * set (and AUTH_PASSWORDS not "1", lib/passwordauth.ts) there is no Log in link, /login and /account answer 404 and the routes under /api/auth answer 404.
 */
export function authSettings(): AuthConfig {
  const cfg = authConfig(process.env as Record<string, string | undefined>);
  return deskOnline ? cfg : { ...cfg, secret: "", providers: [], passwords: false };
}

export const authEnabled = () => authOn(authSettings());

export type Account = { account: string; identities: StoredIdentity[] };

type DbAccount = { account?: string; identities?: StoredIdentity[]; error?: string };

/** The signed-in account of a Cookie header (null: not signed in, or the session expired or was ended). */
export async function accountFromCookies(cookieHeader: string | null | undefined, cfg = authSettings()): Promise<{ idHash: string; account: Account } | null> {
  if (!authOn(cfg)) return null;
  const idHash = await sessionIdHash(cfg.secret, readCookie(cookieHeader, SESSION_COOKIE));
  if (!idHash) return null;
  return accountOfSession(idHash);
}

export async function accountFromCookieValue(value: string | null | undefined, cfg = authSettings()): Promise<{ idHash: string; account: Account } | null> {
  if (!authOn(cfg)) return null;
  const idHash = await sessionIdHash(cfg.secret, value);
  return idHash ? accountOfSession(idHash) : null;
}

type Me = { idHash: string; account: Account };
/** As accountFromCookieValue, and `unread`: the cookie is one of ours but the database did not answer, so the login may well be open. Nobody
 * is let in on that: a page only says so, instead of showing a log in button to somebody who is logged in. */
export async function sessionFromCookieValue(value: string | null | undefined, cfg = authSettings()): Promise<{ me: Me | null; unread: boolean }> {
  const idHash = authOn(cfg) ? await sessionIdHash(cfg.secret, value) : null;
  return idHash ? readSession(idHash) : { me: null, unread: false };
}

const accountOfSession = async (idHash: string): Promise<Me | null> => (await readSession(idHash)).me;
/** As sessionFromCookieValue, of a Cookie header: for the routes whose answer says whether somebody is logged in. */
export const sessionFromCookies = (cookieHeader: string | null | undefined, cfg = authSettings()) => sessionFromCookieValue(readCookie(cookieHeader, SESSION_COOKIE), cfg);
async function readSession(idHash: string): Promise<{ me: Me | null; unread: boolean }> {
  try {
    const r = await deskCall<DbAccount>("auth_session", { id_hash: idHash });
    if (!r || r.error || !r.account) return { me: null, unread: false };
    return { me: { idHash, account: { account: r.account, identities: Array.isArray(r.identities) ? r.identities : [] } }, unread: false };
  } catch {
    console.error("auth: session read failed"); // (the call only, never the database's answer: it could quote a row)
    return { me: null, unread: true };
  }
}

/** Code for tokens, tokens for the identity. The tokens are used here and dropped: nothing of them is stored. */
export async function identityFromCode(cfg: AuthConfig, p: EnabledProvider, code: string, flow: Flow): Promise<Identity | null> {
  const spec = PROVIDERS[p.id];
  const { url, init } = tokenRequest(spec, p, redirectUri(cfg.base, p.id), code, flow);
  const res = await fetch(url, { ...init, signal: AbortSignal.timeout(10_000) });
  if (!res.ok) {
    console.error("auth: token exchange failed", p.id, res.status);
    return null;
  }
  const tok = (await res.json().catch(() => null)) as { access_token?: unknown; id_token?: unknown } | null;
  const access = typeof tok?.access_token === "string" ? tok.access_token : null;
  if (p.id === "google") {
    // OpenID Connect: the ID token came straight from Google's token endpoint over TLS; issuer, audience, expiry and
    // this flow's nonce are checked (lib/authcore.ts idTokenClaims).
    const claims = idTokenClaims(tok?.id_token, p.clientId, flow.n);
    if (!claims) {
      console.error("auth: Google ID token rejected", decodeJwt(tok?.id_token) ? "claims" : "format");
      return null;
    }
    return identityFromProfile("google", claims);
  }
  if (!access) return null;
  const get = (u: string) => fetch(u, {
    headers: { Authorization: `Bearer ${access}`, Accept: "application/json", "User-Agent": "lefttosolve.com" },
    signal: AbortSignal.timeout(10_000),
  });
  if (p.id === "github") {
    const r = await get("https://api.github.com/user");
    return r.ok ? identityFromProfile("github", await r.json().catch(() => null)) : null;
  }
  if (p.id === "x") {
    const r = await get("https://api.x.com/2/users/me?user.fields=profile_image_url");
    const body = r.ok ? ((await r.json().catch(() => null)) as { data?: unknown } | null) : null;
    return identityFromProfile("x", body?.data);
  }
  // LinkedIn: OpenID Connect userinfo (sub, name, picture)
  const r = await get("https://api.linkedin.com/v2/userinfo");
  return r.ok ? identityFromProfile("linkedin", await r.json().catch(() => null)) : null;
}

export type LinkResult = { ok?: boolean; account?: string; identities?: StoredIdentity[]; error?: string; mail?: string; email?: string };

/**
 * Signs in (mode login: the identity's account, or a new one) or links the identity to the signed-in account (mode
 * link), and replaces the request's session by a new one; the database applies the rules (oma_auth_link). A link needs the
 * proof kept by askLink (038 oma_auth_link_add). `dayMax`: mail is on, `from`: where this was asked from (its limits); the answer then names the message for the account's
 * address (`mail`, `email`), which the caller sends.
 */
export async function linkIdentity(mode: Flow["m"], currentIdHash: string | null, newIdHash: string, ttl: number, id: Identity, dayMax: number | null = null, from: string | null = null): Promise<LinkResult> {
  try {
    return await deskCall<LinkResult>(mode === "link" ? "auth_link_add" : "auth_link", {
      ...(mode === "link" ? { day_max: dayMax, from } : { mode }), session: currentIdHash, new_session: newIdHash, ttl,
      provider: id.provider, subject: id.subject, handle: id.handle, name: id.name, avatar: id.avatar,
    });
  } catch {
    console.error("auth: link failed");
    return { error: "unavailable" };
  }
}

/** What the account page says next to "Link" and "Unlink": `may`, nothing more is asked now; `password`, the account has one to ask for. Read
 * at each view of the person's page: outside the desk's breaker (lib/db.ts deskAside), so that a slow answer pauses nobody's agent. */
export async function linkState(idHash: string): Promise<{ may: boolean; password: boolean } | null> {
  try { return await deskAside<{ may: boolean; password: boolean } | null>("auth_link_state", { session: idHash }, 4000); } catch { console.error("auth: link state failed"); return null; }
}
/** Before leaving for the provider: keeps the proof that this session may add `provider` (`hash`: the password record just
 * checked, or null), for 10 minutes and once. Null when it may, else the error to show. */
export async function askLink(idHash: string, provider: string, hash: string | null): Promise<string | null> {
  try {
    const r = await deskCall<{ ok?: boolean; error?: string } | null>("auth_link_ask", { session: idHash, provider, hash });
    return r?.ok ? null : r?.error ?? "unavailable";
  } catch { console.error("auth: link proof failed"); return "unavailable"; }
}

/** Removes a login from the account: the same proof as for adding one (`hash`: the password record just checked, or null), and
 * never the last one that can give that proof (038 oma_auth_link_remove). Every other session of the account ends. */
export async function unlinkIdentity(idHash: string, provider: string, hash: string | null, dayMax: number | null, from: string): Promise<LinkResult> {
  try {
    return await deskCall<LinkResult>("auth_link_remove", { session: idHash, hash, provider, passwords: authSettings().passwords, day_max: dayMax, from });
  } catch {
    console.error("auth: unlink failed");
    return { error: "unavailable" };
  }
}

/** Ends every session of the account, this one included. "gone": this one had already ended, so its account is not known any more. */
export async function endAllSessions(idHash: string): Promise<"ended" | "gone" | "failed"> {
  try {
    const r = await deskCall<{ ok?: boolean } | null>("auth_logout_all", { session: idHash });
    return r?.ok === true ? "ended" : r?.ok === false ? "gone" : "failed";
  } catch { console.error("auth: logout failed"); return "failed"; }
}

/** Ends one session (one already ended is fine); false when the database did not say so. */
export async function endSession(idHash: string): Promise<boolean> {
  try { return (await deskCall<{ ok?: boolean } | null>("auth_logout", { id_hash: idHash }))?.ok === true; } catch { console.error("auth: logout failed"); return false; }
}

export { authOn, claimedHandle };

// The profile page's X and LinkedIn (verified accounts of whoever linked this GitHub handle). A read shared for 5
// minutes per data centre like the profile itself; nothing is asked while login is off. A failed read (the migration
// not applied yet) is not asked again for 10 minutes by this isolate.
let socialDownUntil = 0;
const NONE: Social = { x: null, linkedin: null };
export async function socialLinks(handle: string): Promise<Social> {
  if (!authEnabled() || Date.now() < socialDownUntil) return NONE;
  try {
    return socialFromDb(await deskCall<unknown>("auth_social", { handle: handle.toLowerCase() }, 300));
  } catch {
    socialDownUntil = Date.now() + 600_000;
    return NONE;
  }
}

/** 303 See Other to a page of the site (absolute, on the configured base), setting the given cookies; never cached. */
export function seeOther(cfg: AuthConfig, path: string, cookies: string[] = []): Response {
  const headers = new Headers({ Location: path.startsWith("https://") ? path : `${cfg.base}${path}`, "Cache-Control": "no-store" });
  for (const c of cookies) headers.append("Set-Cookie", c);
  return new Response(null, { status: 303, headers });
}

export const notFound = () => new Response("Not found\n", { status: 404, headers: { "Content-Type": "text/plain; charset=utf-8", "Cache-Control": "no-store" } });
