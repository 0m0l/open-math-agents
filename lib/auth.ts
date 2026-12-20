import "server-only";
import { deskCall, deskOnline } from "@/lib/db";
import {
  authConfig, claimedHandle, decodeJwt, idTokenClaims, identityFromProfile, PROVIDERS, readCookie, redirectUri, sessionIdHash,
  socialFromDb, tokenRequest, SESSION_COOKIE, type AuthConfig, type EnabledProvider, type Flow, type Identity, type Social,
  type StoredIdentity,
} from "@/lib/authcore";

/**
 * Log in with GitHub, Google, X or LinkedIn: the Worker side (environment, provider calls, database). The rules and
 * the crypto are in lib/authcore.ts; the setup is in docs/auth-setup.md.
 *
 * Off unless configured: SESSION_SECRET plus OAUTH_<PROVIDER>_CLIENT_ID and _CLIENT_SECRET (Worker secrets), and the
 * desk's database (sessions and linked accounts live in Supabase, supabase/migrations/030_social_login.sql). With none
 * set there is no Log in link, /login and /account answer 404 and the routes under /api/auth answer 404.
 */
export function authSettings(): AuthConfig {
  const cfg = authConfig(process.env as Record<string, string | undefined>);
  return deskOnline ? cfg : { ...cfg, secret: "", providers: [] };
}

export const authEnabled = () => authSettings().providers.length > 0;

export type Account = { account: string; identities: StoredIdentity[]; githubId?: number };

type DbAccount = { account?: string; identities?: StoredIdentity[]; github_id?: string | null; error?: string };

/** Separate from the public submission API. Never forward a user cookie or follow a redirect with this credential. */
export function enrollmentSettings() {
  const origin = process.env.OMA_HETZNER_ORIGIN, key = process.env.OMA_ENROLLMENT_KEY;
  if (!origin || !key || !/^[0-9a-f]{64}$/.test(key)) return null;
  try {
    const url = new URL(origin);
    if (url.protocol === "https:" && url.origin === origin) return { url: `${origin}/internal/keys`, key };
  } catch { /* leave key management disabled */ }
  return null;
}

/** The signed-in account of a Cookie header (null: not signed in, or the session expired or was ended). */
export async function accountFromCookies(cookieHeader: string | null | undefined, cfg = authSettings()): Promise<{ idHash: string; account: Account } | null> {
  if (!cfg.providers.length) return null;
  const idHash = await sessionIdHash(cfg.secret, readCookie(cookieHeader, SESSION_COOKIE));
  if (!idHash) return null;
  return accountOfSession(idHash);
}

export async function accountFromCookieValue(value: string | null | undefined, cfg = authSettings()): Promise<{ idHash: string; account: Account } | null> {
  if (!cfg.providers.length) return null;
  const idHash = await sessionIdHash(cfg.secret, value);
  return idHash ? accountOfSession(idHash) : null;
}

async function accountOfSession(idHash: string): Promise<{ idHash: string; account: Account } | null> {
  try {
    const r = await deskCall<DbAccount>("auth_session", { id_hash: idHash });
    if (!r || r.error || !r.account) return null;
    // Older databases omit github_id. Keep sign-in working and key management off until migration 036.
    const id = typeof r.github_id === "string" && /^[1-9][0-9]*$/.test(r.github_id) ? Number(r.github_id) : NaN;
    return { idHash, account: { account: r.account, identities: Array.isArray(r.identities) ? r.identities : [],
      ...(Number.isSafeInteger(id) ? { githubId: id } : {}) } };
  } catch (e) {
    console.error("auth: session read failed", e);
    return null;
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

export type LinkResult = { ok?: boolean; account?: string; identities?: StoredIdentity[]; error?: string };

/**
 * Signs in (mode login: the identity's account, or a new one) or links the identity to the signed-in account (mode
 * link), and replaces the request's session by a new one; the database applies the rules (oma_auth_link).
 */
export async function linkIdentity(mode: Flow["m"], currentIdHash: string | null, newIdHash: string, ttl: number, id: Identity): Promise<LinkResult> {
  try {
    return await deskCall<LinkResult>("auth_link", {
      mode, session: currentIdHash, new_session: newIdHash, ttl,
      provider: id.provider, subject: id.subject, handle: id.handle, name: id.name, avatar: id.avatar,
    });
  } catch (e) {
    console.error("auth: link failed", e);
    return { error: "unavailable" };
  }
}

export async function unlinkIdentity(idHash: string, provider: string): Promise<LinkResult> {
  try {
    return await deskCall<LinkResult>("auth_unlink", { session: idHash, provider });
  } catch (e) {
    console.error("auth: unlink failed", e);
    return { error: "unavailable" };
  }
}

export async function endSession(idHash: string): Promise<void> {
  try { await deskCall("auth_logout", { id_hash: idHash }); } catch (e) { console.error("auth: logout failed", e); }
}

export { claimedHandle };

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
