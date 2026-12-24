/**
 * Log in with GitHub, Google, X or LinkedIn (docs/auth-setup.md): the pure part, no Workers imports and no imports at
 * all, so tests/auth.test.mjs runs it as is with node --test. lib/auth.ts reads the environment and the database;
 * app/api/auth/** are the route handlers.
 *
 * Credits, points and profiles stay keyed by GitHub handle. Signing in with any enabled provider gives an account; a
 * profile (/a/<handle>) is claimed only by linking a GitHub account through GitHub's own OAuth login, whose answer
 * names the handle: nobody types one. Once GitHub is linked, X and LinkedIn can be added the same way (verified by
 * their OAuth logins) and are shown on the public profile. Google, X or LinkedIn alone claim nothing.
 *
 * The flow is OAuth 2.0's authorization code flow: state (always) and PKCE S256 (every provider whose web flow takes
 * it: GitHub, Google, X; LinkedIn takes PKCE only from native apps, so its web flow relies on state and the client
 * secret), carried between /start and /callback in a short signed HttpOnly cookie. Google is read through OpenID
 * Connect (ID token, nonce checked), LinkedIn through its OpenID Connect userinfo endpoint, X through its v2 API
 * (users.read tweet.read), GitHub through its REST API. Only the provider's user id, handle or name and avatar URL are
 * kept: access tokens are dropped when the callback ends.
 */

export type ProviderId = "github" | "google" | "x" | "linkedin";
export const PROVIDER_IDS: readonly ProviderId[] = ["github", "google", "x", "linkedin"];

export type ProviderSpec = {
  id: ProviderId;
  label: string;
  /** OAUTH_<env>_CLIENT_ID and OAUTH_<env>_CLIENT_SECRET */
  env: string;
  authorize: string;
  token: string;
  scope: string;
  pkce: boolean;
  /** OpenID Connect ID token with a nonce (Google). */
  nonce: boolean;
  /** How the client authenticates at the token endpoint: form fields, or HTTP Basic (X's confidential clients). */
  tokenAuth: "post" | "basic";
  /** Can be added to a signed-in account from the account page (Google is a way to sign in only). */
  linkable: boolean;
};

export const PROVIDERS: Record<ProviderId, ProviderSpec> = {
  github: {
    id: "github", label: "GitHub", env: "GITHUB",
    authorize: "https://github.com/login/oauth/authorize", token: "https://github.com/login/oauth/access_token",
    // No scope: public profile data only (id, login, avatar).
    scope: "", pkce: true, nonce: false, tokenAuth: "post", linkable: true,
  },
  google: {
    id: "google", label: "Google", env: "GOOGLE",
    authorize: "https://accounts.google.com/o/oauth2/v2/auth", token: "https://oauth2.googleapis.com/token",
    scope: "openid profile", pkce: true, nonce: true, tokenAuth: "post", linkable: false,
  },
  x: {
    id: "x", label: "X", env: "X",
    authorize: "https://x.com/i/oauth2/authorize", token: "https://api.x.com/2/oauth2/token",
    scope: "users.read tweet.read", pkce: true, nonce: false, tokenAuth: "basic", linkable: true,
  },
  linkedin: {
    id: "linkedin", label: "LinkedIn", env: "LINKEDIN",
    authorize: "https://www.linkedin.com/oauth/v2/authorization", token: "https://www.linkedin.com/oauth/v2/accessToken",
    scope: "openid profile", pkce: false, nonce: false, tokenAuth: "post", linkable: true,
  },
};

export const isProvider = (s: unknown): s is ProviderId => typeof s === "string" && (PROVIDER_IDS as readonly string[]).includes(s);

// ---------------------------------------------------------------------------------------------------------------------
// Configuration: every provider is off unless its client id and secret are set, and nothing is on without SESSION_SECRET.

export type Env = Record<string, string | undefined>;
export type EnabledProvider = { id: ProviderId; clientId: string; clientSecret: string };
/** passwords: accounts made of an identifier and a password are on (AUTH_PASSWORDS = "1", lib/passwordauth.ts). */
export type AuthConfig = { secret: string; base: string; providers: EnabledProvider[]; passwords: boolean };

export const SESSION_SECRET_MIN = 32;

/** The enabled providers, in display order; none (login hidden everywhere) without a SESSION_SECRET of 32+ characters. */
export function authConfig(env: Env): AuthConfig {
  const secret = (env.SESSION_SECRET ?? "").trim();
  const base = (env.OAUTH_REDIRECT_BASE || env.NEXT_PUBLIC_SITE_URL || "https://lefttosolve.com").trim().replace(/\/+$/, "");
  if (secret.length < SESSION_SECRET_MIN) return { secret: "", base, providers: [], passwords: false };
  const providers: EnabledProvider[] = [];
  for (const id of PROVIDER_IDS) {
    const clientId = (env[`OAUTH_${PROVIDERS[id].env}_CLIENT_ID`] ?? "").trim();
    const clientSecret = (env[`OAUTH_${PROVIDERS[id].env}_CLIENT_SECRET`] ?? "").trim();
    if (clientId && clientSecret) providers.push({ id, clientId, clientSecret });
  }
  return { secret, base, providers, passwords: (env.AUTH_PASSWORDS ?? "").trim() === "1" };
}

/** Whether anyone can log in at all: a provider is configured, or passwords are on. */
export const authOn = (cfg: AuthConfig) => cfg.providers.length > 0 || cfg.passwords;

export const providerOf = (cfg: AuthConfig, id: string): EnabledProvider | null => cfg.providers.find((p) => p.id === id) ?? null;

/** The callback URL registered with each provider: <base>/api/auth/<provider>/callback (base: https://lefttosolve.com). */
export const redirectUri = (base: string, id: ProviderId) => `${base}/api/auth/${id}/callback`;

// ---------------------------------------------------------------------------------------------------------------------
// Encoding, randomness, hashing and HMAC (Web Crypto: the Workers runtime and Node 22 both have it).

const enc = new TextEncoder();

export function b64url(bytes: Uint8Array): string {
  let s = "";
  for (let i = 0; i < bytes.length; i++) s += String.fromCharCode(bytes[i]);
  return btoa(s).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
}

export function b64urlDecode(s: string) {
  if (!/^[A-Za-z0-9_-]*$/.test(s)) return null;
  const pad = s.replace(/-/g, "+").replace(/_/g, "/") + "===".slice((s.length + 3) % 4);
  let bin: string;
  try { bin = atob(pad); } catch { return null; }
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

/** n random bytes, base64url (32 bytes: 43 characters). */
export function randomToken(n = 32): string {
  return b64url(crypto.getRandomValues(new Uint8Array(n)));
}

export async function sha256Hex(s: string): Promise<string> {
  const d = new Uint8Array(await crypto.subtle.digest("SHA-256", enc.encode(s)));
  return Array.from(d, (b) => b.toString(16).padStart(2, "0")).join("");
}

/** PKCE (RFC 7636): a 43-character verifier and its S256 challenge. */
export async function pkcePair(): Promise<{ verifier: string; challenge: string }> {
  const verifier = randomToken(32);
  return { verifier, challenge: await pkceChallenge(verifier) };
}
export async function pkceChallenge(verifier: string): Promise<string> {
  return b64url(new Uint8Array(await crypto.subtle.digest("SHA-256", enc.encode(verifier))));
}

const hmacKey = (secret: string) =>
  crypto.subtle.importKey("raw", enc.encode(secret), { name: "HMAC", hash: "SHA-256" }, false, ["sign", "verify"]);

/** "<value>.<HMAC-SHA256(secret, purpose.value)>": the purpose keeps a value signed for one cookie out of the other. */
export async function sign(secret: string, purpose: string, value: string): Promise<string> {
  const mac = new Uint8Array(await crypto.subtle.sign("HMAC", await hmacKey(secret), enc.encode(`${purpose}.${value}`)));
  return `${value}.${b64url(mac)}`;
}

/** The value of a signed string, or null when the signature is not the secret's for this purpose (checked in constant time). */
export async function unsign(secret: string, purpose: string, signed: string | null | undefined): Promise<string | null> {
  if (!secret || !signed || signed.length > 4096) return null;
  const dot = signed.lastIndexOf(".");
  if (dot <= 0) return null;
  const value = signed.slice(0, dot);
  const mac = b64urlDecode(signed.slice(dot + 1));
  if (!mac || mac.length !== 32) return null;
  const ok = await crypto.subtle.verify("HMAC", await hmacKey(secret), mac, enc.encode(`${purpose}.${value}`));
  return ok ? value : null;
}

/** Constant-time comparison of two strings (the state from the query against the one in the signed cookie). */
export function sameString(a: string, b: string): boolean {
  if (typeof a !== "string" || typeof b !== "string" || a.length !== b.length) return false;
  let d = 0;
  for (let i = 0; i < a.length; i++) d |= a.charCodeAt(i) ^ b.charCodeAt(i);
  return d === 0;
}

// ---------------------------------------------------------------------------------------------------------------------
// Cookies. __Host- names: Secure, Path=/, no Domain (only this host can set or read them). HttpOnly, SameSite=Lax: sent
// on the provider's top-level redirect back to the callback, never on a cross-site POST.

export const SESSION_COOKIE = "__Host-lts_session";
export const FLOW_COOKIE = "__Host-lts_oauth";
export const SESSION_TTL_S = 7 * 24 * 3600;
export const FLOW_TTL_S = 10 * 60;

export function cookieHeader(name: string, value: string, maxAge: number): string {
  return `${name}=${value}; Path=/; Max-Age=${Math.max(0, Math.floor(maxAge))}; HttpOnly; Secure; SameSite=Lax`;
}
export const clearCookie = (name: string) => cookieHeader(name, "", 0);

/** One cookie's value from a Cookie header, or null. */
export function readCookie(header: string | null | undefined, name: string): string | null {
  if (!header) return null;
  for (const part of header.split(";")) {
    const i = part.indexOf("=");
    if (i > 0 && part.slice(0, i).trim() === name) return part.slice(i + 1).trim() || null;
  }
  return null;
}

/** A new session: the random token goes in the cookie (signed), only its SHA-256 goes in the database. */
export async function newSession(secret: string): Promise<{ token: string; cookie: string; idHash: string }> {
  const token = randomToken(32);
  return { token, cookie: cookieHeader(SESSION_COOKIE, await sign(secret, "session", token), SESSION_TTL_S), idHash: await sha256Hex(token) };
}

/** The database key (SHA-256 of the token) of the session a cookie names, or null when it is absent or not signed by us. */
export async function sessionIdHash(secret: string, cookieValue: string | null | undefined): Promise<string | null> {
  const token = await unsign(secret, "session", cookieValue);
  return token && /^[A-Za-z0-9_-]{43}$/.test(token) ? sha256Hex(token) : null;
}

// ---------------------------------------------------------------------------------------------------------------------
// The flow between /start and /callback: state, PKCE verifier, nonce, provider, mode, expiry, in a signed cookie.

export type Mode = "login" | "link";
/** a: for a link, the session that started it (its first 16 hex digits): the callback links to that login only. */
export type Flow = { p: ProviderId; m: Mode; s: string; v: string; n: string; e: number; a?: string };

export async function startFlow(secret: string, provider: ProviderId, mode: Mode, now = Date.now(), session: string | null = null):
  Promise<{ flow: Flow; challenge: string; cookie: string }> {
  const { verifier, challenge } = await pkcePair();
  const flow: Flow = { p: provider, m: mode, s: randomToken(32), v: verifier, n: randomToken(16), e: now + FLOW_TTL_S * 1000, ...(session ? { a: session.slice(0, 16) } : {}) };
  const value = b64url(enc.encode(JSON.stringify(flow)));
  return { flow, challenge, cookie: cookieHeader(FLOW_COOKIE, await sign(secret, "flow", value), FLOW_TTL_S) };
}

export type FlowError = "flow_missing" | "flow_invalid" | "flow_expired" | "state_mismatch" | "provider_mismatch";

/** The flow the callback continues, or why not: no cookie, bad signature, too old, another provider, state differs. */
export async function finishFlow(secret: string, cookieValue: string | null | undefined, state: string | null, provider: ProviderId, now = Date.now()):
  Promise<{ flow: Flow } | { error: FlowError }> {
  if (!cookieValue) return { error: "flow_missing" };
  const value = await unsign(secret, "flow", cookieValue);
  const bytes = value ? b64urlDecode(value) : null;
  if (!bytes) return { error: "flow_invalid" };
  let flow: Flow;
  try { flow = JSON.parse(new TextDecoder().decode(bytes)) as Flow; } catch { return { error: "flow_invalid" }; }
  if (!flow || !isProvider(flow.p) || (flow.m !== "login" && flow.m !== "link") || typeof flow.s !== "string" || typeof flow.v !== "string" || typeof flow.e !== "number") {
    return { error: "flow_invalid" };
  }
  if (now > flow.e) return { error: "flow_expired" };
  if (flow.p !== provider) return { error: "provider_mismatch" };
  if (!state || !sameString(state, flow.s)) return { error: "state_mismatch" };
  return { flow };
}

/** Whether a flow may finish for the session the browser has now: a link only for the login that started it. */
export const flowSession = (flow: Flow, session: string | null): boolean =>
  flow.m === "login" || (typeof flow.a === "string" && flow.a.length === 16 && session !== null && sameString(flow.a, session.slice(0, 16)));

/** The provider's authorization URL for this flow. `pick`: ask it to show its account picker instead of going on with the account
 * already open there (prompt=select_account, which GitHub and Google document; X and LinkedIn document no such thing). */
export function authorizeUrl(spec: ProviderSpec, clientId: string, redirect: string, flow: Flow, challenge: string, pick = false): string {
  const q = new URLSearchParams({ response_type: "code", client_id: clientId, redirect_uri: redirect, state: flow.s });
  if (spec.scope) q.set("scope", spec.scope);
  if (spec.pkce) { q.set("code_challenge", challenge); q.set("code_challenge_method", "S256"); }
  if (spec.nonce) q.set("nonce", flow.n);
  if (spec.id === "github") q.set("allow_signup", "true");
  if (pick && (spec.id === "github" || spec.id === "google")) q.set("prompt", "select_account");
  return `${spec.authorize}?${q}`;
}

/** The token request (code for access token): built here so the tests can check what is sent. */
export function tokenRequest(spec: ProviderSpec, p: EnabledProvider, redirect: string, code: string, flow: Flow): { url: string; init: RequestInit } {
  const body = new URLSearchParams({ grant_type: "authorization_code", code, redirect_uri: redirect });
  const headers: Record<string, string> = { "Content-Type": "application/x-www-form-urlencoded", Accept: "application/json" };
  if (spec.tokenAuth === "basic") {
    headers.Authorization = `Basic ${btoa(`${encodeURIComponent(p.clientId)}:${encodeURIComponent(p.clientSecret)}`)}`;
    body.set("client_id", p.clientId);
  } else {
    body.set("client_id", p.clientId);
    body.set("client_secret", p.clientSecret);
  }
  if (spec.pkce) body.set("code_verifier", flow.v);
  return { url: spec.token, init: { method: "POST", headers, body: body.toString() } };
}

// ---------------------------------------------------------------------------------------------------------------------
// Identities: what is kept of a provider's answer.

export type Identity = { provider: ProviderId; subject: string; handle: string | null; name: string | null; avatar: string | null };

export const GITHUB_HANDLE = /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$/;
export const X_HANDLE = /^[A-Za-z0-9_]{1,15}$/;
const SUBJECT = /^[A-Za-z0-9_.:-]{1,255}$/;

const cleanName = (v: unknown) => {
  if (typeof v !== "string") return null;
  // eslint-disable-next-line no-control-regex
  const s = v.replace(/[\u0000-\u001f\u007f]/g, "").trim().slice(0, 100);
  return s || null;
};
const cleanAvatar = (v: unknown) => (typeof v === "string" && /^https:\/\/[^\s"'<>]+$/.test(v) && v.length <= 500 ? v : null);
const subjectOf = (v: unknown) => {
  const s = typeof v === "number" && Number.isSafeInteger(v) && v > 0 ? String(v) : typeof v === "string" ? v : "";
  return SUBJECT.test(s) ? s : null;
};

/**
 * The identity in a provider's answer (GitHub /user, X /2/users/me's data, Google's ID token claims, LinkedIn's
 * userinfo), or null when it lacks a valid id, or a valid handle for GitHub and X. The handle is the provider's own
 * answer to an authenticated request: it is never taken from the visitor.
 */
export function identityFromProfile(provider: ProviderId, data: unknown): Identity | null {
  if (!data || typeof data !== "object") return null;
  const d = data as Record<string, unknown>;
  switch (provider) {
    case "github": {
      const subject = subjectOf(d.id);
      const handle = typeof d.login === "string" && GITHUB_HANDLE.test(d.login) ? d.login : null;
      return subject && handle ? { provider, subject, handle, name: cleanName(d.name), avatar: cleanAvatar(d.avatar_url) } : null;
    }
    case "x": {
      const subject = subjectOf(d.id);
      const handle = typeof d.username === "string" && X_HANDLE.test(d.username) ? d.username : null;
      return subject && handle ? { provider, subject, handle, name: cleanName(d.name), avatar: cleanAvatar(d.profile_image_url) } : null;
    }
    case "google":
    case "linkedin": {
      const subject = subjectOf(d.sub);
      return subject ? { provider, subject, handle: null, name: cleanName(d.name), avatar: cleanAvatar(d.picture) } : null;
    }
  }
  return null;
}

/** The claims of a JWT, unverified: only for an ID token received straight from the provider's token endpoint over TLS
 * (OpenID Connect Core 3.1.3.7), whose iss, aud, exp and nonce are then checked by idTokenClaims. */
export function decodeJwt(jwt: unknown): Record<string, unknown> | null {
  if (typeof jwt !== "string") return null;
  const parts = jwt.split(".");
  if (parts.length !== 3) return null;
  const bytes = b64urlDecode(parts[1]);
  if (!bytes) return null;
  try {
    const v = JSON.parse(new TextDecoder().decode(bytes));
    return v && typeof v === "object" && !Array.isArray(v) ? (v as Record<string, unknown>) : null;
  } catch {
    return null;
  }
}

export const GOOGLE_ISSUERS = ["https://accounts.google.com", "accounts.google.com"];

/** Google's ID token claims when issuer, audience (our client id), expiry and nonce (this flow's) all match; else null. */
export function idTokenClaims(jwt: unknown, clientId: string, nonce: string, now = Date.now()): Record<string, unknown> | null {
  const c = decodeJwt(jwt);
  if (!c) return null;
  const aud = Array.isArray(c.aud) ? c.aud : [c.aud];
  if (!GOOGLE_ISSUERS.includes(String(c.iss))) return null;
  if (!aud.includes(clientId)) return null;
  if (typeof c.exp !== "number" || c.exp * 1000 < now - 60_000) return null;
  if (typeof c.nonce !== "string" || !sameString(c.nonce, nonce)) return null;
  return c;
}

// ---------------------------------------------------------------------------------------------------------------------
// Rules: who may link what, what is claimed, what is shown. The database (supabase/migrations/030_social_login.sql,
// oma_auth_link) applies the same rules again inside its transaction.

export type LinkRefusal = "not_signed_in" | "not_linkable" | "needs_github";

/**
 * Whether a flow may start. Signing in: any enabled provider. Linking: a signed-in account; GitHub, X or LinkedIn only;
 * X and LinkedIn only once the account has GitHub (they are shown on the GitHub profile, so there must be one).
 */
export function linkRefusal(mode: Mode, provider: ProviderId, signedIn: boolean, accountProviders: readonly string[]): LinkRefusal | null {
  if (mode === "login") return null;
  if (!signedIn) return "not_signed_in";
  if (!PROVIDERS[provider].linkable) return "not_linkable";
  if (provider !== "github" && !accountProviders.includes("github")) return "needs_github";
  return null;
}

/** Why a login cannot be removed (null: it can, with the proof). The last GitHub, Google or password login stays, because
 * what is left must be able to prove again who is there. The database applies the same rule (038 oma_auth_link_remove). */
export function unlinkRefusal(provider: string, accountProviders: readonly string[], hasPassword: boolean): "last_identity" | "last_proof" | null {
  const left = accountProviders.filter((p) => p !== provider);
  if (hasPassword) return null;
  if (!left.length) return "last_identity";
  return (provider === "github" || provider === "google") && !left.some((p) => p === "github" || p === "google") ? "last_proof" : null;
}

export type StoredIdentity = { provider: string; handle: string | null; name: string | null; avatar_url?: string | null };

/** The GitHub handle an account claims: only a GitHub identity's (which only GitHub's OAuth answer can create), else null. */
export function claimedHandle(ids: readonly StoredIdentity[]): string | null {
  const g = ids.find((i) => i.provider === "github");
  return g && g.handle && GITHUB_HANDLE.test(g.handle) ? g.handle : null;
}

export type Social = { x: string | null; linkedin: string | null };

/** What the public profile shows: X and LinkedIn, only for an account that claims a GitHub handle. */
export function publicSocial(ids: readonly StoredIdentity[]): Social {
  if (!claimedHandle(ids)) return { x: null, linkedin: null };
  const x = ids.find((i) => i.provider === "x")?.handle ?? null;
  const li = ids.find((i) => i.provider === "linkedin")?.name ?? null;
  return { x: x && X_HANDLE.test(x) ? x : null, linkedin: li ? li.slice(0, 100) : null };
}

/** The database's answer for a profile (oma_auth_social), cleaned: anything unexpected shows nothing. */
export function socialFromDb(v: unknown): Social {
  const d = (v && typeof v === "object" ? v : {}) as Record<string, unknown>;
  const x = typeof d.x === "string" && X_HANDLE.test(d.x) ? d.x : null;
  const linkedin = cleanName(d.linkedin);
  return { x, linkedin };
}

// ---------------------------------------------------------------------------------------------------------------------
// CSRF: the routes that change state (start, unlink, logout) are POSTs from this site's own pages.

/** True when a POST comes from this site: its Origin is the request's own, or (no Origin) the browser says same-origin. */
export function sameOrigin(requestUrl: string, origin: string | null, fetchSite: string | null): boolean {
  let own: string;
  try { own = new URL(requestUrl).origin; } catch { return false; }
  if (origin) return origin === own;
  return fetchSite === "same-origin";
}

// ---------------------------------------------------------------------------------------------------------------------
// Messages for /login?error= and /account?error=

export const ERRORS: Record<string, string> = {
  denied: "The login was cancelled at the provider.",
  flow_missing: "The login took too long or cookies are blocked. Please try again.",
  flow_invalid: "The login could not be verified. Please try again.",
  flow_expired: "The login took more than 10 minutes. Please try again.",
  state_mismatch: "The login could not be verified (state mismatch). Please try again.",
  provider_mismatch: "The login could not be verified. Please try again.",
  provider_error: "The provider did not complete the login. Please try again later.",
  bad_identity: "The provider's answer did not include a usable account id.",
  not_signed_in: "Log in first, then link your other accounts.",
  not_linkable: "That account type can be used to log in, not linked.",
  needs_github: "Link your GitHub account first: X and LinkedIn are shown on your GitHub profile page.",
  linked_elsewhere: "That account is already linked to another login on this site. Log out, then log in with it: that is where your profile is.",
  link_session: "You logged in or out while linking. Please try again.",
  provider_taken: "Another account of that type is already linked. Unlink it first.",
  last_identity: "This is the only way to log in to this account, so it cannot be unlinked.",
  last_proof: "This login stays: X or LinkedIn alone cannot prove that an account is yours. Add another way to log in first.",
  not_linked: "That account is not linked.",
  unavailable: "The site could not reach its database. Please try again in a minute.",
  forbidden: "That request did not come from this site.",
  // identifier and password (app/api/auth/password): one sentence for a wrong password and an unknown identifier
  bad_login: "That identifier and password do not match an account.",
  bad_password: "The password is not right. Nothing was changed.",
  rate_limited: "Too many tries. Please wait 15 minutes, or log in from a browser you have used here before, or with a linked account.",
  too_many: "Too many requests from your network. Please try again in an hour.",
  identifier_form: "An identifier has 4 to 40 characters: letters without accents, digits, dots, hyphens and underscores, starting and ending with a letter or a digit. It is not an email address.",
  identifier_taken: "That identifier is already in use. Please choose another.",
  identifier_reserved: "That identifier is reserved. Please choose another.",
  identifier_known: "That is the GitHub handle of a contributor. If it is yours, log in with GitHub; otherwise choose another identifier.",
  password_short: "The password needs at least 10 characters.",
  password_long: "The password can have at most 128 characters.",
  password_common: "That password is too easy to guess. A few unrelated words make a good one.",
  password_differs: "The two new passwords are not the same.",
  password_same: "The new password is the same as the current one.",
  has_password: "This account already has a password.",
  login_again: "Nothing was changed. To add or remove a way to log in, log out and log in again first (with GitHub or Google, or the one login your account has): it must be done within 15 minutes of logging in. If your account has a password, type it instead.",
  bad_email: "The account is ready, but that email address was not accepted. You can add one from your account page.",
  email_form: "That does not look like an email address. Correct it or leave it empty.",
  too_many_links: "Too many links were asked for. Use one you already have, or try again later: in an hour, or tomorrow if you have asked several times today.",
  mail_full: "The site cannot send more messages today. Please try again tomorrow, or log in with a linked account.",
  reset_invalid: "That link has expired or was already used. Please ask for a new one.",
};
export const errorMessage = (code: string | null | undefined) => (code && Object.hasOwn(ERRORS, code) && ERRORS[code]) || (code ? "Something went wrong. Please try again." : null);
