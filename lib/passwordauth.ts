import "server-only";
import { deskCall, getLeaderboard2 } from "@/lib/db";
import { SESSION_TTL_S } from "@/lib/authcore";
import { clientIpOf } from "@/lib/deskthrottle";
import { addressOf, changeLimits, originOf, PASSWORD_MAX, providerLimits, verifyPassword, type Limit } from "@/lib/passwordcore";

/**
 * Accounts made of an identifier and a password: the database side (supabase/migrations/038_password_login.sql, through
 * oma_api like the other logins). The rules and the hashing are in lib/passwordcore.ts. On only with AUTH_PASSWORDS =
 * "1" (cloudflare.config.ts) and SESSION_SECRET (lib/authcore.ts authConfig).
 *
 * A failed call answers "unavailable": without the database there is no count of tries, so nobody is let in. Only the
 * call's name is logged, never its arguments or the database's message (it could quote a row).
 */
export type PwResult = { ok?: boolean; error?: string; retry_after?: number; account?: string | null; hash?: string | null; mail?: string; email?: string };

async function call<T extends { error?: string }>(fn: string, args: Record<string, unknown>): Promise<T> {
  try {
    return (await deskCall<T | null>(fn, args)) ?? ({ error: "unavailable" } as T);
  } catch {
    console.error("auth: password call failed", fn);
    return { error: "unavailable" } as T;
  }
}

const ttl = SESSION_TTL_S;

export const pwBegin = (identifier: string, limits: Limit[]) => call<PwResult>("auth_pw_begin", { identifier, limits });
export const pwFinish = (a: { identifier: string; hash: string; rehash: string | null; session: string | null; newSession: string; clear: string[]; back: string[] }) =>
  call<PwResult>("auth_pw_finish", { identifier: a.identifier, hash: a.hash, rehash: a.rehash, session: a.session, new_session: a.newSession, ttl, clear: a.clear, back: a.back });
export const pwCreate = (a: { addTo: string | null; identifier: string; hash: string; session: string | null; newSession: string; dayMax: number | null; from: string }) =>
  call<PwResult>("auth_pw_create", { day_max: a.dayMax, from: a.from, add_to: a.addTo, identifier: a.identifier, hash: a.hash, session: a.session, new_session: a.newSession, ttl });
export const pwChange = (a: { session: string; hash: string; newHash: string; newSession: string }) =>
  call<PwResult>("auth_pw_change", { session: a.session, hash: a.hash, new_hash: a.newHash, new_session: a.newSession, ttl });
/** (the tries are counted by the route, before) `known`: from a browser that signed in to this account before. */
export const pwForgot = (identifier: string, tokenHash: string, known: boolean) =>
  call<PwResult>("auth_pw_forgot", { identifier, token_hash: tokenHash, limits: [], known });
export const pwReset = (tokenHash: string, newHash: string, newSession: string) =>
  call<PwResult>("auth_pw_reset", { token_hash: tokenHash, new_hash: newHash, new_session: newSession, ttl });
/** Counts one try; null when allowed, else the error to show. */
export async function pwTake(limits: Limit[]): Promise<"unavailable" | "rate_limited" | null> {
  const r = await call<{ wait?: number; error?: string }>("auth_pw_take", { limits });
  return r.error || typeof r.wait !== "number" ? "unavailable" : r.wait > 0 ? "rate_limited" : null;
}

/** For its signed-in owner only: the account's identifier (null: no password), and whether one may be added now. */
export type PwAccount = { account: string; identifier: string | null; fresh: boolean; hash: string | null };
export async function pwAccount(session: string, withHash = false): Promise<PwAccount | null> {
  const r = await call<Partial<PwAccount> & { error?: string }>("auth_pw_account", { session, with_hash: withHash });
  return r.error || !r.account ? null : { account: r.account, identifier: r.identifier ?? null, fresh: r.fresh === true, hash: r.hash ?? null };
}

/** Where a request comes from, for the limits on messages (never the address itself). */
export const originOfRequest = (secret: string, req: Request): string => originOf(secret, addressOf(clientIpOf(req.headers)));

/** One more sign-in with a provider from this address: null when allowed, else the error to show. */
export const providerTake = (secret: string, req: Request) => pwTake(providerLimits(secret, addressOf(clientIpOf(req.headers))));

/**
 * The password typed to prove who is there, before a change of who can get in (a sign-in method, the email address): the
 * record it was checked against, null when none was typed (the database then wants a recent GitHub or Google sign-in:
 * 038 oma_auth_who), or why not. Tries are counted first, with the ones of changing the password.
 */
export async function passwordProof(secret: string, me: { idHash: string; account: { account: string } }, password: string): Promise<{ hash: string | null } | { error: "rate_limited" | "bad_password" | "unavailable" }> {
  if (!password) return { hash: null };
  const wait = await pwTake(changeLimits(secret, me.account.account));
  if (wait) return { error: wait };
  const own = await pwAccount(me.idHash, true);
  if (!own) return { error: "unavailable" };
  if (!own.hash || password.length > 4 * PASSWORD_MAX || !(await verifyPassword(password, own.hash))) return { error: "bad_password" };
  return { hash: own.hash };
}

/** The GitHub handles this site lists (the contributors' board, a read every page shares). None when it cannot be read. */
export async function listedHandles(): Promise<string[]> {
  try { return (await getLeaderboard2()).map((r) => r.handle).filter((h): h is string => typeof h === "string"); } catch { return []; }
}
