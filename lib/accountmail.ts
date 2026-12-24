import "server-only";
import { env } from "cloudflare:workers";
import { deskAside, deskOnline, deskRpc } from "@/lib/db";
import { CREDITED_PAGE, CREDITED_SQL, mergeCredited, mailConfig, mailer, sha256Hex, TOKEN, type Credited, type MailConfig, type Outgoing, type RemoveResult, type RunReport, type SaveResult, type Who } from "@/lib/mailcore";

/**
 * The site's emails, the Worker side: the settings, Cloudflare's EMAIL binding, the database (oma_api mail_*,
 * supabase/migrations/041_account_mail.sql and 046_mail_pull_requests.sql) and the queue (SUBMISSIONS, read only). The rules and
 * the words are in lib/mailcore.ts, the setup in docs/account-mail.md.
 *
 * Off unless configured: MAIL_ENABLED "1", MAIL_FROM and the EMAIL binding (cloudflare.config.ts). While off nothing is
 * sent, stored or asked of the database, and the pages and routes answer 404.
 */
type Row = { seq: number; path: string; state: string; at: string };
type Bindings = { EMAIL?: { send(m: Outgoing): Promise<{ messageId?: string }> };
  SUBMISSIONS?: { prepare(sql: string): { bind(...v: unknown[]): { all<T>(): Promise<{ results: T[] }> } } } };
const bound = () => env as unknown as Bindings;

export function mailSettings(): MailConfig {
  const c = mailConfig(env as unknown as Record<string, unknown>);
  const there = Boolean(bound().EMAIL) && deskOnline;
  return { ...c, on: c.on && there, accepted: c.accepted && there && Boolean(bound().SUBMISSIONS) };
}
/** True when mail can really be sent. */
export const mailReady = (): boolean => mailSettings().on;
/** The links of messages already sent: open while mail is on, or MAIL_ENABLED is "links" (sending stopped, links kept). */
export const mailLinksOpen = (): boolean => mailSettings().links && deskOnline;

const db = <T,>(fn: string, args: Record<string, unknown>) => deskRpc<T>(fn, args, 8000);
const make = () => mailer({ cfg: mailSettings(), db, credited: creditedSince, send: (m) => bound().EMAIL!.send(m), log: (e) => console.error(e) });

/** Store `email` as the unconfirmed address of `who`'s account and send its confirmation link, the confirmed address told
 * first. `who`: the session, and the password record just checked unless the session is a new GitHub or Google sign-in
 * (else "login_again"). Never throws. */
export const saveEmail = (who: Who, email: string): Promise<SaveResult> => make().saveEmail(who, email);
/** Forget the address of `who`'s account, that address told first. Never throws. */
export const removeEmail = (who: Who): Promise<RemoveResult> => make().removeEmail(who);
/** What the database may count a warning against, or null while mail is off (nobody is then told of a new sign-in method). */
export const mailRoom = (): number | null => (mailReady() ? mailSettings().dailyMax : null);
/** Tell the account's address that `what` can now open the account, or no longer can (the message `mail` opened by the database). Never throws. */
export const tellLogin = (mail: string, to: string, what: string, how: "added" | "removed"): Promise<boolean> => make().tellLogin(mail, to, what, how);
/** Send the reset link to the account's confirmed address; none: nothing is sent, false. Never throws, never logs either. */
export const sendPasswordReset = (accountId: string, link: string, asked: { from: string; known: boolean }): Promise<boolean> => make().sendPasswordReset(accountId, link, asked);
/** Whether a reset can still leave today, for anybody; null: the database did not answer. */
export async function resetsHaveRoom(): Promise<boolean | null> {
  try { return (await db<{ ok?: boolean }>("mail_room", { day_max: mailSettings().dailyMax, key: null }))?.ok === true; } catch { return failed("room"); }
}

/** `hidden`: the addresses are given with their first letter and domain only (a session not opened with GitHub, Google or the password). */
export type MailState = { email: string | null; pending: string | null; hidden: boolean; accepted: boolean; wanted?: boolean; recent: boolean; password: boolean; signin: boolean };
/** What the account page shows its owner (`session`: its SHA-256), or null (the database did not answer). Read at each view of the
 * person's page, folded or not: outside the desk's breaker, so that a slow answer pauses nobody's agent. */
export async function mailState(session: string): Promise<MailState | null> {
  try { return await deskAside<MailState | null>("mail_state", { session }, 4000); } catch { return failed("state"); }
}
export async function setAccepted(accountId: string, on: boolean): Promise<boolean> {
  try { return (await db<{ ok?: boolean }>("mail_accepted", { account: accountId, on }))?.ok === true; } catch { return failed("accepted") ?? false; }
}
/** Asked for together with an address: the "accepted" emails start when it is confirmed. */
export async function wantAccepted(accountId: string, on: boolean): Promise<void> {
  try { await db("mail_want", { account: accountId, on }); } catch { failed("want"); }
}
/** Uses a confirmation token (once); "unavailable": the database did not answer, the link still works. */
export async function confirmEmail(token: unknown): Promise<"ok" | "invalid" | "unavailable"> {
  return useToken("mail_confirm", token);
}
/** Turns the "proof accepted" emails off for the account a message was sent to. The same link works again, harmlessly. */
export async function unsubscribe(token: unknown): Promise<"ok" | "invalid" | "unavailable"> {
  return useToken("mail_unsubscribe", token);
}
async function useToken(fn: string, token: unknown): Promise<"ok" | "invalid" | "unavailable"> {
  if (typeof token !== "string" || !TOKEN.test(token)) return "invalid";
  try { return (await db<{ ok?: boolean }>(fn, { token: await sha256Hex(token) }))?.ok === true ? "ok" : "invalid"; } catch { failed(fn); return "unavailable"; }
}
/** (the error itself is not logged: a database error can quote the row, address included) */
function failed(at: string): null {
  console.error({ event: "mail_error", at });
  return null;
}

/** The cron's step (worker/entry.ts scheduled, every minute); returns at once while the job is off. */
export async function runAcceptedMail(): Promise<RunReport | null> {
  if (mailSettings().on && new Date().getUTCMinutes() % 10 === 0) await make().watchRoom();
  if (!mailSettings().accepted) return null;
  const r = await make().runAccepted();
  if (r.accounts) console.log({ event: "mail_accepted_run", ...r });
  return r;
}

/** What the job tells about: the files sent through the site and the pull requests, both once their credit is recorded. */
async function creditedSince(handle: string, since: string, cursor: string) {
  const [site, prs] = await Promise.all([
    siteCredited(handle, since, cursor),
    db<Credited[]>("mail_prs", { handle, since, cursor, limit: CREDITED_PAGE }),
  ]);
  return mergeCredited(site, { items: prs, more: prs.length >= CREDITED_PAGE });
}
const PAGES = 4;
async function siteCredited(handle: string, since: string, cursor: string): Promise<{ items: Credited[]; more: boolean }> {
  const items: Credited[] = [], iso = (s: string) => new Date(s).toISOString(); // (the queue's own format: compared as text)
  const received = new Date(Date.parse(cursor) - 60 * 86400_000).toISOString();
  let at = iso(cursor), seq = 0;
  for (let i = 0; i < PAGES; i++) {
    const { results } = await bound().SUBMISSIONS!.prepare(CREDITED_SQL).bind(handle, received, iso(since), at, seq).all<Row>();
    for (const r of results) items.push({ seq: Number(r.seq), path: r.path, on_main: r.state === "landed", at: r.at });
    if (results.length < CREDITED_PAGE) return { items, more: false };
    ({ at, seq } = results[results.length - 1]);
  }
  return { items, more: true };
}
