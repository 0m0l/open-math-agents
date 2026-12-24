/**
 * The site's emails (docs/account-mail.md): the pure part, no Workers imports, so tests/mail.test.mjs runs it as is with
 * node --test and a fake sender. lib/accountmail.ts gives it the binding, the database and the settings.
 *
 * Four messages: confirm your address, your address is being changed (to the old one), reset your password, your proof is
 * accepted. The limits, the single use of the
 * tokens and "once per proof" are the database's (supabase/migrations/041_account_mail.sql), inside its transactions.
 *
 * The links that open something (confirm, reset) carry their token after a "#": a browser never sends that part, so no
 * request, log or Referer holds it. The page's own script hands it to the form (components/LinkToken.tsx).
 */

// ---------------------------------------------------------------------------------------------------------------------
// Settings. Off unless MAIL_ENABLED is "1", MAIL_FROM is an address and the EMAIL binding is there.

export type MailConfig = { base: string; from: string; replyTo: string | null; dailyMax: number; on: boolean; accepted: boolean; links: boolean };
export const FROM_NAME = "Left to Solve";
export const DAILY_MAX_DEFAULT = 500;

export function mailConfig(env: Record<string, unknown>): MailConfig {
  const s = (k: string) => (typeof env[k] === "string" ? (env[k] as string).trim() : "");
  const from = cleanEmail(s("MAIL_FROM")) ?? "";
  const max = Number(s("MAIL_DAILY_MAX"));
  const on = s("MAIL_ENABLED") === "1" && from !== "";
  return {
    base: (s("NEXT_PUBLIC_SITE_URL") || "https://lefttosolve.com").replace(/\/+$/, ""),
    from, replyTo: cleanEmail(s("MAIL_REPLY_TO")),
    dailyMax: Number.isSafeInteger(max) && max > 0 ? Math.min(max, 1_000_000) : DAILY_MAX_DEFAULT,
    on, accepted: on && s("MAIL_ACCEPTED") === "1",
    // "links": nothing is sent any more, but the links of messages already sent still work (unsubscribe above all)
    links: on || s("MAIL_ENABLED") === "links",
  };
}

// ---------------------------------------------------------------------------------------------------------------------
// Addresses

const LOCAL = /^[A-Za-z0-9!#$%&'*+/=?^_`{|}~-]+(?:\.[A-Za-z0-9!#$%&'*+/=?^_`{|}~-]+)*$/;
const DOMAIN = /^(?:[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?\.)+[A-Za-z](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])$/;

/** The address as it is stored and sent to (domain in lower case), or null when it is not a plain ASCII address. One
 * address only: no name, list, quotes, spaces or line breaks can get through. */
export function cleanEmail(v: unknown): string | null {
  if (typeof v !== "string" || v.length > 320) return null;
  const s = v.trim(), at = s.lastIndexOf("@");
  if (at < 1 || s.length > 254) return null;
  const local = s.slice(0, at), domain = s.slice(at + 1).toLowerCase();
  return local.length <= 64 && LOCAL.test(local) && DOMAIN.test(domain) ? `${local}@${domain}` : null;
}

/** The mailbox the limits count: lower case, without "+tag" (and without the dots Gmail ignores), so spellings of one
 * mailbox share one limit. Only its SHA-256 is kept in the log. */
export function mailboxOf(email: string): string {
  const at = email.lastIndexOf("@");
  let local = email.slice(0, at).toLowerCase().replace(/(.)\+.*$/, "$1"), domain = email.slice(at + 1).toLowerCase();
  if (domain === "googlemail.com") domain = "gmail.com";
  if (domain === "gmail.com") local = local.replace(/\./g, "");
  return `${local}@${domain}`;
}

// ---------------------------------------------------------------------------------------------------------------------
// Tokens: 32 random bytes in the link, their SHA-256 in the database.

export const TOKEN = /^[A-Za-z0-9_-]{43}$/;
export const CONFIRM_TTL_S = 24 * 3600;
export const confirmLink = (base: string, token: string) => `${base}/account/email#confirm=${token}`;
export const resetLink = (base: string, token: string) => `${base}/login/reset#token=${token}`;

export function newToken(): string {
  let s = "";
  for (const b of crypto.getRandomValues(new Uint8Array(32))) s += String.fromCharCode(b);
  return btoa(s).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
}
export async function sha256Hex(s: string): Promise<string> {
  const d = new Uint8Array(await crypto.subtle.digest("SHA-256", new TextEncoder().encode(s)));
  return Array.from(d, (b) => b.toString(16).padStart(2, "0")).join("");
}

// ---------------------------------------------------------------------------------------------------------------------
// Sending. The outcome is one of four; only "not_sent" is ever tried again, so nobody gets a message twice.

export type Outgoing = { to: string; from: { email: string; name: string }; replyTo?: string; subject: string; text: string; html: string; headers: Record<string, string> };
export type Send = (m: Outgoing) => Promise<{ messageId?: string }>;
export type Outcome = "sent" | "not_sent" | "bad_address" | "unknown";

/** Cloudflare's error codes that mean the message was refused at the door (nothing left), for our reasons, not the
 * address's. https://developers.cloudflare.com/email-service/api/send-emails/workers-api/ */
const NOT_SENT = new Set(["E_DAILY_LIMIT_EXCEEDED", "E_RATE_LIMIT_EXCEEDED", "E_ACCOUNT_SUSPENDED", "E_SENDER_NOT_VERIFIED", "E_SENDER_DOMAIN_NOT_AVAILABLE",
  "E_SENDER_DOMAIN_NOT_CONFIGURED", "E_EMAIL_SENDING_NOT_READY", "E_RECIPIENT_PLAN_RESTRICTED", "E_RECIPIENT_NOT_ALLOWED", "E_VALIDATION_ERROR",
  "E_FIELD_MISSING", "E_CONTENT_TOO_LARGE", "E_HEADER_NOT_ALLOWED", "E_HEADER_USE_API_FIELD", "E_HEADER_VALUE_INVALID", "E_HEADER_VALUE_TOO_LONG",
  "E_HEADER_NAME_INVALID", "E_HEADERS_TOO_LARGE", "E_HEADERS_TOO_MANY"]);

export function outcomeOf(code: string | null): Outcome {
  if (code === "E_RECIPIENT_SUPPRESSED") return "bad_address"; // bounced before, or reported as spam by its owner
  return code && NOT_SENT.has(code) ? "not_sent" : "unknown";
}
export const codeOf = (e: unknown): string | null => {
  const c = e && typeof e === "object" ? (e as { code?: unknown }).code : null;
  return typeof c === "string" && /^[A-Z_]{3,60}$/.test(c) ? c : null;
};

// ---------------------------------------------------------------------------------------------------------------------

export type Db = <T>(fn: string, args: Record<string, unknown>) => Promise<T>;
/** A proof credited to a handle (lib/accountmail.ts creditedSince): `at` is when the queue recorded it. */
export type Credited = { seq: number; path: string; on_main: boolean; at: string };
export type Deps = {
  cfg: MailConfig; db: Db; send: Send;
  /** The handle's proofs credited since `cursor` whose acceptance is not before `since`, oldest first; `more`: cut short. */
  credited?: (handle: string, since: string, cursor: string) => Promise<{ items: Credited[]; more: boolean }>;
  now?: () => number;
  /** Counts and codes only: never an address, a link, a token or an error's text (it can quote any of them). */
  log?: (event: Record<string, unknown>) => void;
};

/** Who asks to touch an address: the session (its SHA-256) and, unless it was just opened with GitHub or Google, the
 * account's password record once the typed password was checked against it. The database decides (oma_auth_who). `from`: where it was
 * asked from (an HMAC, lib/passwordcore.ts originOf), for the limits. */
export type Who = { session: string; hash?: string | null; from?: string | null };
export type Refused = "unavailable" | "rate_limited" | "login_again" | "bad_password";
export type SaveResult = { ok: true } | { error: "bad_email" | Refused };
export type RemoveResult = { ok: true } | { error: Refused };
export type RunReport = { accounts: number; sent: number; proofs: number; waiting: number; failed: number };

/** Accounts looked at per run of the cron (every minute), and the time after which a run starts nothing new. */
export const RUN_ACCOUNTS = 25;
export const RUN_MS = 25_000;
/** The cursor stays this far behind the clock: a credit is dated when its request began and written a little later. */
export const CURSOR_LAG_MS = 15 * 60_000;

export function mailer(d: Deps) {
  const now = d.now ?? Date.now, log = d.log ?? (() => undefined);

  async function deliver(mail: string, to: string, m: Message): Promise<Outcome> {
    let outcome: Outcome = "sent", code: string | null = null;
    try {
      await d.send({
        to, from: { email: d.cfg.from, name: FROM_NAME }, ...(d.cfg.replyTo ? { replyTo: d.cfg.replyTo } : {}),
        subject: m.subject, text: m.text, html: m.html, headers: { "Auto-Submitted": "auto-generated", ...m.headers },
      });
    } catch (e) {
      code = codeOf(e);
      outcome = outcomeOf(code);
      log({ event: "mail_send_failed", kind: m.kind, outcome, code: code ?? "none" });
    }
    // (lost: the row stays 'sending' and is closed as 'unknown' later; it is never sent again)
    try { await d.db("mail_done", { mail, outcome, code }); } catch { log({ event: "mail_done_lost", kind: m.kind, outcome }); }
    return outcome;
  }

  const refused = (e: string | undefined): Refused => (e === "rate_limited" || e === "login_again" || e === "bad_password" ? e : e === "not_signed_in" ? "login_again" : "unavailable");
  /** The confirmed address is told, or can no longer be written to. Anything less sure and nothing is changed. */
  const told = async (mail: string, to: string, what: "change" | "remove") => ["sent", "bad_address"].includes(await deliver(mail, to, noticeMessage(d.cfg.base, what)));

  return {
    /** Keeps `email` as the account's unconfirmed address and sends its confirmation link, after telling the confirmed
     * address, if there is one: without that message gone, the link is never sent, so the change cannot happen. */
    async saveEmail(who: Who, raw: string): Promise<SaveResult> {
      const email = cleanEmail(raw);
      if (!email) return { error: "bad_email" };
      if (!d.cfg.on) return { error: "unavailable" };
      try {
        const token = newToken();
        const r = await d.db<{ ok?: boolean; mail?: string; notice?: string | null; old?: string | null; error?: string }>("mail_save", {
          session: who.session, hash: who.hash ?? null, email, key: await sha256Hex(mailboxOf(email)), token: await sha256Hex(token), ttl: CONFIRM_TTL_S, day_max: d.cfg.dailyMax, from: who.from ?? null,
        });
        if (!r?.ok) return { error: refused(r?.error) };
        if (!r.mail) return { ok: true }; // already this account's confirmed address
        if (r.notice && !(r.old && await told(r.notice, r.old, "change"))) {
          await d.db("mail_done", { mail: r.mail, outcome: "not_sent", code: null });
          return { error: "unavailable" };
        }
        const o = await deliver(r.mail, email, confirmMessage(confirmLink(d.cfg.base, token)));
        // (an address that refuses our mail answers like any other: the person is told to look for the message)
        return o === "not_sent" ? { error: "unavailable" } : { ok: true };
      } catch {
        log({ event: "mail_error", at: "save" });
        return { error: "unavailable" };
      }
    },

    /** Tells the address that a way to log in was added or removed. False: not sent (the row says so). */
    async tellLogin(mail: string, to: string, what: string, how: "added" | "removed"): Promise<boolean> {
      return d.cfg.on && (await deliver(mail, to, loginMessage(d.cfg.base, what, how))) === "sent";
    },

    /** Every ten minutes: once 80% of the day's messages are used, a line in the log, and one message a day to the site's own
     * address (MAIL_REPLY_TO, when set). Never throws. */
    async watchRoom(): Promise<void> {
      try {
        const to = d.cfg.replyTo;
        const r = await d.db<{ high?: boolean; used?: number; alert?: string | null }>("mail_room", { day_max: d.cfg.dailyMax, key: to ? await sha256Hex(mailboxOf(to)) : null });
        if (r?.high) log({ event: "mail_room_low", used: r.used, max: d.cfg.dailyMax });
        if (r?.alert && to) await deliver(r.alert, to, roomMessage(r.used ?? 0, d.cfg.dailyMax));
      } catch { log({ event: "mail_error", at: "room" }); }
    },

    /** Forgets the account's address, after telling it. */
    async removeEmail(who: Who): Promise<RemoveResult> {
      if (!d.cfg.on) return { error: "unavailable" };
      const ask = (notice: string | null) => d.db<{ ok?: boolean; mail?: string; email?: string; error?: string }>("mail_remove", {
        session: who.session, hash: who.hash ?? null, notice, day_max: d.cfg.dailyMax, from: who.from ?? null,
      });
      try {
        let r = await ask(null);
        if (r?.mail && r.email) r = (await told(r.mail, r.email, "remove")) ? await ask(r.mail) : { error: "unavailable" };
        return r?.ok ? { ok: true } : { error: refused(r?.error) };
      } catch {
        log({ event: "mail_error", at: "remove" });
        return { error: "unavailable" };
      }
    },

    /** Sends the reset link (resetLink above, no other form) to the account's confirmed address. False: none, a limit, or not sent. */
    async sendPasswordReset(account: string, link: string, asked: { from?: string | null; known?: boolean } = {}): Promise<boolean> {
      if (!d.cfg.on || link !== resetLink(d.cfg.base, link.slice(-43)) || !TOKEN.test(link.slice(-43))) return false;
      try {
        const r = await d.db<{ mail?: string; email?: string }>("mail_reset", { account, day_max: d.cfg.dailyMax, from: asked.from ?? null, known: asked.known === true });
        if (!r?.mail || !r.email) return false;
        return (await deliver(r.mail, r.email, resetMessage(link))) === "sent";
      } catch {
        log({ event: "mail_error", at: "reset" });
        return false;
      }
    },

    /**
     * One run of the "your proof is accepted" job. Every step is safe to run twice, also at the same time: the database
     * hands an account to one run only (a 30 minute lease), keeps one row per receipt number, and puts each row in one
     * message. Per account: at once for the first acceptance, then at most one message every 6 hours with all the others.
     */
    async runAccepted(): Promise<RunReport> {
      const out: RunReport = { accounts: 0, sent: 0, proofs: 0, waiting: 0, failed: 0 };
      if (!d.cfg.accepted || !d.credited) return out;
      const started = now();
      const due = await d.db<{ account: string; handle: string; since: string; cursor: string }[]>("mail_due", { limit: RUN_ACCOUNTS });
      for (const a of Array.isArray(due) ? due : []) {
        if (now() - started > RUN_MS) break; // the lease ends by itself: next time
        out.accounts++;
        try {
          const from = now();
          const { items, more } = await d.credited(a.handle, a.since, a.cursor);
          const cursor = more && items.length ? items[items.length - 1].at : new Date(from - CURSOR_LAG_MS).toISOString();
          const token = newToken();
          const t = await d.db<{ mail?: string; email?: string; total?: number; items?: { path: string; on_main: boolean }[]; waiting?: number }>("mail_take", {
            account: a.account, items, cursor, unsub: await sha256Hex(token), day_max: d.cfg.dailyMax,
          });
          if (!t?.mail || !t.email) { out.waiting += t?.waiting ?? 0; continue; }
          const shown: AcceptedItem[] = (t.items ?? []).map((i): Omit<AcceptedItem, "id"> & { id: string | null } => ({ id: idOfPath(i.path), onMain: i.on_main, reduction: REDUCTION.test(i.path) })).filter((i): i is AcceptedItem => !!i.id);
          const o = await deliver(t.mail, t.email, acceptedMessage({ base: d.cfg.base, handle: a.handle, total: t.total ?? shown.length, items: shown, token }));
          if (o === "sent") { out.sent++; out.proofs += t.total ?? 0; } else out.failed++;
          if (o === "not_sent") break; // the service refuses for now: these proofs wait, and so does everybody else
        } catch {
          out.failed++;
          log({ event: "mail_error", at: "accepted" });
        }
      }
      return out;
    },
  };
}

export const CREDITED_PAGE = 500;
/**
 * The proofs of a handle whose credit is recorded (sub_queue credit 'ok': docs/account-mail.md "When"), by the submission
 * index of the handle: never a scan of the queue. received_at bounds it to what was sent in the 60 days before the cursor.
 */
export const CREDITED_SQL = `SELECT q.seq AS seq, r.path AS path, q.state AS state, q.updated_at AS at
  FROM sub_submissions s CROSS JOIN sub_queue q INDEXED BY sub_queue_submission ON q.submission = s.id CROSS JOIN sub_receipts r ON r.seq = q.seq
  WHERE s.handle = ?1 COLLATE NOCASE AND s.received_at >= ?2 AND q.credit = 'ok' AND q.state IN ('landed', 'accepted')
    AND q.landed_at >= ?3 AND (q.updated_at > ?4 OR (q.updated_at = ?4 AND q.seq > ?5)) AND r.path >= 'proofs/' AND r.path < 'proofs0'
  ORDER BY q.updated_at, q.seq LIMIT ${CREDITED_PAGE}`;

type Page = { items: Credited[]; more: boolean };
/**
 * The site's queue and the merged pull requests read together, oldest first. When one of them has more to give, what the
 * other gave past its last row waits for the next reading: the job goes on from the last item's date, so nothing is skipped.
 */
export function mergeCredited(...pages: Page[]): Page {
  const t = (i: Credited) => Date.parse(i.at);
  const ends = pages.filter((p) => p.more && p.items.length).map((p) => t(p.items[p.items.length - 1]));
  const end = ends.length ? Math.min(...ends) : Infinity;
  return { items: pages.flatMap((p) => p.items).filter((i) => t(i) <= end).sort((a, b) => t(a) - t(b)), more: ends.length > 0 };
}

/** proofs/<id>.lean -> <id>, the id its page has (/p/<id>); reductions/<id>.R<n>.lean -> <id>.R<n>, shown on the page of <id>. */
export function idOfPath(path: string): string | null {
  return /^(?:proofs\/([A-Za-z0-9_.'-]+)|reductions\/([A-Za-z0-9_.'-]+\.R\d{1,2}))\.lean$/.exec(path)?.slice(1).find(Boolean) ?? null;
}
const REDUCTION = /^reductions\//;

// ---------------------------------------------------------------------------------------------------------------------
// The words and the look: plain text and html, the site's colours (app/globals.css) written inline, light only. No
// picture, script, web font or counted link: opening or clicking a message tells the site nothing.

export type Message = { kind: "confirm" | "reset" | "notice" | "accepted" | "alert"; subject: string; text: string; html: string; headers: Record<string, string> };
export type AcceptedItem = { id: string; onMain: boolean; reduction?: boolean };

export const esc = (s: string) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;").replace(/'/g, "&#39;");

const SANS = "Inter,system-ui,-apple-system,'Segoe UI',Arial,sans-serif", SERIF = "Newsreader,'Iowan Old Style',Georgia,serif", MONO = "'JetBrains Mono',ui-monospace,Menlo,Consolas,monospace";
const P = `margin:0 0 16px;font:400 16px/1.55 ${SANS};color:#000000`;
const SMALL = `margin:0 0 8px;font:400 13px/1.5 ${SANS};color:#6b6b6b`;
const p = (html: string) => `<p style="${P}">${html}</p>`;
const button = (href: string, label: string) =>
  `<p style="margin:24px 0"><a href="${esc(href)}" style="display:inline-block;background:#1452b8;color:#ffffff;font:600 16px/1.2 ${SANS};text-decoration:none;padding:13px 20px;border-radius:10px">${esc(label)}</a></p>`;
const link = (href: string, label = href) => `<a href="${esc(href)}" style="color:#1452b8;text-decoration:underline;word-break:break-all">${esc(label)}</a>`;

function page(title: string, preview: string, body: string, foot: string): string {
  return `<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><meta name="color-scheme" content="light only"><meta name="supported-color-schemes" content="light only"><title>${esc(title)}</title></head>
<body style="margin:0;padding:0;background:#ffffff">
<div style="display:none;max-height:0;overflow:hidden">${esc(preview)}</div>
<table role="presentation" width="100%" cellpadding="0" cellspacing="0" style="background:#ffffff"><tr><td align="center" style="padding:24px 16px">
<table role="presentation" width="100%" cellpadding="0" cellspacing="0" style="max-width:560px;text-align:left">
<tr><td style="padding:0 0 14px;border-bottom:1px solid #e5e5e5;font:600 21px/1.2 ${SERIF};color:#000000">Left to Solve</td></tr>
<tr><td style="padding:28px 0 12px"><h1 style="margin:0 0 18px;font:500 30px/1.15 ${SERIF};letter-spacing:-0.02em;color:#000000">${esc(title)}</h1>
${body}
</td></tr>
<tr><td style="padding:16px 0 0;border-top:1px solid #e5e5e5">${foot}</td></tr>
</table></td></tr></table></body></html>
`;
}

export function confirmMessage(url: string): Message {
  const ignore = "If you did not ask for this, ignore this message: nothing will be sent to this address again unless somebody asks for it.";
  return {
    kind: "confirm", subject: "Confirm your email address", headers: {},
    text: `Confirm your email address\n\nSomebody, probably you, gave this address for an account on Left to Solve. To confirm it, open this link:\n\n${url}\n\nThe link works once, for 24 hours.\n\n${ignore}\n\nLeft to Solve\n`,
    html: page("Confirm your email address", "One click, and the address is yours on Left to Solve.",
      p("Somebody, probably you, gave this address for an account on Left to Solve.") + button(url, "Confirm this address")
      + p("The link works once, for 24 hours.") + `<p style="${SMALL}">If the button does not work, open ${link(url)}</p>`, `<p style="${SMALL}">${ignore}</p>`),
  };
}

/** To the confirmed address, before anything changes: another address was asked for, or this one is being removed. */
export function noticeMessage(base: string, what: "change" | "remove"): Message {
  const title = what === "change" ? "Your email address is being changed" : "Your email address is being removed";
  const did = what === "change"
    ? "Somebody, probably you, asked to use another email address for your account on Left to Solve. Once that address is confirmed, this one is no longer used."
    : "Somebody, probably you, asked to remove this email address from your account on Left to Solve. It is no longer used for it.";
  const todo = what === "change"
    ? "If it was not you, log in now, change your password if your account has one (that also stops the change, while it is not confirmed), and check the address on your account page."
    : "If it was not you, log in now, change your password if your account has one, and add your address again.";
  const url = `${base}/account/settings`;
  return {
    kind: "notice", subject: title, headers: {},
    text: `${title}\n\n${did}\n\nIf it was you, there is nothing to do.\n\n${todo}\n\n${url}\n\nLeft to Solve\n`,
    html: page(title, "If it was you, there is nothing to do.", p(did) + p("If it was you, there is nothing to do.") + p(todo) + button(url, "Your account"),
      `<p style="${SMALL}">This message is always sent to the address in use. It cannot be turned off.</p>`),
  };
}

/** To the account's address, once a way to log in was added or removed: `what` is a provider's name or "an identifier and a password". */
export function loginMessage(base: string, what: string, how: "added" | "removed"): Message {
  const url = `${base}/account/settings`, title = how === "added" ? "A new way to log in to your account" : "A way to log in to your account was removed";
  const did = how === "added" ? `Somebody, probably you, added ${what} as a way to log in to your account on Left to Solve.`
    : `Somebody, probably you, removed ${what} from the ways to log in to your account on Left to Solve. Every other browser logged in to it was logged out.`;
  const todo = `If it was not you, log in now, change your password if your account has one (that logs out every other browser), and ${how === "added" ? "unlink what you do not know" : "check the linked logins"} on your account page.`;
  return {
    kind: "notice", subject: title, headers: {},
    text: `${title}\n\n${did}\n\nIf it was you, there is nothing to do.\n\n${todo}\n\n${url}\n\nLeft to Solve\n`,
    html: page(title, "If it was you, there is nothing to do.", p(esc(did)) + p("If it was you, there is nothing to do.") + p(todo) + button(url, "Your account"),
      `<p style="${SMALL}">This message is always sent to the address in use. It cannot be turned off.</p>`),
  };
}

/** To the site's own address: most of the day's messages are used. */
export function roomMessage(used: number, max: number): Message {
  const title = "Most of today's emails are used", did = `${used} of the ${max} emails allowed in 24 hours are used (MAIL_DAILY_MAX), and one of their two shares is at 80% or more.`;
  const next = "When a share is full, its messages wait: resets and confirmations are refused, or changes to logins and addresses. Look at who asks for them before raising the number.";
  return {
    kind: "alert", subject: title, headers: {}, text: `${title}\n\n${did}\n\n${next}\n\nLeft to Solve\n`,
    html: page(title, did, p(did) + p(next), `<p style="${SMALL}">Sent at most once a day, to the address of MAIL_REPLY_TO.</p>`),
  };
}

export function resetMessage(url: string): Message {
  const ignore = "If you did not ask for this, ignore this message: your password has not changed.";
  return {
    kind: "reset", subject: "Reset your password", headers: {},
    text: `Reset your password\n\nSomebody, probably you, asked for a new password for your account on Left to Solve. To choose one, open this link:\n\n${url}\n\nThe link works once, for 30 minutes. Do not pass it on: it opens your account.\n\n${ignore}\n\nLeft to Solve\n`,
    html: page("Reset your password", "Choose a new password for your account.",
      p("Somebody, probably you, asked for a new password for your account on Left to Solve.") + button(url, "Choose a new password")
      + p("The link works once, for 30 minutes. Do not pass it on: it opens your account.") + `<p style="${SMALL}">If the button does not work, open ${link(url)}</p>`, `<p style="${SMALL}">${ignore}</p>`),
  };
}

/**
 * Sent once the credit is recorded (docs/account-mail.md, "When"). It says what is known at that moment and no number of
 * points: the profile counts them (they can be zero, and a step's can wait for the rest of its problem).
 */
export function acceptedMessage(o: { base: string; handle: string; total: number; items: AcceptedItem[]; token: string }): Message {
  const { total, items } = o, one = total === 1, n = total.toLocaleString("en-US");
  const reductions = items.filter((i) => i.reduction).length, what = !reductions ? "proof" : reductions === items.length && total === items.length ? "reduction" : "result";
  const title = one ? `Your ${what} is accepted` : `${n} of your ${what}s are accepted`;
  const profile = `${o.base}/a/${encodeURIComponent(o.handle)}`, stop = `${o.base}/account/email?stop=${o.token}`;
  const pageOf = (i: AcceptedItem) => `${o.base}/p/${encodeURIComponent(i.reduction ? i.id.replace(/\.R\d{1,2}$/, "") : i.id)}`;
  const later = items.some((i) => !i.onMain), allLater = items.every((i) => !i.onMain);
  const it = one ? "It" : "They", is = one ? "is" : "are";
  const where = !later ? `${it} passed the Lean check, ${is} in the public repository, and ${is} credited to @${o.handle}.`
    : `${it} passed the Lean check and ${is} credited to @${o.handle}. ${one || allLater ? `${it} will be copied to` : "Some will be copied to"} the public repository later.`;
  const points = `Your profile shows the points ${one ? "it counts" : "they count"} for, which can be zero. It can take a few minutes to catch up.`;
  const rest = total - items.length, more = rest > 0 ? `and ${rest.toLocaleString("en-US")} more, on your profile` : "";
  const why = "You get this because you asked for it on your account page. At most one message every 6 hours.";
  const subject = one && items[0] && items[0].id.length <= 80 ? `${title}: ${items[0].id}` : title;
  return {
    kind: "accepted", subject,
    // RFC 8058: the mail program's own unsubscribe button, one click, no page to visit
    headers: { "List-Unsubscribe": `<${o.base}/api/mail/unsubscribe?t=${o.token}>`, "List-Unsubscribe-Post": "List-Unsubscribe=One-Click" },
    text: `${title}\n\n${items.map((i) => `- ${i.id}\n  ${pageOf(i)}`).join("\n")}${more ? `\n- ${more}` : ""}\n\n${where}\n\n${points}\n${profile}\n\n--\n${why}\nStop these emails: ${stop}\n`,
    html: page(title, where,
      `<table role="presentation" width="100%" cellpadding="0" cellspacing="0" style="margin:0 0 20px;border:1px solid #e5e5e5;border-radius:14px">${items.map((i, k) =>
        `<tr><td style="padding:11px 16px;${k ? "border-top:1px solid #e5e5e5;" : ""}font:400 14px/1.45 ${MONO};word-break:break-all"><a href="${esc(pageOf(i))}" style="color:#1452b8;text-decoration:underline">${esc(i.id)}</a></td></tr>`).join("")}${more ? `<tr><td style="padding:11px 16px;border-top:1px solid #e5e5e5;font:400 14px/1.45 ${SANS};color:#333333">${more}</td></tr>` : ""}</table>`
      + p(esc(where)) + p(esc(points)) + button(profile, "See your profile"),
      `<p style="${SMALL}">${why} ${link(stop, "Stop these emails")}</p>`),
  };
}
