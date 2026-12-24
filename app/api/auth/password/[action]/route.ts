import { mailReady, mailRoom, resetsHaveRoom, saveEmail, sendPasswordReset, tellLogin } from "@/lib/accountmail";
import { resetLink } from "@/lib/mailcore";
import { accountFromCookies, authSettings, claimedHandle, notFound, seeOther } from "@/lib/auth";
import { cookieHeader, newSession, randomToken, readCookie, sameOrigin, sha256Hex, sign, unsign, type AuthConfig } from "@/lib/authcore";
import { clientIpOf, readCapped } from "@/lib/deskthrottle";
import { inBackground } from "@/lib/edgecache";
import { listedHandles, pwAccount, pwBegin, pwChange, pwCreate, pwFinish, pwForgot, pwReset, pwTake } from "@/lib/passwordauth";
import {
  addressOf, changeLimits, cleanEmail, cleanIdentifier, forgotLimits, hashPassword, identifierRefusal, knownDevice, knownValue,
  needsRehash, originOf, PASSWORD_MAX, passwordRefusal, resetLimits, signinLimits, signupLimits, verifyPassword, KNOWN_COOKIE, KNOWN_TTL_S,
} from "@/lib/passwordcore";

/**
 * POST /api/auth/password/<action>, from the forms of /login, /login/forgot, /login/reset and /account (this site only):
 *   signin  identifier, password                      signup  identifier, password, email (optional, while mail works)
 *   add     identifier, password (signed in, no password yet)     change  password, new_password, again (signed in)
 *   forgot  identifier (while mail works)             reset   token, new_password, again
 * Every answer is a redirect to a page with a short code: no answer repeats what was typed. 404 while passwords are off.
 *
 * Signing in: the try is counted first, then one hash is always computed (against a dummy record when the identifier
 * does not exist), then the same sentence for both failures. See lib/passwordcore.ts for the hashing and the limits.
 */
const ACTIONS = ["signin", "signup", "add", "change", "forgot", "reset"] as const;
type Action = (typeof ACTIONS)[number];
type Ctx = { params: Promise<{ action: string }> };
const FORM_MAX_BYTES = 8192;

const known = async (cfg: AuthConfig, identifier: string) =>
  cookieHeader(KNOWN_COOKIE, await sign(cfg.secret, "known", knownValue(cfg.secret, identifier)), KNOWN_TTL_S);

export async function POST(req: Request, ctx: Ctx): Promise<Response> {
  const cfg = authSettings();
  const action = (await ctx.params).action as Action;
  if (!cfg.passwords || !ACTIONS.includes(action)) return notFound();
  if ((action === "forgot" || action === "reset") && !mailReady()) return notFound();
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) {
    return new Response("Forbidden: not a request from this site\n", { status: 403, headers: { "Content-Type": "text/plain; charset=utf-8", "Cache-Control": "no-store" } });
  }
  // One address for logins (the cookies are this host's only), as for the other logins.
  if (new URL(req.url).origin !== new URL(cfg.base).origin) return seeOther(cfg, "/login");
  const form = new URLSearchParams(await readCapped(req, FORM_MAX_BYTES).catch(() => ""));
  const text = (k: string) => form.get(k) ?? "";
  const cookies = req.headers.get("cookie");
  const address = addressOf(clientIpOf(req.headers)), from = originOf(cfg.secret, address);

  if (action === "signin") {
    const fail = (code: string) => seeOther(cfg, `/login?error=${code}`);
    const identifier = cleanIdentifier(form.get("identifier"));
    const password = text("password");
    // Not a possible identifier or password (their form is public): nothing to look up.
    if (!identifier || !password || password.length > 4 * PASSWORD_MAX) return fail("bad_login");
    const device = knownDevice(cfg.secret, identifier, await unsign(cfg.secret, "known", readCookie(cookies, KNOWN_COOKIE)));
    const { limits, clear, back } = signinLimits(cfg.secret, identifier, address, device);
    const begun = await pwBegin(identifier, limits);
    if (begun.error) return fail(begun.error === "rate_limited" ? "rate_limited" : "unavailable");
    const right = await verifyPassword(password, begun.hash);
    if (!right || !begun.hash) return fail("bad_login");
    const [me, session] = await Promise.all([accountFromCookies(cookies, cfg), newSession(cfg.secret)]);
    const r = await pwFinish({
      identifier, hash: begun.hash, rehash: needsRehash(begun.hash) ? await hashPassword(password) : null,
      session: me?.idHash ?? null, newSession: session.idHash, clear, back,
    });
    if (r.error || !r.ok) return fail(r.error === "bad_login" ? "bad_login" : "unavailable");
    return seeOther(cfg, "/account", [session.cookie, await known(cfg, identifier)]);
  }

  if (action === "signup" || action === "add") {
    const page = action === "add" ? "/account?error=" : "/login?new=1&error=";
    const fail = (code: string) => seeOther(cfg, `${page}${code}`);
    const me = await accountFromCookies(cookies, cfg);
    if (action === "add" && !me) return seeOther(cfg, "/login?error=not_signed_in");
    const identifier = cleanIdentifier(form.get("identifier"));
    const own = action === "add" && me ? claimedHandle(me.account.identities) : null;
    const refusedForm = identifierRefusal(identifier, [], own);
    if (refusedForm || !identifier) return fail(refusedForm ?? "identifier_form");
    const password = text("password");
    const refused = passwordRefusal(password.slice(0, 1024), identifier);
    if (refused) return fail(refused);
    const typed = action === "signup" && mailReady() ? text("email").trim() : "";
    const email = cleanEmail(typed);
    if (typed && !email) return fail("email_form");
    const wait = await pwTake(signupLimits(cfg.secret, address));
    if (wait) return fail(wait === "rate_limited" ? "too_many" : wait);
    if (identifierRefusal(identifier, await listedHandles(), own)) return fail("identifier_known");
    const session = await newSession(cfg.secret);
    const hash = await hashPassword(password);
    const r = await pwCreate({ addTo: action === "add" && me ? me.idHash : null, identifier, hash, session: me?.idHash ?? null, newSession: session.idHash, dayMax: mailRoom(), from });
    if (r.error || !r.ok || !r.account) return fail(r.error ?? "unavailable");
    if (r.mail && r.email) await tellLogin(r.mail, r.email, "an identifier and a password", "added");
    const saved = email ? await saveEmail({ session: session.idHash, hash, from }, email) : { ok: true };
    return seeOther(cfg, "error" in saved ? "/account?error=bad_email" : `/account?done=${action}`, [session.cookie, await known(cfg, identifier)]);
  }

  if (action === "change") {
    const fail = (code: string) => seeOther(cfg, `/account?error=${code}`);
    const me = await accountFromCookies(cookies, cfg);
    if (!me) return seeOther(cfg, "/login?error=not_signed_in");
    const password = text("password"), next = text("new_password");
    if (next !== text("again")) return fail("password_differs");
    const wait = await pwTake(changeLimits(cfg.secret, me.account.account));
    if (wait) return fail(wait);
    const own = await pwAccount(me.idHash, true);
    if (!own?.hash || !own.identifier) return fail("unavailable");
    const refused = passwordRefusal(next.slice(0, 1024), own.identifier);
    if (refused) return fail(refused);
    if (password.length > 4 * PASSWORD_MAX || !(await verifyPassword(password, own.hash))) return fail("bad_password");
    if (password.normalize("NFKC") === next.normalize("NFKC")) return fail("password_same");
    const session = await newSession(cfg.secret);
    const r = await pwChange({ session: me.idHash, hash: own.hash, newHash: await hashPassword(next), newSession: session.idHash });
    if (r.error || !r.ok) return fail(r.error ?? "unavailable");
    return seeOther(cfg, "/account?done=change", [session.cookie, await known(cfg, own.identifier)]);
  }

  if (action === "forgot") {
    // What is refused is refused the same way for an identifier nobody has, so it can be said. The rest is done after the
    // answer: neither it nor its time says whether the identifier exists or has an address.
    const identifier = cleanIdentifier(form.get("identifier"));
    if (identifier) {
      const device = knownDevice(cfg.secret, identifier, await unsign(cfg.secret, "known", readCookie(cookies, KNOWN_COOKIE)));
      const wait = await pwTake(forgotLimits(cfg.secret, identifier, address, device));
      if (wait) return seeOther(cfg, `/login/forgot?error=${wait === "rate_limited" ? "too_many_links" : wait}`);
      const room = await resetsHaveRoom();
      if (room !== true) return seeOther(cfg, `/login/forgot?error=${room === false ? "mail_full" : "unavailable"}`);
      inBackground((async () => {
        const token = randomToken(32);
        const r = await pwForgot(identifier, await sha256Hex(token), device !== null);
        if (r.ok && r.account) await sendPasswordReset(r.account, resetLink(cfg.base, token), { from, known: device !== null });
      })().catch(() => console.error("auth: password reset failed")), "auth");
    }
    return seeOther(cfg, "/login/forgot?sent=1");
  }

  // reset
  const token = text("token");
  if (!/^[A-Za-z0-9_-]{43}$/.test(token)) return seeOther(cfg, "/login/forgot?error=reset_invalid");
  // (the page still holds the token, in the browser: it is never put in an address the server is asked for)
  const fail = (code: string) => seeOther(cfg, `/login/reset?error=${code}`);
  const next = text("new_password");
  if (next !== text("again")) return fail("password_differs");
  const refused = passwordRefusal(next.slice(0, 1024), null);
  if (refused) return fail(refused);
  const wait = await pwTake(resetLimits(cfg.secret, address));
  if (wait) return fail(wait === "rate_limited" ? "too_many" : wait);
  const session = await newSession(cfg.secret);
  const r = await pwReset(await sha256Hex(token), await hashPassword(next), session.idHash);
  if (r.error || !r.ok) return seeOther(cfg, r.error === "reset_invalid" ? "/login/forgot?error=reset_invalid" : "/login/reset?error=unavailable");
  return seeOther(cfg, "/account?done=reset", [session.cookie]);
}
