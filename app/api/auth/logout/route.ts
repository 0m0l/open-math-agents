import { accountFromCookies, authSettings, endSession, notFound, seeOther } from "@/lib/auth";
import { clearCookie, sameOrigin, SESSION_COOKIE } from "@/lib/authcore";

/** POST /api/auth/logout (the account page's button; this site only): ends the session in the database and clears the cookie. */
export async function POST(req: Request): Promise<Response> {
  const cfg = authSettings();
  if (!cfg.providers.length) return notFound();
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) return seeOther(cfg, "/account?error=forbidden");
  const me = await accountFromCookies(req.headers.get("cookie"), cfg);
  if (me) await endSession(me.idHash);
  return seeOther(cfg, "/", [clearCookie(SESSION_COOKIE)]);
}
