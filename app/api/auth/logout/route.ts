import { authOn, authSettings, endAllSessions, endSession, notFound, seeOther } from "@/lib/auth";
import { clearCookie, readCookie, sameOrigin, sessionIdHash, SESSION_COOKIE } from "@/lib/authcore";
import { hintCookie } from "@/lib/loginhint";
import { readCapped } from "@/lib/deskthrottle";
import { signedOutPath, signOutOn } from "@/lib/signout";

/** POST /api/auth/logout (components/SignOut.tsx and the account page's buttons; this site only): ends the session in the database and clears the cookie
 * and the header's hint (lib/loginhint.ts).
 * Form field all=1 ("Log out everywhere"): ends every session of the account (from one
 * opened with X or LinkedIn, only those opened the same way). Then to /login, which says how it ended (lib/signout.ts), or to
 * the home page while ACCOUNT_SIGNOUT is off. A session already expired or ended is no error: the cookie goes all the same. */
export async function POST(req: Request): Promise<Response> {
  const cfg = authSettings();
  if (!authOn(cfg)) return notFound();
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) return seeOther(cfg, "/account?error=forbidden");
  // The session is ended without being read first: a failed read must not leave it alive behind a cleared cookie.
  const idHash = await sessionIdHash(cfg.secret, readCookie(req.headers.get("cookie"), SESSION_COOKIE));
  const all = new URLSearchParams(await readCapped(req, 1024).catch(() => "")).get("all") === "1";
  // Everywhere, and it could not be done: /account cannot be shown either while the database is away (it leads to /login, which would look
  // signed out), so this browser is signed out and told that the others may still be open. Switch off: as before.
  const every = !all ? null : idHash ? await endAllSessions(idHash) : "gone";
  if (!signOutOn() && (every === "failed" || (every === "gone" && idHash))) return seeOther(cfg, "/account?error=unavailable");
  const one = idHash && !all ? await endSession(idHash) : true;
  const how = every === "failed" ? "here" : every === "ended" ? "all" : every === "gone" ? "ended" : one ? "1" : "late";
  return seeOther(cfg, signOutOn() ? signedOutPath(how) : "/", [clearCookie(SESSION_COOKIE), hintCookie(false)]);
}
