import { authOn, authSettings, endAllSessions, endSession, notFound, seeOther } from "@/lib/auth";
import { clearCookie, readCookie, sameOrigin, sessionIdHash, SESSION_COOKIE } from "@/lib/authcore";
import { hintCookie } from "@/lib/loginhint";
import { readCapped } from "@/lib/deskthrottle";

/** POST /api/auth/logout (the account page's button; this site only): ends the session in the database and clears the cookie
 * and the header's hint (lib/loginhint.ts).
 * Form field all=1 ("Log out everywhere"): ends every session of the account (from one
 * opened with X or LinkedIn, only those opened the same way). */
export async function POST(req: Request): Promise<Response> {
  const cfg = authSettings();
  if (!authOn(cfg)) return notFound();
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) return seeOther(cfg, "/account?error=forbidden");
  // The session is ended without being read first: a failed read must not leave it alive behind a cleared cookie.
  const idHash = await sessionIdHash(cfg.secret, readCookie(req.headers.get("cookie"), SESSION_COOKIE));
  const all = new URLSearchParams(await readCapped(req, 1024).catch(() => "")).get("all") === "1";
  // (everywhere: if it could not be done, say so and stay, rather than leave the others open unseen)
  if (idHash && all && !(await endAllSessions(idHash))) return seeOther(cfg, "/account?error=unavailable");
  if (idHash && !all) await endSession(idHash);
  return seeOther(cfg, "/", [clearCookie(SESSION_COOKIE), hintCookie(false)]);
}
