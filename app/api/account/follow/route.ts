import { authSettings, notFound, seeOther } from "@/lib/auth";
import { readCookie, sameOrigin, sessionIdHash, SESSION_COOKIE } from "@/lib/authcore";
import { readCapped } from "@/lib/deskthrottle";
import { followEnabled, readFollow, setFollow } from "@/lib/follow";
import type { FollowError } from "@/lib/followcore";
import { followTarget } from "@/lib/follownews";

export const dynamic = "force-dynamic";

const HEADERS = { "Content-Type": "application/json; charset=utf-8", "Cache-Control": "private, no-store", Vary: "Cookie", "X-Robots-Tag": "noindex" };
const STATUS: Record<FollowError, number> = { not_signed_in: 401, forbidden: 403, unknown: 400, full: 409, too_fast: 429, unavailable: 503 };
const json = (r: { following?: boolean; error?: string }) => new Response(JSON.stringify(r), { status: r.error ? STATUS[r.error as FollowError] ?? 503 : 200, headers: HEADERS });

/** The open session of the request, or null. No database call: the cookie's signature is checked here, the session by the call that follows. */
const sessionOf = (req: Request) => sessionIdHash(authSettings().secret, readCookie(req.headers.get("cookie"), SESSION_COOKIE));

/** GET ?kind=problem|person&id=: whether the signed-in person follows it (components/FollowButton.tsx, only in a browser that is logged in). */
export async function GET(req: Request): Promise<Response> {
  if (!followEnabled()) return notFound();
  const session = await sessionOf(req);
  if (!session) return json({ error: "not_signed_in" });
  const q = new URL(req.url).searchParams, t = followTarget(q.get("kind"), q.get("id"));
  return json(t ? await readFollow(session, t) : { error: "unknown" });
}

/** POST do=follow|stop, kind, id (this site only). Answers in JSON to the button, and back to the Following page to its form. */
export async function POST(req: Request): Promise<Response> {
  if (!followEnabled()) return notFound();
  const button = (req.headers.get("accept") ?? "").includes("application/json");
  const answer = (r: { following?: boolean; error?: string }) => button ? json(r)
    : seeOther(authSettings(), r.error === "not_signed_in" ? "/login?error=not_signed_in" : `/account/following${r.error ? `?error=${encodeURIComponent(r.error)}#top` : ""}`); // (#top: the reason is said there, and the form asks for the row)
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) return answer({ error: "forbidden" });
  const session = await sessionOf(req);
  if (!session) return answer({ error: "not_signed_in" });
  const form = new URLSearchParams(await readCapped(req, 2048).catch(() => ""));
  const what = form.get("do"), kind = form.get("kind"), id = form.get("id") ?? "";
  // (what is followed can leave the site or change its spelling: stopping takes the name as it is kept)
  const t = what !== "stop" ? followTarget(kind, id) : (kind === "problem" || kind === "person") && id ? { kind, shown: id } as const : null;
  if (!t || (what !== "follow" && what !== "stop")) return answer({ error: "unknown" });
  return answer(await setFollow(session, t, what === "follow"));
}
