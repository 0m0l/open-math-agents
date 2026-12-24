import { authSettings, notFound } from "@/lib/auth";
import { readCookie, sameOrigin, sessionIdHash, SESSION_COOKIE } from "@/lib/authcore";
import { readCapped, Throttle } from "@/lib/deskthrottle";
import { myVotes, setVote, votingOpen } from "@/lib/vote";
import type { VoteError } from "@/lib/votecore";
import { VOTE_IDS } from "@/lib/votefields";

export const dynamic = "force-dynamic";

const HEADERS = { "Content-Type": "application/json; charset=utf-8", "Cache-Control": "private, no-store", Vary: "Cookie", "X-Robots-Tag": "noindex" };
const STATUS: Record<VoteError, number> = { not_signed_in: 401, forbidden: 403, unknown: 400, full: 409, too_fast: 429, crowded: 429, unavailable: 503 };
const json = (r: { votes?: string[]; young?: boolean; error?: string }) =>
  new Response(JSON.stringify(r.error ? { error: r.error } : { votes: r.votes, young: r.young === true }), { status: r.error ? STATUS[r.error as VoteError] ?? 503 : 200, headers: HEADERS });

/** The open session of the request, or null. No database call: the cookie's signature is checked here, the session by the call that follows. */
const sessionOf = (req: Request) => sessionIdHash(authSettings().secret, readCookie(req.headers.get("cookie"), SESSION_COOKIE));

/** At most 60 calls of the database a minute for one login in one copy of the Worker, reads and changes together: far more than a person
 * makes, and a script with an account cannot use up the accounts' database. (Its own limit is 60 votes added in an hour.) */
const CALLS = new Throttle(), FLOOD = { max: 60, perMs: 60_000 };
const flooded = (session: string) => CALLS.take(session, FLOOD) !== null;

/** GET: the signed-in person's own votes (components/VoteBoard.tsx, only in a browser that is logged in). */
export async function GET(req: Request): Promise<Response> {
  if (!votingOpen()) return notFound();
  const session = await sessionOf(req);
  if (!session) return json({ error: "not_signed_in" });
  return json(flooded(session) ? { error: "too_fast" } : await myVotes(session));
}

/** POST do=vote|take-back, field (this site only). Answers the person's votes as they are after it. */
export async function POST(req: Request): Promise<Response> {
  if (!votingOpen()) return notFound();
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) return json({ error: "forbidden" });
  const session = await sessionOf(req);
  if (!session) return json({ error: "not_signed_in" });
  const form = new URLSearchParams(await readCapped(req, 1024).catch(() => ""));
  const what = form.get("do"), field = form.get("field") ?? "";
  if ((what !== "vote" && what !== "take-back") || !VOTE_IDS.includes(field)) return json({ error: "unknown" });
  if (flooded(session)) return json({ error: "too_fast" });
  return json(await setVote(session, field, what === "vote", req.headers));
}
