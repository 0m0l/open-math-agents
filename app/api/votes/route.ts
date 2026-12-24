import { notFound } from "@/lib/auth";
import { VOTE_ENABLED } from "@/lib/flags";
import { voteTotalsOrNot } from "@/lib/vote";

export const dynamic = "force-dynamic";

/** GET: the votes of each field and how many people voted, the same small answer for everybody (components/VoteHomeCards.tsx asks when the
 * block of the home page is on screen). Reads the shared copy of lib/vote.ts, no cookie; 503 without an answer, never zeros. */
export async function GET(): Promise<Response> {
  if (!VOTE_ENABLED) return notFound();
  const t = await voteTotalsOrNot();
  return new Response(JSON.stringify(t ?? { error: "unavailable" }), { status: t ? 200 : 503,
    headers: { "Content-Type": "application/json; charset=utf-8", "Cache-Control": t ? "public, max-age=60" : "no-store", "X-Robots-Tag": "noindex" } });
}
