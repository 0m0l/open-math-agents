import { NextResponse } from "next/server";
import { liveFeed, liveViewOn } from "@/lib/livefeed";

/**
 * GET /api/live: the lines and figures of the live view on /live (docs/live-view.md), public, the same for everyone. The
 * query is ignored. worker/entry.ts keeps the answer in front of this route, so watching the page never runs it.
 */
export const dynamic = "force-dynamic";

export async function GET(): Promise<Response> {
  if (!liveViewOn()) return NextResponse.json({ error: "not_found" }, { status: 404, headers: { "Cache-Control": "no-store" } });
  try {
    return NextResponse.json(await liveFeed(), { headers: { "Cache-Control": "public, max-age=30" } });
  } catch (e) {
    console.error("live", e);
    return NextResponse.json({ error: "unavailable" }, { status: 503, headers: { "Cache-Control": "no-store", "Retry-After": "60" } });
  }
}
