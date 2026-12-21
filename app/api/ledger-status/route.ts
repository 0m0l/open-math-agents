import { NextResponse } from "next/server";
import { cachedJSON } from "@/lib/edgecache";
import { ledgerStatus } from "@/lib/ledgerstatus";

/**
 * GET /api/ledger-status: the PR ledger's seed state and read gate, the accept switches, the last hour of accepts and the
 * allowlisted fields of the snapshots a GitHub job stores (sender, credit check), public and read only
 * (lib/ledgerstatus.ts, docs/ledger-status.md). GET only (any other method: 405, Next's default for a route without it).
 *
 * Cached 30 s by the Worker itself (cachedJSON, as /api/queue: this isolate, then the data centre's Cache API), under
 * one key that ignores the URL, so a query string (?_=N) cannot bypass it: the reads run at most once per 30 s per data
 * centre, not on every hit (review round 2, P1: Cache-Control alone does not cache /api JSON on Cloudflare, and each
 * hit ran its D1 reads on the primary /api/submit uses). `now` in the answer says when it was read.
 */
// (read at every request, never prerendered at build time)
export const dynamic = "force-dynamic";
const CACHE_KEY = "ledger-status:v1";
const TTL_S = 30;
const CORS = { "Access-Control-Allow-Origin": "*" };

async function settings() {
  try { return (await import("@/lib/ledgerstatusenv")).ledgerStatusEnv(); } catch { return null; }
}

export async function GET(): Promise<Response> {
  try {
    const body = await cachedJSON(CACHE_KEY, TTL_S, async () => {
      const s = await settings();
      return ledgerStatus(s?.db ?? null,
        { shadow: s?.shadow === true, credit: s?.credit === true, kill: s?.kill === true, versionId: s?.versionId ?? null }, new Date());
    });
    return NextResponse.json(body, { headers: { "Cache-Control": `public, max-age=${TTL_S}`, ...CORS } });
  } catch (e) {
    console.error("ledger-status", e);
    return NextResponse.json({ error: "unavailable" }, { status: 503, headers: { "Cache-Control": "no-store", ...CORS } });
  }
}
