import { NextResponse } from "next/server";
import { ledgerStatus } from "@/lib/ledgerstatus";

/**
 * GET /api/ledger-status: the PR ledger's seed state and read gate, the accept switches, the last hour of accepts and the
 * snapshots a GitHub job stores (sender, credit check), public and read only (lib/ledgerstatus.ts, docs/ledger-status.md),
 * cached 30 s. GET only (any other method: 405, Next's default for a route without it).
 */
// (read at every request, never prerendered at build time: the CDN keeps it 30 s, Cache-Control)
export const dynamic = "force-dynamic";

async function settings() {
  try { return (await import("@/lib/ledgerstatusenv")).ledgerStatusEnv(); } catch { return null; }
}

export async function GET(): Promise<Response> {
  const s = await settings();
  try {
    const body = await ledgerStatus(s?.db ?? null,
      { shadow: s?.shadow === true, credit: s?.credit === true, kill: s?.kill === true, versionId: s?.versionId ?? null }, new Date());
    return NextResponse.json(body, { headers: { "Cache-Control": "public, max-age=30", "Access-Control-Allow-Origin": "*" } });
  } catch (e) {
    console.error("ledger-status", e);
    return NextResponse.json({ error: "unavailable" }, { status: 503, headers: { "Cache-Control": "no-store" } });
  }
}
