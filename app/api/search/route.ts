import { NextRequest, NextResponse } from "next/server";
import { FIELDS, SOURCES } from "@/lib/catalog";
import { answer } from "@/lib/find";
import { SEARCH_ENABLED } from "@/lib/flags";
import { filtersOf } from "@/lib/searchwords";

/** The answers of /search, for its own page (agents keep using /api/problems, unchanged). The same address is answered from
 * the data centre's copy for a minute (lib/find.ts answer), and a visitor's browser keeps it a minute too. */
export async function GET(req: NextRequest) {
  if (!SEARCH_ENABLED) return NextResponse.json({ error: "not_found" }, { status: 404 });
  const sp = req.nextUrl.searchParams;
  try {
    return NextResponse.json(await answer(filtersOf((k) => sp.get(k), { fields: FIELDS, sources: SOURCES })), { headers: { "Cache-Control": "public, max-age=60" } });
  } catch (e) {
    console.error("api/search", e);
    return NextResponse.json({ error: "temporarily_unavailable" }, { status: 503, headers: { "Retry-After": "30", "Cache-Control": "no-store" } });
  }
}
