import "server-only";
import { env } from "cloudflare:workers";
import { acceptCreditOn, acceptShadowOn } from "@/lib/acceptshadow";
import type { D1Like } from "@/lib/submitstore";

/**
 * GET /api/ledger-status's Worker settings (lib/ledgerstatus.ts): the D1 binding (null without it) and the two accept
 * switches as booleans, read as lib/acceptenv.ts reads them. No other env value is read here.
 */
export function ledgerStatusEnv(): { db: D1Like | null; shadow: boolean; credit: boolean } {
  const e = env as unknown as { SUBMISSIONS?: D1Like; OMA_ACCEPT_SHADOW?: unknown; OMA_ACCEPT_CREDIT?: unknown };
  return { db: e.SUBMISSIONS ?? null, shadow: acceptShadowOn(e.OMA_ACCEPT_SHADOW), credit: acceptCreditOn(e.OMA_ACCEPT_CREDIT) };
}
