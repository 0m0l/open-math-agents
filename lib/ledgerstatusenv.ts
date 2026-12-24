import "server-only";
import { env } from "cloudflare:workers";
import { acceptCreditOn, acceptShadowOn } from "@/lib/acceptshadow";
import type { D1Like } from "@/lib/submitstore";

/**
 * GET /api/ledger-status's Worker settings (lib/ledgerstatus.ts): the D1 binding (null without it), the three accept
 * switches as booleans, read as lib/acceptenv.ts reads them, and the Worker's version id from a version metadata
 * binding named CF_VERSION_METADATA ({id, tag, timestamp}) when one is configured (none is today: cloudflare.config.ts;
 * null then). No other env value is read here.
 */
const VERSION_ID_RE = /^[0-9A-Za-z-]{1,64}$/;
export function ledgerStatusEnv(): { db: D1Like | null; shadow: boolean; credit: boolean; kill: boolean; versionId: string | null } {
  const e = env as unknown as { SUBMISSIONS?: D1Like; OMA_ACCEPT_SHADOW?: unknown; OMA_ACCEPT_CREDIT?: unknown; OMA_ACCEPT_KILL?: unknown;
    CF_VERSION_METADATA?: { id?: unknown } };
  const id = e.CF_VERSION_METADATA?.id;
  return { db: e.SUBMISSIONS ?? null, shadow: acceptShadowOn(e.OMA_ACCEPT_SHADOW), credit: acceptCreditOn(e.OMA_ACCEPT_CREDIT),
    kill: acceptShadowOn(e.OMA_ACCEPT_KILL), versionId: typeof id === "string" && VERSION_ID_RE.test(id) ? id : null };
}
