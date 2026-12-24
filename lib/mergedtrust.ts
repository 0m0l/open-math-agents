import "server-only";
import * as cfWorkers from "cloudflare:workers";
import { env } from "cloudflare:workers";
import { d1TrustRecord, kvSourceTrust, type SourceTrust, type TrustD1, type TrustKV } from "@/lib/mergedsource";

/**
 * The Worker's merged-source trust (lib/mergedsource.ts, OMA_MERGED_SOURCE_TRUST, off unless "1"): the switch from the
 * Worker's variables, the audit's off switch from DESK_KV (credit:merged-source-trust-off:v1) and, round 2, from the
 * SUBMISSIONS database (table merged_source_trust, made on first use): a trip is written to both and either one turns
 * every isolate off, so one lost write cannot leave isolates trusting. Without the D1 binding the trust stays off.
 * One per isolate.
 */
let trust: SourceTrust | undefined;
export function mergedSourceTrust(): SourceTrust {
  const e = env as unknown as { OMA_MERGED_SOURCE_TRUST?: unknown; DESK_KV?: TrustKV; SUBMISSIONS?: TrustD1 };
  return (trust ??= kvSourceTrust(() => e.DESK_KV ?? null, e.OMA_MERGED_SOURCE_TRUST, Math.random, Date.now,
    { later: waitUntilFn, record: d1TrustRecord(() => e.SUBMISSIONS ?? null) }));
}

/** ctx.waitUntil of the current request (cloudflare:workers exports it), or null where the runtime has none. */
function waitUntilFn(): ((p: Promise<unknown>) => void) | null {
  try {
    const w = (cfWorkers as unknown as { waitUntil?: (p: Promise<unknown>) => void }).waitUntil;
    return typeof w === "function" ? w : null;
  } catch {
    return null;
  }
}
