import { POST as single } from "../route";
import { json, guarded } from "@/lib/desk";
import { commitCredits } from "@/lib/db";
import { verifyWorkflowToken } from "@/lib/ghoidc";
import { creditBatch, withBatchTokens, MAX_CREDIT_BATCH_ITEMS } from "@/lib/creditbatch";

/** { oidc, items: [the existing verdict payload, without oidc] }, in input order. */
export const POST = guarded(async (req: Request) => withBatchTokens(async () => {
  if (process.env.OMA_HETZNER_ORIGIN) return json({ error: "legacy_credit_retired" }, 410);
  // A disabled response guarantees no preparation or write ran, so clients may safely use singles.
  if (process.env.OMA_CREDIT_BATCH !== "1") return json({ error: "batch_disabled" }, 503);
  const body = await req.json().catch(() => null);
  if (!body || !Array.isArray(body.items) || body.items.length < 1 || body.items.length > MAX_CREDIT_BATCH_ITEMS)
    return json({ error: "bad_request", hint: `send oidc and 1–${MAX_CREDIT_BATCH_ITEMS} items` }, 400);
  if (!await verifyWorkflowToken(body.oidc)) return json({ error: "unauthorized" }, 401);
  const results = await creditBatch(body.items, async item => {
    if (!item || typeof item !== "object" || Array.isArray(item)) return json({ error: "bad_request" }, 400);
    // Only the verified envelope supplies authentication. Never forward a maintainer header or an item token.
    return single(new Request(req.url.replace(/\/batch$/, ""), {
      method: "POST", headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ ...item, oidc: body.oidc }),
    }));
  }, commitCredits);
  return json({ results });
}));
