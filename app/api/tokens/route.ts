import { guarded, json } from "@/lib/desk";
import { readLimited } from "@/lib/submitcore";
import { githubKeys } from "@/lib/submitenv";
import { accepts, signedReport } from "@/lib/tokenusage";
import { creditLookup, publicTokens } from "@/lib/tokenenv";

export const POST = guarded(async (req: Request) => {
  const text = await readLimited(req, 8000);
  if (text === null) return json({ error: "too_large" }, 413);
  let body: unknown;
  try { body = JSON.parse(text); } catch { return json({ error: "bad_request" }, 400); }
  const r = await signedReport(body, githubKeys, Date.now());
  if ("error" in r) return json({ error: r.error }, r.status);
  try {
    let ref = "";
    if (r.model !== "withdraw") {
      const c = await creditLookup()(r.problem);
      if (!c || !accepts(c, r)) return json({ error: "no_matching_solution_author_and_model" }, 409);
      ref = c.ref;
    }
    const changed = await publicTokens().put(r, ref);
    return changed ? json({ ok: true }) : json({ error: "stale_or_missing_report" }, 409);
  } catch { return json({ error: "unavailable" }, 503); }
});
