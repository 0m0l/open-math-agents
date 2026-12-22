import { accountFromCookies, authSettings, notFound, seeOther, unlinkIdentity } from "@/lib/auth";
import { isProvider, sameOrigin } from "@/lib/authcore";

/** POST /api/auth/unlink (form field provider; the account page's buttons, this site only). The last way to log in stays. */
export async function POST(req: Request): Promise<Response> {
  const cfg = authSettings();
  if (!cfg.providers.length) return notFound();
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) return seeOther(cfg, "/account?error=forbidden");
  const me = await accountFromCookies(req.headers.get("cookie"), cfg);
  if (!me) return seeOther(cfg, "/login?error=not_signed_in");
  let provider: unknown = null;
  try { provider = (await req.formData()).get("provider"); } catch { /* no form */ }
  if (!isProvider(provider)) return seeOther(cfg, "/account?error=not_linked");
  const r = await unlinkIdentity(me.idHash, provider);
  return seeOther(cfg, r.error || !r.ok ? `/account?error=${encodeURIComponent(r.error ?? "unavailable")}` : "/account");
}
