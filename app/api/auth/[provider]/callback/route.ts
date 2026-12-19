import { accountFromCookies, authSettings, identityFromCode, linkIdentity, notFound, seeOther } from "@/lib/auth";
import { clearCookie, finishFlow, FLOW_COOKIE, isProvider, newSession, providerOf, readCookie, SESSION_TTL_S, type Identity } from "@/lib/authcore";

/**
 * GET /api/auth/<provider>/callback?code=&state= : the provider sends the browser back here. The state must match the
 * signed flow cookie set by /start (same provider, under 10 minutes old); the code is exchanged with the PKCE verifier
 * (and the client secret), the identity read, the tokens dropped. Then the database signs in or links (rules in
 * lib/authcore.ts and oma_auth_link), and a new session cookie replaces any previous one.
 */
async function callback(req: Request, ctx: { params: Promise<{ provider: string }> }): Promise<Response> {
  const cfg = authSettings();
  const id = (await ctx.params).provider;
  const p = isProvider(id) ? providerOf(cfg, id) : null;
  if (!p) return notFound();
  const url = new URL(req.url);
  const cookies = req.headers.get("cookie");
  const done = clearCookie(FLOW_COOKIE);
  const checked = await finishFlow(cfg.secret, readCookie(cookies, FLOW_COOKIE), url.searchParams.get("state"), p.id);
  if ("error" in checked) return seeOther(cfg, `/login?error=${checked.error}`, [done]);
  const { flow } = checked;
  const back = flow.m === "link" ? "/account" : "/login";
  if (url.searchParams.has("error")) return seeOther(cfg, `${back}?error=denied`, [done]);
  const code = url.searchParams.get("code");
  if (!code || code.length > 2048) return seeOther(cfg, `${back}?error=provider_error`, [done]);
  let identity: Identity | null;
  try {
    identity = await identityFromCode(cfg, p, code, flow);
  } catch (e) {
    console.error("auth: provider call failed", p.id, e);
    return seeOther(cfg, `${back}?error=provider_error`, [done]);
  }
  if (!identity) return seeOther(cfg, `${back}?error=provider_error`, [done]);
  const current = await accountFromCookies(cookies, cfg);
  const session = await newSession(cfg.secret);
  const r = await linkIdentity(flow.m, current?.idHash ?? null, session.idHash, SESSION_TTL_S, identity);
  if (r.error || !r.ok) return seeOther(cfg, `${back}?error=${encodeURIComponent(r.error ?? "unavailable")}`, [done]);
  return seeOther(cfg, flow.m === "link" ? `/account?linked=${p.id}` : "/account", [done, session.cookie]);
}

export const GET = (req: Request, ctx: { params: Promise<{ provider: string }> }) => callback(req, ctx);
