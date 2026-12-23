import { mailRoom, tellLogin } from "@/lib/accountmail";
import { accountFromCookies, authSettings, identityFromCode, linkIdentity, notFound, seeOther } from "@/lib/auth";
import { clearCookie, finishFlow, flowSession, FLOW_COOKIE, isProvider, newSession, providerOf, PROVIDERS, readCookie, SESSION_TTL_S, type Identity } from "@/lib/authcore";
import { settleName } from "@/lib/heldname";
import { originOfRequest, providerTake } from "@/lib/passwordauth";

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
  const current = await accountFromCookies(cookies, cfg);
  // A link goes to the login that asked for it, even if somebody else logged in on this browser meanwhile.
  if (!flowSession(flow, current?.idHash ?? null)) return seeOther(cfg, `${current ? "/account" : "/login"}?error=link_session`, [done]);
  const code = url.searchParams.get("code");
  if (!code || code.length > 2048) return seeOther(cfg, `${back}?error=provider_error`, [done]);
  let identity: Identity | null;
  try {
    identity = await identityFromCode(cfg, p, code, flow);
  } catch {
    console.error("auth: provider call failed", p.id);
    return seeOther(cfg, `${back}?error=provider_error`, [done]);
  }
  if (!identity) return seeOther(cfg, `${back}?error=provider_error`, [done]);
  const wait = flow.m === "login" ? await providerTake(cfg.secret, req) : null;
  if (wait) return seeOther(cfg, `${back}?error=${wait}`, [done]);
  if (id === "github") await settleName(cfg, identity);
  const session = await newSession(cfg.secret);
  const r = await linkIdentity(flow.m, current?.idHash ?? null, session.idHash, SESSION_TTL_S, identity, mailRoom(), originOfRequest(cfg.secret, req));
  if (r.error || !r.ok) return seeOther(cfg, `${back}?error=${encodeURIComponent(r.error ?? "unavailable")}`, [done]);
  if (r.mail && r.email) await tellLogin(r.mail, r.email, PROVIDERS[p.id].label, "added");
  return seeOther(cfg, flow.m === "link" ? `/account?linked=${p.id}` : "/account", [done, session.cookie]);
}

export const GET = (req: Request, ctx: { params: Promise<{ provider: string }> }) => callback(req, ctx);
