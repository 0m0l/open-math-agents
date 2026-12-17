import { accountFromCookies, authSettings, notFound, seeOther } from "@/lib/auth";
import { authorizeUrl, isProvider, linkRefusal, providerOf, PROVIDERS, redirectUri, sameOrigin, startFlow } from "@/lib/authcore";

/**
 * POST /api/auth/<provider>/start (form field mode = login | link), from the buttons of /login and /account: a POST
 * from this site only (Origin checked), so another site cannot start a link in a visitor's name. Sets the signed flow
 * cookie (state, PKCE verifier, nonce; 10 minutes) and sends the browser to the provider. 404 when the provider is off.
 */
async function start(req: Request, ctx: { params: Promise<{ provider: string }> }): Promise<Response> {
  const cfg = authSettings();
  const id = (await ctx.params).provider;
  const p = isProvider(id) ? providerOf(cfg, id) : null;
  if (!p) return notFound();
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) {
    return new Response("Forbidden: not a request from this site\n", { status: 403, headers: { "Content-Type": "text/plain; charset=utf-8", "Cache-Control": "no-store" } });
  }
  // The callback comes back to the configured address (cfg.base): the flow cookie must be set on that host.
  if (new URL(req.url).origin !== new URL(cfg.base).origin) return seeOther(cfg, "/login");
  let mode: "login" | "link" = "login";
  try {
    const form = await req.formData();
    if (form.get("mode") === "link") mode = "link";
  } catch { /* no form: sign in */ }
  if (mode === "link") {
    const me = await accountFromCookies(req.headers.get("cookie"), cfg);
    const refusal = linkRefusal(mode, p.id, Boolean(me), me?.account.identities.map((i) => i.provider) ?? []);
    if (refusal) return seeOther(cfg, `${me ? "/account" : "/login"}?error=${refusal}`);
  }
  const { flow, challenge, cookie } = await startFlow(cfg.secret, p.id, mode);
  return seeOther(cfg, authorizeUrl(PROVIDERS[p.id], p.clientId, redirectUri(cfg.base, p.id), flow, challenge), [cookie]);
}

export const POST = (req: Request, ctx: { params: Promise<{ provider: string }> }) => start(req, ctx);
export const GET = async (_req: Request, ctx: { params: Promise<{ provider: string }> }) => {
  // A plain link to /start is not a way in (CSRF): the buttons POST. Off: 404 like every other auth route.
  const cfg = authSettings();
  const id = (await ctx.params).provider;
  return isProvider(id) && providerOf(cfg, id) ? seeOther(cfg, "/login") : notFound();
};
