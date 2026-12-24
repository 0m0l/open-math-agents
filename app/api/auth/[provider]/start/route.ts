import { accountFromCookies, askLink, authSettings, notFound, seeOther } from "@/lib/auth";
import { authorizeUrl, isProvider, linkRefusal, providerOf, PROVIDERS, redirectUri, sameOrigin, startFlow } from "@/lib/authcore";
import { readCapped } from "@/lib/deskthrottle";
import { passwordProof } from "@/lib/passwordauth";
import { signOutOn } from "@/lib/signout";

/**
 * POST /api/auth/<provider>/start (form field mode = login | link), from the buttons of /login and /account: a POST
 * from this site only (Origin checked), so another site cannot start a link in a visitor's name. Sets the signed flow
 * cookie (state, PKCE verifier, nonce; 10 minutes) and sends the browser to the provider. 404 when the provider is off.
 * pick = 1 with a login (the page after signing out): the provider is asked to show its account picker.
 * A link adds a way into the account, so an open session is not enough: it takes the field password, or a GitHub or Google
 * sign-in under 15 minutes old. The database keeps that proof and the callback needs it (038 oma_auth_link_ask, _add).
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
  let mode: "login" | "link" = "login", password = "";
  const form = new URLSearchParams(await readCapped(req, 8192).catch(() => "")); // (no form: sign in)
  if (form.get("mode") === "link") mode = "link";
  const pick = mode === "login" && signOutOn() && form.get("pick") === "1";
  if (cfg.passwords) password = form.get("password") ?? "";
  let session: string | null = null;
  if (mode === "link") {
    const me = await accountFromCookies(req.headers.get("cookie"), cfg);
    const refusal = linkRefusal(mode, p.id, Boolean(me), me?.account.identities.map((i) => i.provider) ?? []);
    if (refusal) return seeOther(cfg, `${me ? "/account" : "/login"}?error=${refusal}`);
    if (me) {
      const proof = await passwordProof(cfg.secret, me, password);
      const no = "error" in proof ? proof.error : await askLink(me.idHash, p.id, proof.hash);
      if (no) return seeOther(cfg, `/account?error=${no}`);
      session = me.idHash;
    }
  }
  const { flow, challenge, cookie } = await startFlow(cfg.secret, p.id, mode, Date.now(), session);
  return seeOther(cfg, authorizeUrl(PROVIDERS[p.id], p.clientId, redirectUri(cfg.base, p.id), flow, challenge, pick), [cookie]);
}

export const POST = (req: Request, ctx: { params: Promise<{ provider: string }> }) => start(req, ctx);
export const GET = async (_req: Request, ctx: { params: Promise<{ provider: string }> }) => {
  // A plain link to /start is not a way in (CSRF): the buttons POST. Off: 404 like every other auth route.
  const cfg = authSettings();
  const id = (await ctx.params).provider;
  return isProvider(id) && providerOf(cfg, id) ? seeOther(cfg, "/login") : notFound();
};
