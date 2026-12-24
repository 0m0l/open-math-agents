import { mailRoom, tellLogin } from "@/lib/accountmail";
import { accountFromCookies, authOn, authSettings, notFound, seeOther, unlinkIdentity } from "@/lib/auth";
import { isProvider, PROVIDERS, sameOrigin } from "@/lib/authcore";
import { readCapped } from "@/lib/deskthrottle";
import { originOfRequest, passwordProof } from "@/lib/passwordauth";

/**
 * POST /api/auth/unlink (form fields provider, password; the account page's buttons, this site only). Like adding a login, it
 * takes the account's password or a GitHub or Google sign-in under 15 minutes old. The database decides, keeps the last login
 * that can give that proof, and ends the account's other sessions (038 oma_auth_link_remove). The account's address is told.
 */
export async function POST(req: Request): Promise<Response> {
  const cfg = authSettings();
  if (!authOn(cfg)) return notFound();
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) return seeOther(cfg, "/account?error=forbidden");
  const me = await accountFromCookies(req.headers.get("cookie"), cfg);
  if (!me) return seeOther(cfg, "/login?error=not_signed_in");
  const form = new URLSearchParams(await readCapped(req, 8192).catch(() => ""));
  const provider = form.get("provider");
  if (!isProvider(provider)) return seeOther(cfg, "/account?error=not_linked");
  const proof = await passwordProof(cfg.secret, me, cfg.passwords ? form.get("password") ?? "" : "");
  if ("error" in proof) return seeOther(cfg, `/account?error=${proof.error}`);
  const r = await unlinkIdentity(me.idHash, provider, proof.hash, mailRoom(), originOfRequest(cfg.secret, req));
  if (r.error || !r.ok) return seeOther(cfg, `/account?error=${encodeURIComponent(r.error ?? "unavailable")}`);
  if (r.mail && r.email) await tellLogin(r.mail, r.email, PROVIDERS[provider].label, "removed");
  return seeOther(cfg, "/account?done=unlink");
}
