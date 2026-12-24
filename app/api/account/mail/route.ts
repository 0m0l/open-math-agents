import { mailReady, removeEmail, saveEmail, setAccepted, wantAccepted } from "@/lib/accountmail";
import { accountFromCookies, authSettings, notFound, seeOther } from "@/lib/auth";
import { sameOrigin } from "@/lib/authcore";
import { readCapped } from "@/lib/deskthrottle";
import { originOfRequest, passwordProof } from "@/lib/passwordauth";

/**
 * POST /api/account/mail (components/AccountMail.tsx on /account, this site only). Field do: save | remove | prefs.
 * prefs: the box "accepted", ticked or not. With save, the same box is remembered until the address is confirmed.
 * save and remove also need the password, checked here with the same limit on tries as changing it, or a GitHub or Google
 * sign-in under 15 minutes old. The database applies that rule again (038 oma_auth_who): without either it refuses.
 */
export async function POST(req: Request): Promise<Response> {
  const cfg = authSettings();
  if (!mailReady()) return notFound();
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) return seeOther(cfg, "/account?error=forbidden");
  const me = await accountFromCookies(req.headers.get("cookie"), cfg);
  if (!me) return seeOther(cfg, "/login?error=not_signed_in");
  const form = new URLSearchParams(await readCapped(req, 8192).catch(() => ""));
  const what = form.get("do");
  const back = (m: string) => seeOther(cfg, `/account?mail=${m}#email`);
  const ticked = form.get("accepted") === "1";
  if (what === "prefs") return back((await setAccepted(me.account.account, ticked)) ? (ticked ? "on" : "off") : "unavailable");
  if (what !== "save" && what !== "remove") return back("unavailable");

  const proof = await passwordProof(cfg.secret, me, cfg.passwords ? form.get("password") ?? "" : "");
  if ("error" in proof) return back(proof.error);
  const who = { session: me.idHash, hash: proof.hash, from: originOfRequest(cfg.secret, req) };
  const r = what === "save" ? await saveEmail(who, form.get("email") ?? "") : await removeEmail(who);
  if (what === "save" && !("error" in r) && form.has("asked")) await wantAccepted(me.account.account, ticked);
  return back("error" in r ? r.error : what === "save" ? "check" : "removed");
}
