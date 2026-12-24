import { authSettings, notFound, seeOther } from "@/lib/auth";
import { confirmEmail, mailLinksOpen } from "@/lib/accountmail";
import { sameOrigin } from "@/lib/authcore";
import { readCapped } from "@/lib/deskthrottle";

/** POST /api/mail/confirm (the button of /account/email#confirm=…): uses the token, sent in the body only. No login: the link may be opened on another device. */
export async function POST(req: Request): Promise<Response> {
  if (!mailLinksOpen()) return notFound();
  const cfg = authSettings();
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) return seeOther(cfg, "/account/email?done=invalid");
  const form = new URLSearchParams(await readCapped(req, 2048).catch(() => ""));
  const r = await confirmEmail(form.get("t"));
  return seeOther(cfg, `/account/email?done=${r === "ok" ? "confirmed" : r}`);
}
