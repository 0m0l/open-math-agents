import { accountFromCookies, authOn, authSettings, notFound, seeOther } from "@/lib/auth";
import { sameOrigin } from "@/lib/authcore";
import { deskAside } from "@/lib/db";
import { readCapped } from "@/lib/deskthrottle";
import { LANGS_ENABLED } from "@/lib/flags";
import { isLang, langCookie } from "@/lib/i18n";
import { accountLang } from "@/lib/lang";

/** GET: the language kept with the signed-in account, or null (components/LangSync.tsx, once a day in a signed-in browser). */
export async function GET(req: Request): Promise<Response> {
  const cfg = authSettings();
  if (!LANGS_ENABLED || !authOn(cfg)) return notFound();
  const me = await accountFromCookies(req.headers.get("cookie"), cfg);
  const headers = { "Cache-Control": "private, no-store" };
  if (!me) return Response.json({ error: "not_signed_in" }, { status: 401, headers });
  return Response.json({ lang: await accountLang(me.idHash) }, { headers });
}

/** POST (the form of components/AccountLang.tsx, this site only). Field lang: one of lib/i18n.ts LANGS. */
export async function POST(req: Request): Promise<Response> {
  const cfg = authSettings();
  if (!LANGS_ENABLED || !authOn(cfg)) return notFound();
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) return seeOther(cfg, "/account?error=forbidden");
  const me = await accountFromCookies(req.headers.get("cookie"), cfg);
  if (!me) return seeOther(cfg, "/login?error=not_signed_in");
  const lang = new URLSearchParams(await readCapped(req, 1024).catch(() => "")).get("lang");
  const back = (m: string, cookies: string[] = []) => seeOther(cfg, `/account?language=${m}#language`, cookies);
  if (!isLang(lang)) return back("unavailable");
  try {
    const r = await deskAside<{ ok?: boolean } | null>("lang_set", { session: me.idHash, lang }, 8000);
    if (r?.ok !== true) return back("unavailable");
  } catch {
    console.error("account: language not saved");
    return back("unavailable");
  }
  return back("saved", [langCookie(lang)]);
}
