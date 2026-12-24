import { authOn, authSettings, notFound, seeOther, sessionFromCookies } from "@/lib/auth";
import { sameOrigin } from "@/lib/authcore";
import { deskAside } from "@/lib/db";
import { readCapped } from "@/lib/deskthrottle";
import { LANGS_ENABLED } from "@/lib/flags";
import { isLang, langCookie } from "@/lib/i18n";
import { accountLang } from "@/lib/lang";

/** GET: the language kept with the signed-in account, "unset" or null (components/LangSync.tsx, once a day in a signed-in browser). */
export async function GET(req: Request): Promise<Response> {
  const cfg = authSettings();
  if (!LANGS_ENABLED || !authOn(cfg)) return notFound();
  const { me, unread } = await sessionFromCookies(req.headers.get("cookie"), cfg);
  const headers = { "Cache-Control": "private, no-store" };
  if (!me) return Response.json({ error: unread ? "unavailable" : "not_signed_in" }, { status: unread ? 503 : 401, headers });
  return Response.json({ lang: await accountLang(me.idHash) }, { headers });
}

/** POST (the form of components/AccountLang.tsx, and the header's choice, which asks for JSON; this site only). Field lang: one of lib/i18n.ts LANGS. */
export async function POST(req: Request): Promise<Response> {
  const cfg = authSettings();
  if (!LANGS_ENABLED || !authOn(cfg)) return notFound();
  const json = (req.headers.get("accept") ?? "").includes("application/json");
  const said = (status: number) => Response.json({ saved: status === 200 }, { status, headers: { "Cache-Control": "private, no-store" } });
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) return json ? said(403) : seeOther(cfg, "/account?error=forbidden");
  const { me, unread } = await sessionFromCookies(req.headers.get("cookie"), cfg);
  if (!me) return json ? said(unread ? 503 : 401) /* (503: the browser keeps the choice and sends it again, components/LangSync.tsx) */ : seeOther(cfg, "/login?error=not_signed_in");
  const lang = new URLSearchParams(await readCapped(req, 1024).catch(() => "")).get("lang");
  const back = (m: string, cookies: string[] = []) => json ? said(m === "saved" ? 200 : 503) : seeOther(cfg, `/account?language=${m}#language`, cookies);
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
