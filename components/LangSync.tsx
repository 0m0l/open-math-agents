"use client";
import { useEffect } from "react";
import { isLang, LANG_COOKIE, langCookie, type Lang } from "@/lib/i18n";

/** Puts the language kept with the account in this browser's cookie, where the header's script reads it (lib/i18n.ts). True:
 * it was another one, and the page is worth reading again. */
export function keepLang(lang: Lang): boolean {
  const now = /(?:^|; )lts_lang=(\w+)/.exec(document.cookie)?.[1] ?? "en";
  if (now === lang) return false;
  document.cookie = langCookie(lang);
  return (new RegExp(`(?:^|; )${LANG_COOKIE}=(\\w+)`).exec(document.cookie)?.[1] ?? "en") === lang; // (false: cookies are blocked)
}

const AT = "lts-lang-at", DAY = 86_400_000;

/** A language chosen on another device: a browser that is signed in asks for it once a day, never for anyone else. The next
 * page is then in that language. Signing in brings it at once (LangKept below, on /account). */
export default function LangSync() {
  useEffect(() => {
    if (!document.documentElement.hasAttribute("data-in")) return;
    let last = 0;
    try { last = Number(localStorage.getItem(AT)); localStorage.setItem(AT, String(Date.now())); if (Date.now() - last < DAY) return; } catch { return; }
    void fetch("/api/account/lang").then(async (r) => {
      const lang = r.ok ? ((await r.json()) as { lang?: unknown }).lang : null;
      if (isLang(lang)) keepLang(lang);
    }).catch(() => undefined);
  }, []);
  return null;
}

/** On /account (components/AccountLang.tsx), which has just read the choice. */
export function LangKept({ lang }: { lang: Lang }) {
  useEffect(() => { if (keepLang(lang)) location.reload(); }, [lang]);
  return null;
}
