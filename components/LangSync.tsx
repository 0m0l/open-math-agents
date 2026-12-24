"use client";
import { useEffect, useState } from "react";
import { usePathname } from "next/navigation";
import { isLeaving } from "@/lib/backto";
import { LANGS_ENABLED } from "@/lib/flags";
import { isLang, LANG_COOKIE, langCookie, LANGS, type Lang } from "@/lib/i18n";

const current = (): Lang => { const v = new RegExp(`(?:^|; )${LANG_COOKIE}=(\\w+)`).exec(document.cookie)?.[1]; return isLang(v) ? v : "en"; };

/** Puts a language in this browser's cookie, where the header's script reads it (lib/i18n.ts). True: it was another one, and
 * the page is worth reading again. */
export function keepLang(lang: Lang): boolean {
  if (current() === lang) return false;
  document.cookie = langCookie(lang);
  return current() === lang; // (false: cookies are blocked)
}

/** AT: when a signed-in browser last asked for the account's language. ASKED: this browser was offered its own language, or chose.
 * UNSAVED: a choice that the account did not take yet. */
const AT = "lts-lang-at", ASKED = "lts-lang-asked", UNSAVED = "lts-lang-unsaved", DAY = 86_400_000;
const read = (k: string) => { try { return localStorage.getItem(k); } catch { return null; } };
const write = (k: string, v: string | null) => { try { if (v === null) localStorage.removeItem(k); else localStorage.setItem(k, v); return true; } catch { return false; } };
const signedIn = () => document.documentElement.hasAttribute("data-in");

/** Keeps the choice with the account. Not saved (no answer in 4 s, an error): tried again on the next page. */
async function save(lang: Lang): Promise<void> {
  write(UNSAVED, lang);
  try {
    const r = await fetch("/api/account/lang", { method: "POST", headers: { Accept: "application/json" }, body: new URLSearchParams({ lang }), signal: AbortSignal.timeout(4000) });
    if (r.ok || r.status === 401) write(UNSAVED, null); // (401: the login ended; the choice stays in this browser)
  } catch { /* the next page tries again */ }
}

async function choose(lang: Lang) {
  write(ASKED, "1");
  const other = keepLang(lang);
  if (signedIn()) await save(lang);
  if (other) location.reload();
}

/** The offer, in the reader's own language: they may not read English. */
const OFFER: Record<Exclude<Lang, "en">, [say: string, yes: string, no: string]> = {
  fr: ["Ce site existe en français.", "Lire en français", "Non merci"],
  es: ["Este sitio también está en español.", "Leer en español", "No, gracias"],
  pt: ["Este site também está em português.", "Ler em português", "Não, obrigado"],
  zh: ["本站也有中文版。", "切换到中文", "不用了"],
  hi: ["यह साइट हिन्दी में भी है।", "हिन्दी में पढ़ें", "नहीं, धन्यवाद"],
};

/** Once in every page (app/layout.tsx). It answers the choice of a language (components/LangPicker.tsx); offers the browser's own
 * language once, and never changes it by itself; and in a signed-in browser asks once a day for a language chosen on another
 * device, which the next page then has. Signing in brings it at once (LangKept below). A visitor's browser sends no request for this. */
export default function LangSync() {
  const pathname = usePathname();
  const [offer, setOffer] = useState<Exclude<Lang, "en"> | null>(null);
  useEffect(() => {
    const onClick = (e: MouseEvent) => {
      const lang = (e.target as Element).closest?.("[data-set-lang]")?.getAttribute("data-set-lang");
      if (isLang(lang)) void choose(lang);
    };
    document.addEventListener("click", onClick);
    return () => document.removeEventListener("click", onClick);
  }, []);
  useEffect(() => {
    const now = current();
    document.querySelectorAll("[data-set-lang]").forEach((b) => b.setAttribute("aria-pressed", String(b.getAttribute("data-set-lang") === now)));
  }, [pathname]);
  useEffect(() => {
    if (!signedIn()) { write(UNSAVED, null); return; }
    const unsaved = read(UNSAVED);
    if (unsaved !== null) {
      if (isLang(unsaved) && unsaved === current()) void save(unsaved); else write(UNSAVED, null); // (another choice since)
      return;
    }
    if (location.pathname === "/account/work") return; // (LangKept brings it there, and reads the page again)
    if (Date.now() - Number(read(AT)) < DAY || !write(AT, String(Date.now()))) return;
    void fetch("/api/account/lang").then(async (r) => {
      const lang = r.ok ? ((await r.json()) as { lang?: unknown }).lang : null;
      if (isLang(lang)) keepLang(lang);
    }).catch(() => undefined);
  }, []);
  useEffect(() => {
    const mine = (navigator.languages?.[0] ?? navigator.language ?? "").slice(0, 2).toLowerCase();
    if (!isLang(mine) || mine === "en" || current() !== "en" || read(ASKED) !== null) return;
    if (write(ASKED, "1")) setOffer(mine); // (written when it is shown: never a second time)
  }, []);
  if (!offer) return null;
  const [say, yes, no] = OFFER[offer];
  return (
    <div className="lang-offer" role="region" aria-label={LANGS.find((l) => l.code === offer)!.name} lang={LANGS.find((l) => l.code === offer)!.tag}>
      <span>{say}</span>
      <button type="button" className="btn primary" onClick={() => void choose(offer)}>{yes}</button>
      <button type="button" className="btn" onClick={() => setOffer(null)}>{no}</button>
    </div>
  );
}

/** The account's language in this browser before a login goes back to the page it came from (lib/backto.ts): the settings, which bring it
 * otherwise, may not have arrived yet. At most 2 seconds; without an answer the next page asks. */
export async function bringLang(): Promise<void> {
  if (!LANGS_ENABLED) return;
  try {
    const r = await fetch("/api/account/lang", { signal: AbortSignal.timeout(2000) });
    if (!r.ok) throw new Error(String(r.status));
    const { lang } = (await r.json()) as { lang?: unknown };
    if (isLang(lang) && read(UNSAVED) === null) keepLang(lang);
    write(AT, String(Date.now()));
  } catch { write(AT, null); }
}

/** On the pages that have just read the account's choice (components/AccountLang.tsx). */
export function LangKept({ lang }: { lang: Lang }) {
  useEffect(() => { if (read(UNSAVED) === null && keepLang(lang) && !isLeaving()) location.reload(); }, [lang]);
  return null;
}
