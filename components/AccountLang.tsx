import { cookies } from "next/headers";
import { LangKept } from "@/components/LangSync";
import { LANGS_ENABLED } from "@/lib/flags";
import { isLang, LANG_COOKIE, LANGS, ta, tx } from "@/lib/i18n";
import { accountLang } from "@/lib/lang";

/** The language part of the account settings (docs/languages.md). It is on the page a login ends on, so the language kept with the account
 * reaches this browser at once. `session`: its SHA-256. `query`: the page's searchParams (?language=). */
export default async function AccountLang({ session, query }: { session: string; query: Promise<object> }) {
  if (!LANGS_ENABLED) return null;
  const lang = await accountLang(session), note = ((await query) as { language?: unknown }).language;
  const here = (await cookies()).get(LANG_COOKIE)?.value, shown = isLang(lang) ? lang : isLang(here) ? here : "en"; // (none kept: this browser's)
  return (<>
    {isLang(lang) && <LangKept lang={lang} />}
    <h2 id="language" {...tx("Language")} />
    {note === "saved" && lang && <p className="callout" role="status" {...tx("Your language is saved.")} />}
    {(note === "unavailable" || !lang) && <p className="callout" role={note === "unavailable" ? "alert" : undefined} {...tx("The language cannot be read or changed just now. Please try again in a few minutes.")} />}
    <form method="post" action="/api/account/lang" className="lang-form">
      {/* key: a new choice redraws the list with it selected */}
      <select key={shown} className="select" name="lang" defaultValue={shown} {...ta("aria-label", "Language of the site")}>
        {LANGS.map((l) => <option key={l.code} value={l.code} lang={l.tag}>{l.name}</option>)}
      </select>
      <button type="submit" className="btn" {...tx("Save")} />
    </form>
    <p className="sub" {...tx("Used on every device where you are logged in; on another one it can take a day, or a new login. Problems, proofs and names stay in their own language, and so do the pages not translated yet. A cookie keeps the name of the language, nothing else.")} />
    <noscript><p className="sub">The other languages need JavaScript. Without it the site is in English.</p></noscript>
  </>);
}
