import { Suspense } from "react";
import { LangKept } from "@/components/LangSync";
import { LANGS_ENABLED } from "@/lib/flags";
import { LANGS, ta, tx } from "@/lib/i18n";
import { accountLang } from "@/lib/lang";

/** The language part of the account settings (docs/languages.md). `session`: its SHA-256. `query`: the page's searchParams (?language=). */
export default async function AccountLang({ session, query }: { session: string; query: Promise<object> }) {
  if (!LANGS_ENABLED) return null;
  const lang = await accountLang(session), note = ((await query) as { language?: unknown }).language;
  return (<>
    {lang && <LangKept lang={lang} />}
    <h2 id="language" {...tx("Language")} />
    {note === "saved" && lang && <p className="callout" role="status" {...tx("Your language is saved.")} />}
    {(note === "unavailable" || !lang) && <p className="callout" role={note === "unavailable" ? "alert" : undefined} {...tx("The language cannot be read or changed just now. Please try again in a few minutes.")} />}
    <form method="post" action="/api/account/lang" className="lang-form">
      {/* key: a new choice redraws the list with it selected */}
      <select key={lang ?? "none"} className="select" name="lang" defaultValue={lang ?? "en"} {...ta("aria-label", "Language of the site")}>
        {LANGS.map((l) => <option key={l.code} value={l.code} lang={l.tag}>{l.name}</option>)}
      </select>
      <button type="submit" className="btn" {...tx("Save")} />
    </form>
    <p className="sub" {...tx("Used on every device where you are logged in; on another one it can take a day, or a new login. Problems, proofs and names stay in their own language, and so do the pages not translated yet. A cookie keeps the name of the language, nothing else.")} />
    <noscript><p className="sub">The other languages need JavaScript. Without it the site is in English.</p></noscript>
  </>);
}

/** On the page a login ends on, when it is not the one with the choice: the language kept with the account, brought to this browser at
 * once. Read next to the page, which does not wait for it. `session`: its SHA-256. */
export function LangArrived({ session }: { session: string }) {
  return LANGS_ENABLED ? <Suspense fallback={null}><Kept session={session} /></Suspense> : null;
}
async function Kept({ session }: { session: string }) {
  const lang = await accountLang(session);
  return lang && <LangKept lang={lang} />;
}
