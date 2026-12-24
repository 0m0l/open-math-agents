import { LANGS_ENABLED } from "@/lib/flags";
import { LANGS, N, ta, tas, tx } from "@/lib/i18n";

/**
 * The choice of a language for anyone, signed in or not: in the header, in the phone's menu and in the footer. The same bytes on
 * every page for everyone; components/LangSync.tsx answers the clicks and marks the language in use. Each language is
 * written in itself, never translated.
 */
export default function LangChoice() {
  return (
    <div className="lang-choice" role="group" {...ta("aria-label", "Language of the site")}>
      {LANGS.map((l) => <button key={l.code} type="button" data-set-lang={l.code} lang={l.tag}>{l.name}</button>)}
    </div>
  );
}

/** The globe of the header. On phones (640 px and less) the choice is in the menu (LangGroup). */
export function LangMenu() {
  if (!LANGS_ENABLED) return null;
  return (
    <details className="drop lang-menu" name="nav-menu">
      <summary {...tas({ title: N("Language"), "aria-label": N("Language") })}>
        <svg viewBox="0 0 24 24" width="18" height="18" fill="none" stroke="currentColor" strokeWidth="2" strokeLinecap="round" aria-hidden="true">
          <circle cx="12" cy="12" r="9" /><path d="M3 12h18M12 3c5 5.5 5 12.5 0 18M12 3c-5 5.5-5 12.5 0 18" />
        </svg>
      </summary>
      <div className="menu"><LangChoice /></div>
    </details>
  );
}

export function LangGroup() {
  return LANGS_ENABLED ? <div className="mobile-menu-group lang-group"><p {...tx("Language")} /><LangChoice /></div> : null;
}
