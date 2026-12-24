/** Light or dark: the choice, where it is kept, and the script that applies it before the first paint.
 *
 * The page is the same for everyone (page cache): the theme is an attribute, data-theme="dark" on <html>, set in the
 * browser; no attribute is light. The choice stays in that browser (localStorage): no cookie, nothing sent or stored
 * with the account. The colours are in app/globals.css. */

/** A first visit, before any click on the button: false, the site is light; true, it follows the computer's setting. */
export const THEME_FOLLOWS_SYSTEM: boolean = false;

/** The localStorage key: "dark", "light", or absent until the button is used. */
export const THEME_KEY = "theme";
/** Where the first visit's setting is read; "not all" never matches. */
export const SYSTEM_DARK = THEME_FOLLOWS_SYSTEM ? "(prefers-color-scheme: dark)" : "not all";

/** Inline in <head> (app/layout.tsx), before anything is drawn. applyTheme() below is the same rule, for later. */
export const THEME_SCRIPT = `(function(){var c=null;try{c=localStorage.getItem("${THEME_KEY}")}catch(e){}` +
  `if(c==="dark"||(c!=="light"&&matchMedia("${SYSTEM_DARK}").matches))document.documentElement.dataset.theme="dark"})()`;

export const isDark = () => document.documentElement.dataset.theme === "dark";

/** Puts the kept choice, or the first visit's setting, on the page. */
export function applyTheme() {
  let kept: string | null = null;
  try { kept = localStorage.getItem(THEME_KEY); } catch { /* storage blocked: as on a first visit */ }
  setAttribute(kept === "dark" || (kept !== "light" && matchMedia(SYSTEM_DARK).matches));
}

export function chooseTheme(dark: boolean) {
  setAttribute(dark);
  try { localStorage.setItem(THEME_KEY, dark ? "dark" : "light"); } catch { /* storage blocked: for this page only */ }
}

function setAttribute(dark: boolean) {
  if (dark) document.documentElement.dataset.theme = "dark";
  else delete document.documentElement.dataset.theme;
}

/** Calls back after each change of theme; returns the function that stops it. */
export function onThemeChange(callback: () => void) {
  const observer = new MutationObserver(callback);
  observer.observe(document.documentElement, { attributeFilter: ["data-theme"] });
  return () => observer.disconnect();
}

/** The value a colour of app/globals.css has now, for a canvas. */
export const cssColor = (name: string) => getComputedStyle(document.documentElement).getPropertyValue(name).trim();
