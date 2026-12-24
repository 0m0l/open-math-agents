/**
 * The site in other languages (docs/languages.md). Every page is written, rendered and cached in English, the same for
 * everyone. A sentence that can be translated is marked with tx(), tr(), ta(), num(), agoT() or dayT(): the mark is the
 * sentence's own short hash, in a data attribute. In the browser of a person who chose another language,
 * the script of langHead() loads one static file (scripts/build_i18n.mjs), which puts the translation of each marked sentence in its
 * place before it is painted. For everyone else worker/entry.ts takes the marks off the page before it is sent or stored. A sentence
 * without a translation, or changed since it was translated, stays in English.
 *
 * Client-safe and without imports: also loaded by the tests and by scripts/build_i18n.mjs.
 */

/** NEXT_PUBLIC_LANGS=1 switches it on (also lib/flags.ts). Off, nothing is marked and the pages are as they were. */
const ENABLED = process.env.NEXT_PUBLIC_LANGS === "1";
/** On the server, always marked. In the browser only where a translation is loaded: the page of the others has no marks. */
const on = () => ENABLED && (typeof document === "undefined" || document.documentElement.hasAttribute("data-lang"));
/** What every mark starts with until worker/entry.ts has read it: a word it made up. Empty in the browser and in the tests. */
const word = () => (globalThis as unknown as Record<symbol, string | undefined>)[Symbol.for("lts.marks")] ?? "";
/** Longer, the values of a sentence would travel outside its props (React's payload), where the marks are not taken off: it stays in English. */
const VARS_MAX = 900;

/** `code`: what is stored and what the cookie says. `tag`: the html lang attribute, and the format of dates and numbers. */
export const LANGS = [
  { code: "en", tag: "en", name: "English" },
  { code: "fr", tag: "fr", name: "Français" },
  { code: "es", tag: "es", name: "Español" },
  { code: "pt", tag: "pt-BR", name: "Português" },
  { code: "zh", tag: "zh-Hans", name: "中文" },
  { code: "hi", tag: "hi", name: "हिन्दी" },
] as const;
export type Lang = (typeof LANGS)[number]["code"];
export const isLang = (v: unknown): v is Lang => LANGS.some((l) => l.code === v);

/** Says which language, and nothing else: chosen in the header, the menu or the footer by anyone (components/LangPicker.tsx), or
 * kept with an account. It stays after logging out. Not HttpOnly: the page's own script reads it. */
export const LANG_COOKIE = "lts_lang";
export const LANG_TTL_S = 365 * 86_400;
export const langCookie = (lang: Lang) => `${LANG_COOKIE}=${lang === "en" ? "" : lang}; Path=/; Max-Age=${lang === "en" ? 0 : LANG_TTL_S}; Secure; SameSite=Lax`;

/** The script in <head>, as its props: only the page of a person who chose a language has it (between two words, worker/entry.ts
 * empties it for everyone else). It does nothing without the cookie. The file is written into the page while it is read
 * (document.write), so the words are there before the first paint; one from the site's own address, kept for a
 * year. No < or > in it: worker/entry.ts reads a page up to a >. */
export const langHead = (files: Record<Exclude<Lang, "en">, string>) => ({ dangerouslySetInnerHTML: { __html:
  `${word()}{try{let m=/(?:^|; )${LANG_COOKIE}=(${LANGS.slice(1).map((l) => l.code).join("|")})(?:;|$)/.exec(document.cookie);` +
  `if(m)document.write('\\x3cscript charset="utf-8" src="'+${JSON.stringify(files).replace(/</g, "\\u003c")}[m[1]]+'"\\x3e\\x3c/script\\x3e')}catch(e){}}${word()}` } });

/** The mark of an English sentence (FNV-1a, 32 bits). tests/i18n.test.mjs checks that no two sentences share one. */
export function sentenceId(s: string): string {
  let h = 2166136261;
  for (let i = 0; i < s.length; i++) h = Math.imul(h ^ s.charCodeAt(i), 16777619) >>> 0;
  return h.toString(36);
}

export type Vars = Record<string, string | number>;
/** A value's name says how it is read (docs/languages.md): {day…} an ISO day, written "21 December"; {dur…} a duration, "45 minutes" or
 * "3 h 20 min"; {word…} another sentence of the files, such as the name of a field. The browser part writes them in the reader's language. */
const en = (x: string | number, k: string) => (typeof x === "number" ? x.toLocaleString("en-US")
  : /^day/.test(k) && /^\d{4}-\d\d-\d\d$/.test(x) ? new Date(x).toLocaleDateString("en-GB", { day: "numeric", month: "long", timeZone: "UTC" }) : x);
const fill = (s: string, vars?: Vars) => (vars ? s.replace(/\{(\w+)\}/g, (all, k: string) => (k in vars ? en(vars[k], k) : all)) : s);
type Mark = { suppressHydrationWarning?: true; "data-t"?: string; "data-v"?: string };
// suppressHydrationWarning: the words may already be translated when React starts, a difference it must leave alone.
const values = (vars?: Vars) => (vars ? { "data-v": word() + JSON.stringify(vars) } : {});
const long = (vars?: Vars) => vars !== undefined && JSON.stringify(vars).length > VARS_MAX;
const mark = (s: string, vars?: Vars): Mark => (on() && !long(vars) ? { "data-t": word() + sentenceId(s), ...values(vars), suppressHydrationWarning: true } : {});

/** For the extraction only: marks an English sentence kept in a table and given to tx() later. */
export const N = <T extends string>(s: T): T => s;

/** A plain sentence, as the props of the element that holds it: <h2 {...tx("Where to start")} />. {name} is a value: a
 * number is written in the reader's format, a text as it is. */
export function tx(s: string, vars?: Vars): Mark & { children: string } {
  return { ...mark(s, vars), children: fill(s, vars) };
}

const shapes = new Map<string, { re: RegExp; names: string[] }>();
/** A text already put together elsewhere (a state, a reason), as the first sentence of `list` (in N()) it is written like, with its
 * values: "Last merge 12:04 UTC." is "Last merge {time}.". {n}, {n1}… are numbers. Like none of them, it is shown as it is, in English. */
export function fit(text: string, list: readonly string[]): Mark & { children: string } {
  if (on()) for (const s of list) {
    let x = shapes.get(s);
    if (!x) {
      const names = [...s.matchAll(/\{(\w+)\}/g)].map((m) => m[1]);
      shapes.set(s, x = { names, re: new RegExp(`^${s.split(/\{\w+\}/).map((p) => p.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")).reduce((a, p, i) => `${a}${/^n\d*$/.test(names[i - 1]) ? "(\\d[\\d,]*)" : "(.+?)"}${p}`)}$`) });
    }
    const m = x.re.exec(text), { names } = x;
    if (m) return tx(s, names.length ? Object.fromEntries(names.map((k, i) => [k, /^n\d*$/.test(k) ? Number(m[i + 1].replace(/,/g, "")) : m[i + 1]])) : undefined);
  }
  return { children: text };
}

const esc = (s: string) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
type Tag = string | { href?: string; className?: string; title?: string };
const attrs = (t: Tag | undefined) => {
  if (!t) return "";
  const { href, className, title } = typeof t === "string" ? { href: t } as { href: string; className?: string; title?: string } : t;
  if (href && !/^(\/(?!\/)|#|https:\/\/)/.test(href)) throw new Error(`tr: not a link of this site or https: ${href}`);
  return (href ? ` href="${esc(href)}"${href.startsWith("https://") ? ' target="_blank" rel="noreferrer"' : ""}` : "") + (className ? ` class="${esc(className)}"` : "") + (title ? ` title="${esc(title)}"` : "");
};
/** A sentence with elements in it: <p {...tr("See <a>the feed</a>.", { a: "/feed" })} />. Elements: a, b, em, code, span, br,
 * with a number when there are several of one kind (a1, a2). Everything but those tags is escaped, values and addresses too. */
export function tr(s: string, tags: Record<string, Tag> = {}, vars?: Vars): Mark & { dangerouslySetInnerHTML: { __html: string } } {
  const html = s.split(/(<\/?(?:a|b|em|code|span|br)\d*>)/).map((part) => {
    const m = /^<(\/?)([a-z]+)(\d*)>$/.exec(part);
    return m ? `<${m[1]}${m[2]}${m[1] ? "" : attrs(tags[m[2] + m[3]])}>` : esc(fill(part, vars));
  }).join("");
  return { ...mark(s, vars), dangerouslySetInnerHTML: { __html: html } };
}

/** A sentence in an attribute (placeholder, title, aria-label, data-label): <input {...ta("placeholder", "Find a handle…")} />. */
export const ta = (attr: string, s: string, vars?: Vars) => tas({ [attr]: s }, vars);
/** Several attributes of one element, each sentence in N(). */
export function tas(list: Record<string, string>, vars?: Vars): Record<string, unknown> {
  const all = Object.entries(list);
  return { ...Object.fromEntries(all.map(([k, s]) => [k, fill(s, vars)])),
    ...(on() && !long(vars) ? { "data-ta": word() + all.map(([k, s]) => `${k}:${sentenceId(s)}`).join(";"), ...values(vars), suppressHydrationWarning: true } : {}) };
}

/** A number alone in its element. */
export const num = (x: number) => ({ ...(on() ? { "data-n": word(), suppressHydrationWarning: true as const } : {}), children: x.toLocaleString("en-US") });
/** "5 min ago" alone in its element: the text of lib/time.ts ago(). */
export const agoT = (text: string) => ({ ...(on() ? { "data-ago": word(), suppressHydrationWarning: true as const } : {}), children: text });
/** A day alone in its element ("3 Dec", or "3 Dec 2026"), UTC. */
export const dayT = (iso: string | number, year = false) => ({
  ...(on() ? { "data-d": word() + new Date(iso).toISOString().slice(0, 10) + (year ? "y" : ""), suppressHydrationWarning: true as const } : {}),
  children: new Date(iso).toLocaleDateString("en-GB", { day: "numeric", month: "short", ...(year ? { year: "numeric" as const } : {}), timeZone: "UTC" }),
});
