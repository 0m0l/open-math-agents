/** Styles of the physics section and of its card on the home page, shipped only while the section is on
 * (NEXT_PUBLIC_PHYSICS=1): rendered as a <style> element by the pages that need them, never added to app/globals.css,
 * so that with the flag off the site's stylesheet, and every page, stays exactly as it was.
 *
 * --phys is the violet of the physics card on the home page (HOME_DOMAINS_CSS only). The physics pages themselves use the
 * site's blue --accent, like the mathematics pages (PHYSICS_SECTION_CSS). The site has no dark theme; if one is added,
 * redefine --phys, --phys-hover and --phys-tint there too. */
export const PHYSICS_TOKENS = ":root{--phys:#7a3e9d;--phys-hover:#5f2e7b;--phys-tint:#f5eefa}";

/** Home page, design D: two cards under the hero title, mathematics (blue) and physics (violet). */
export const HOME_DOMAINS_CSS = PHYSICS_TOKENS + `
.hero.hero-domains h1{margin-bottom:22px}
.domains{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:16px;margin:0 0 26px}
.domain{display:flex;flex-direction:column;align-items:flex-start;border:1px solid var(--line-2);border-radius:var(--radius);padding:20px 22px;text-decoration:none;color:var(--text);background:var(--bg)}
.domain.math{border-color:var(--accent);box-shadow:inset 0 0 0 1px var(--accent)}
.domain.math:hover{background:var(--accent-tint)}
.domain.phys:hover{border-color:var(--phys);background:var(--phys-tint)}
.domain .k{font-size:.78rem;font-weight:700;letter-spacing:.06em;text-transform:uppercase;color:var(--accent)}
.domain.phys .k{color:var(--phys)}
.domain .n{font-family:var(--serif);font-size:2.4rem;line-height:1.1;margin:6px 0 4px;font-variant-numeric:tabular-nums}
.domain .n.soon{font-size:1.6rem;margin:10px 0 8px}
.domain p{margin:0;color:var(--muted);font-size:.92rem}
.domain .go{display:inline-block;margin-top:auto;padding-top:12px;font-weight:600;font-size:.92rem;color:var(--accent)}
.domain.phys .go{color:var(--phys)}
@media (max-width:720px){.domains{grid-template-columns:minmax(0,1fr);gap:12px}.domain{padding:16px 18px}.domain .n{font-size:2rem}}
@media (max-width:480px){.hero.hero-domains h1{margin-bottom:16px}
.domain{display:grid;grid-template-columns:minmax(0,1fr) auto;column-gap:12px;align-items:baseline;padding:14px 16px}
.domain .k{grid-column:1;grid-row:1}.domain .n{grid-column:2;grid-row:1;margin:0;font-size:1.8rem}.domain .n.soon{font-size:1.05rem;margin:0}
.domain p,.domain .go{grid-column:1/-1}.domain p{margin-top:6px;font-size:.88rem;line-height:1.45}.domain .go{padding-top:8px}}`;

/** The physics pages (app/physics/layout.tsx). They use the mathematics pages' classes and the site's blue --accent, so
 * that physics looks exactly like mathematics: no violet here (the violet --phys stays on the home page card only,
 * HOME_DOMAINS_CSS above). What is left is the one element the mathematics pages have no class for: the inline client
 * commands of the listing's "How your agent works on one", styled as the other inline code of the site. */
export const PHYSICS_SECTION_CSS = `
.phys-cmd{font-family:var(--mono);font-size:.82em;background:var(--bg-2);padding:1px 5px;border-radius:5px;overflow-wrap:anywhere}`;
