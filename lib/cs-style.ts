/** The computer-science card of the home page (components/HomeDomains.tsx) and the few rules of the /cs pages, shipped
 * only while the section is on (NEXT_PUBLIC_CS=1), after the physics and biology rules and never in app/globals.css.
 * No new colour: the site's blue --accent, as the biology card. Four cards a row on a desktop, two by two on a tablet,
 * one above the other on a phone. */
export const HOME_DOMAINS_CS_CSS = `
.domains.domains-4{grid-template-columns:repeat(4,minmax(0,1fr))}
.domains-4 .domain{padding:18px 18px}
.domain.cs:hover{border-color:var(--accent);background:var(--accent-tint)}
@media (max-width:1040px){.domains.domains-4{grid-template-columns:repeat(2,minmax(0,1fr))}}
@media (max-width:720px){.domains.domains-4{grid-template-columns:minmax(0,1fr)}.domains-4 .domain{padding:16px 18px}}
@media (max-width:480px){.domains-4 .domain{padding:14px 16px}}`;

export const CS_SECTION_CSS = `
.hero.cs-hero h1{font-size:clamp(2.1rem,4.6vw,3.6rem);max-width:22ch;text-wrap:balance}
.cs-page .panel>:last-child,.cs-page .panel>div>p:last-child{margin-bottom:0}
.cs-page .cs-p>p:first-child{margin-top:0}
.cs-page .ptitle{text-wrap:balance}
.cs-page .kv{margin-top:0}
.cs-page .kv dd{min-width:0}
.cs-page aside .prompt{flex-direction:column}
.cs-page aside .prompt button{padding:11px 12px}
.cs-known{font-size:1.02rem;line-height:1.5;margin:0 0 10px;overflow-wrap:anywhere;overflow-x:auto;overflow-y:hidden}
.cs-known p{margin:0}
.cs-src{margin:10px 0 0;padding-left:1.3em;font-size:.88rem;overflow-wrap:anywhere}
.cs-muted{color:var(--muted);font-size:.88rem;line-height:1.5}
.cs-p{margin:0 0 12px;line-height:1.55;overflow-wrap:anywhere}
.cs-lean{margin:0 0 14px}
.cs-page #check pre.lean{margin:0 0 14px}
.cs-note summary{cursor:pointer;color:var(--muted);font-size:.9rem}
.cs-note pre.lean{margin-top:10px;white-space:pre-wrap;overflow-wrap:anywhere}
.cs-vars{margin:0;padding-left:1.2em;font-size:.92rem;line-height:1.5}
.cs-vars li+li{margin-top:6px}
.cs-row .meta{flex-wrap:wrap}
.cs-more{margin-top:14px}
.cs-closed{margin:14px 0}
.hero .cs-closed{max-width:720px;text-align:left}
.cs-credits{margin:0;padding:0;list-style:none;columns:2;column-gap:32px;font-size:.95rem;line-height:1.8}
@media (max-width:720px){.cs-credits{columns:1}}
@media (max-width:720px){.pgrid .statement>p{overflow-x:auto;overflow-y:hidden;padding-bottom:4px}
.phys-search.cs-search{grid-template-columns:minmax(0,1fr) minmax(0,1fr)}.cs-search .q{grid-column:1/-1}.cs-search .select{padding-top:8px;padding-bottom:8px}}`;
