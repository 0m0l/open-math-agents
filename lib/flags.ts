/** Feature flags, read at build time (NEXT_PUBLIC_* values are inlined into the bundle by the build).
 *
 * NEXT_PUBLIC_PHYSICS=1 turns on the physics section: the nav link, the /physics pages (otherwise 404) and their
 * sitemap entries. Off by default, so merging the code shows nothing until the deploy sets the variable. */
export const PHYSICS_ENABLED = process.env.NEXT_PUBLIC_PHYSICS === "1";

/** NEXT_PUBLIC_BIOLOGY=1 turns on the biology section the same way (a mirror of physics): the nav link, the third home
 * card, the /biology pages (otherwise 404), /api/biology, the desk's kind=biology and their sitemap entries. */
export const BIOLOGY_ENABLED = process.env.NEXT_PUBLIC_BIOLOGY === "1";

/** NEXT_PUBLIC_CS=1 turns on the computer-science section the same way: the nav link, the fourth home card, the /cs pages
 * (otherwise 404, and the catalogue is not in the bundle: lib/cs.ts), /cs.txt, /api/cs and their sitemap entries. */
export const CS_ENABLED = process.env.NEXT_PUBLIC_CS === "1";

/** NEXT_PUBLIC_CHEMISTRY=1 turns on the chemistry section the same way: the nav link, the fifth home card, the /chemistry
 * pages (otherwise 404, and the catalogue is not in the bundle: lib/chemistry.ts), /chemistry.txt, /api/chemistry, the desk's
 * kind=chemistry and their sitemap entries. */
export const CHEMISTRY_ENABLED = process.env.NEXT_PUBLIC_CHEMISTRY === "1";

/** NEXT_PUBLIC_SUBMIT=1 turns on the "Submit a problem" form (/submit, /api/proposals and the button the owner picks
 * for the header or the home page). Off by default: until then /submit answers 404 and no button shows.
 * The owner's review page (/owner/proposals) needs PROPOSALS_DB and PROPOSALS_OWNER_KEY too: docs/problem-proposals.md. */
export const SUBMIT_ENABLED = process.env.NEXT_PUBLIC_SUBMIT === "1";

/** NEXT_PUBLIC_CERT_PDF=1 turns on the PDF certificates (lib/certsheet.ts): the "Certificate (PDF)" links of the profile and
 * of /account/work, the button of /c/<id>/<handle>, the certificates of reductions and the check of a printed code (?v=).
 * Off by default. Once PDFs are out, turning it off also stops their check pages from reading the code. */
export const CERT_PDF_ENABLED = process.env.NEXT_PUBLIC_CERT_PDF === "1";

/** NEXT_PUBLIC_RANKINGS=1 turns on the rankings by week, for newcomers, by field and by AI model on /contributors
 * (lib/weekrank.ts, components/WeekRanks.tsx) and their computation by the cron. Off by default: /contributors is unchanged. */
export const RANKINGS_ENABLED = process.env.NEXT_PUBLIC_RANKINGS === "1";

/** NEXT_PUBLIC_SEARCH=1 turns on the search by plain words (/search and /api/search, lib/find.ts) and puts it on the home
 * page in place of the older box (components/Search.tsx). Off by default: both answer 404 and the home page is as before. */
export const SEARCH_ENABLED = process.env.NEXT_PUBLIC_SEARCH === "1";

/** NEXT_PUBLIC_LANGS=1 turns on the site's other languages (lib/i18n.ts, docs/languages.md): the choice on /account and its route
 * /api/account/lang (otherwise 404), and the marks the translations are put on. Needs migration 049 for the choice to be kept. */
export const LANGS_ENABLED = process.env.NEXT_PUBLIC_LANGS === "1";

/** NEXT_PUBLIC_VOTE=1 turns on the votes for the next fields (/vote and its route /api/account/votes, docs/vote.md). Off by default:
 * both answer 404 and nothing links to them. Voting needs migration 054. */
export const VOTE_ENABLED = process.env.NEXT_PUBLIC_VOTE === "1";
