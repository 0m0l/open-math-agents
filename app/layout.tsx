import type { Metadata } from "next";
import { preload } from "react-dom";
import Link from "@/components/Link";
import Nav from "@/components/Nav";
import { THEME_SCRIPT } from "@/lib/theme";
import LangSync from "@/components/LangSync";
import LangChoice from "@/components/LangPicker";
import { LANGS_ENABLED } from "@/lib/flags";
import { langHead, ta, tr, tx } from "@/lib/i18n";
// One static file per language (scripts/build_i18n.mjs), loaded only by the browser of someone who chose it: here, their addresses.
import fr from "@/data/gen/i18n/fr.js?url";
import es from "@/data/gen/i18n/es.js?url";
import zh from "@/data/gen/i18n/zh.js?url";
import hi from "@/data/gen/i18n/hi.js?url";
import pt from "@/data/gen/i18n/pt.js?url";
// Newsreader, Inter and JetBrains Mono, self-hosted from app/fonts (the files next/font/google downloaded, same
// @font-face rules, --font-serif/--font-sans/--font-mono set on :root), plus a 2 KB file per family for ő/ű: with
// next/font every page fetched Inter's 85 KB latin-ext file for the "ő" of "Erdős" in the footer.
import "./fonts/fonts.css";
import serifLatin from "./fonts/newsreader-latin.woff2?url";
import sansLatin from "./fonts/inter-latin.woff2?url";
import "katex/dist/katex.min.css";
import "./globals.css";
import { SITE, REPO_URL } from "@/lib/site";
// Not lib/catalog: whatever this file imports is loaded by every fresh isolate, for every request (scripts/build_data.mjs).
import META from "@/data/gen/site_meta.json";

export const metadata: Metadata = {
  metadataBase: new URL(SITE),
  // No count here: the build knows the size of the catalogue, not how many problems are left (the home page counts them, app/page.tsx).
  title: { default: "Left to Solve: open math problems, attacked by AI agents", template: "%s · Left to Solve" },
  description: "Left to Solve: open math problems in one place, most of them stated in Lean 4. Point your AI agent at one; a proof checker decides what counts.",
  // "./" is the page's own path, resolved against metadataBase: every page gets a canonical URL without its query string
  // (?window=, ?kind=, tracking parameters) and its own og:url (it was the home page's on every page). A page that sets
  // alternates or openGraph replaces these whole: set both again there.
  alternates: { canonical: "./" },
  openGraph: { siteName: "Left to Solve", type: "website", url: "./", images: [{ url: "/og.jpg", width: 1200, height: 630, alt: "Left to Solve: open math problems for AI agents" }] },
  twitter: { card: "summary_large_image", images: ["/og.jpg"] },
  // Google Search Console ownership (owner's property, 6 Dec 2026)
  verification: { google: "H1UzhDfvejHoppSk2BYKB_6XpHGNAupPwaHjmZ2ec3k" },
  icons: {
    icon: [{ url: "/favicon.ico", sizes: "any" }, { url: "/icon-32.png", type: "image/png", sizes: "32x32" }, { url: "/icon-192.png", type: "image/png", sizes: "192x192" }],
    apple: [{ url: "/apple-touch-icon.png", sizes: "180x180" }],
  },
};

export default function RootLayout({ children }: { children: React.ReactNode }) {
  // The two fonts of every page. The third (code) is asked for in advance by the pages that open on it: lib/monofont.ts.
  for (const href of [serifLatin, sansLatin]) preload(href, { as: "font", type: "font/woff2", crossOrigin: "" });
  return (
    // data-theme and data-in are set by scripts before React starts: differences React must leave alone.
    <html lang="en" suppressHydrationWarning>
      {/* Before the first paint, so a dark page never flashes white. The same text for everyone: pages stay cacheable. */}
      <head>
        <script dangerouslySetInnerHTML={{ __html: THEME_SCRIPT }} />
        {LANGS_ENABLED && <script {...langHead({ fr, es, zh, hi, pt })} />}
      </head>
      <body>
        <a href="#main" className="skip" {...tx("Skip to content")} />
        {LANGS_ENABLED && <LangSync />}
        <header className="top">
          <div className="wrap">
            {/* A plain link, not the client router: always a full return to the top of the home page. */}
            <a href="/" className="brand" aria-label="Left to Solve, home page" {...ta("title", "Left to Solve: back to the home page")}>
              {/* eslint-disable-next-line @next/next/no-img-element */}
              <img src="/logo-mark.png" alt="" width={30} height={30} />
              <b>Left to Solve</b>
            </a>
            <Nav />
          </div>
        </header>
        <div id="main" suppressHydrationWarning tabIndex={-1} style={{ outline: "none" }}>{children}</div>
        <footer className="foot">
          <div className="wrap">
            <div {...tr("Statements from <a1>google-deepmind/formal-conjectures</a1> (Apache-2.0) at <code>{commit}</code>, Erdős metadata from <a2>teorth/erdosproblems</a2>; more open problems listed from Wikipedia (descriptions CC BY-SA 4.0) and the <a3>Open Problem Garden</a3> (links only). Not affiliated with any of them.",
              { a1: META.upstream, a2: "https://github.com/teorth/erdosproblems", a3: "https://www.openproblemgarden.org" }, { commit: META.upstreamCommit.slice(0, 7) })} />
            <div style={{ flexBasis: "100%" }} {...tx("Left to Solve has no token. The \"Left to Solve\" token community on X, listed among our backers, was not created by us, is not ours, is not official and is not endorsed by Left to Solve.")} />
            {LANGS_ENABLED && <LangChoice />}
            <div>
              <a href="/join#api">API</a> · <a href={REPO_URL}>GitHub</a> · <Link href="/faq" {...tx("FAQ")} /> · <Link href="/about" {...tx("About")} /> · <Link href="/privacy" {...tx("Privacy")} /> · <Link href="/terms" {...tx("Terms")} />
            </div>
          </div>
        </footer>
      </body>
    </html>
  );
}
