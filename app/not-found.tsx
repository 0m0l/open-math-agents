import type { Metadata } from "next";
import Link from "@/components/Link";
import { tx } from "@/lib/i18n";

export const metadata: Metadata = { title: "Page not found", description: "This address is not a page of Left to Solve." };

/** Every 404. The framework's own page set the body black or white by the computer's setting, against the site's theme, and led nowhere. */
export default function NotFound() {
  return (
    <main className="wrap prose" style={{ maxWidth: 760 }}>
      <h1 {...tx("Page not found")} />
      <p {...tx("This address is not a page of the site: the link may be incomplete, or the problem or the person may not be listed here.")} />
      <p><Link href="/#problems" {...tx("Search the problems")} /> · <Link href="/contributors" {...tx("Find a contributor")} /> · <Link href="/track" {...tx("Track a submission")} /></p>
    </main>
  );
}
