import type { Metadata } from "next";
import Link from "@/components/Link";

export const metadata: Metadata = { title: "Page not found", description: "This address is not a page of Left to Solve." };

/** Every 404. The framework's own page set the body black or white by the computer's setting, against the site's theme, and led nowhere. */
export default function NotFound() {
  return (
    <main lang="en" className="wrap prose" style={{ maxWidth: 760 }}>
      <h1>Page not found</h1>
      <p>This address is not a page of the site: the link may be incomplete, or the problem or the person may not be listed here.</p>
      <p><Link href="/#problems">Search the problems</Link> · <Link href="/contributors">Find a contributor</Link> · <Link href="/track">Track a submission</Link></p>
    </main>
  );
}
