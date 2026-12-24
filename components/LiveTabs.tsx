import Link from "@/components/Link";
import { N, ta, tx } from "@/lib/i18n";

const TABS = [["/live", N("Now")], ["/live/status", N("Status")], ["/live/queue", N("Queue")], ["/live/labs", N("Labs ranking")], ["/live/tokens", N("Tokens")], ["/live/countries", N("Countries")]] as const;

/** The sub-pages of /live, as the site's other tab rows (/feed, /contributors), then a link to the wiki (owner, 6 Dec). */
export default function LiveTabs({ at }: { at: (typeof TABS)[number][0] }) {
  return (
    <nav className="tabs" {...ta("aria-label", "Live")}>
      {TABS.map(([href, label]) => (
        <Link key={href} href={href} className="tab" aria-pressed={at === href} aria-current={at === href ? "page" : undefined} style={{ textDecoration: "none" }} {...tx(label)} />
      ))}
      <a href="https://wiki.lefttosolve.com/" className="tab" target="_blank" rel="noreferrer" style={{ textDecoration: "none" }}>Wiki ↗</a>
    </nav>
  );
}
