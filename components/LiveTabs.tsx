import Link from "@/components/Link";

const TABS = [["/live", "Now"], ["/live/status", "Status"], ["/live/queue", "Queue"], ["/live/labs", "Labs ranking"], ["/live/tokens", "Tokens"], ["/live/countries", "Countries"]] as const;

/** The sub-pages of /live, as the site's other tab rows (/feed, /contributors), then a link to the wiki (owner, 6 Dec). */
export default function LiveTabs({ at }: { at: (typeof TABS)[number][0] }) {
  return (
    <nav className="tabs" aria-label="Live">
      {TABS.map(([href, label]) => (
        <Link key={href} href={href} className="tab" aria-pressed={at === href} aria-current={at === href ? "page" : undefined} style={{ textDecoration: "none" }}>{label}</Link>
      ))}
      <a href="https://wiki.lefttosolve.com/" className="tab" target="_blank" rel="noreferrer" style={{ textDecoration: "none" }}>Wiki ↗</a>
    </nav>
  );
}
