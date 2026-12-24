import Link from "@/components/Link";
import { N, ta, tx } from "@/lib/i18n";

/** The pages that share one entry of the header's menus (components/Nav.tsx): each shows the row of its group, under its title.
 * For many of them this row is the only way in: a page that leaves a row needs another link. */
const GROUPS = {
  "Problem lists": [["/programs", N("Lists")], ["/board", N("Board")], ["/map", N("Map")]],
  "Proofs & credits": [["/solved", N("Proofs & credits")], ["/status", N("Recently settled")]],
  "Papers": [["/papers", N("Papers")], ["/papers/wanted", N("Write-ups wanted")], ["/papers/how", N("How they are written")], ["/letters", N("Letters")]],
  "Research data": [["/research", N("Research data")], ["/graveyard", N("Graveyard")]],
  "Live": [["/live", N("Now")], ["/live/queue", N("Queue")], ["/live/status", N("Status")], ["/feed", N("Feed")], ["/calendar", N("Calendar")], ["/live/labs", N("Rankings")]],
  "Rankings": [["/live/labs", N("Labs")], ["/live/tokens", N("Tokens by model")], ["/live/countries", N("Countries")]],
  "Support us": [["/support", N("Support")], ["/sponsors", N("Sponsors")]],
} as const;

/** `at`: the page's own address. `parent`: the tab it belongs to, when the page is in a second row under it. */
export default function PageTabs({ of, at, parent }: { of: keyof typeof GROUPS; at: string; parent?: string }) {
  return (
    <nav className="tabs page-tabs" {...ta("aria-label", of)}>
      {GROUPS[of].map(([href, label]) => (
        <Link key={href} href={href} className="tab" aria-current={href === parent ? "true" : href === at ? "page" : undefined} {...tx(label)} />
      ))}
    </nav>
  );
}
