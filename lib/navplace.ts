/** Which entry of the header's menus (components/Nav.tsx) a page belongs to, when it is not in them itself: the first part of its
 * address -> the entry's own address. The tabs of components/PageTabs.tsx, and the pages reached from inside another. No imports:
 * this goes to the browser (components/NavController.tsx). A page that belongs to none (/faq, /about...) lights nothing. */
const UNDER: Record<string, string> = {
  p: "/#problems", board: "/programs", map: "/programs", submit: "/programs", proposed: "/programs", propose: "/programs",
  status: "/solved", c: "/solved", verify: "/solved", letters: "/papers", graveyard: "/research",
  feed: "/live", calendar: "/live", track: "/live", labs: "/live",
  a: "/contributors", review: "/contributors", sponsors: "/support", account: "/account/work",
};

/** What aria-current says of a link of the header on this page: the page itself, the entry it belongs to, or neither. */
export function navPlace(href: string, pathname: string): "page" | "true" | null {
  if (href === pathname) return "page";
  const first = pathname.split("/")[1];
  return (Object.hasOwn(UNDER, first) ? UNDER[first] === href : href === `/${first}`) ? "true" : null;
}
