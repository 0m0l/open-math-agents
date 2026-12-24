"use client";
import { useEffect } from "react";
import { navPlace } from "@/lib/navplace";
import { usePathname, useRouter } from "next/navigation";
import { AHEAD, startAhead } from "@/lib/ahead";

/** Makes the header's <details> menus behave like menus: one open at a time, closed by a click
 * outside, by Escape, by choosing a link, and after every navigation. Without JS they still open. */
export default function NavController() {
  const pathname = usePathname();
  const router = useRouter();
  // The page is asked for a little before the click (lib/ahead.ts). "full": the whole page, the same request as the click's.
  useEffect(() => (AHEAD ? startAhead((path) => (router.prefetch as (href: string, o: { kind: string }) => void)(path, { kind: "full" })) : undefined), [router]);
  useEffect(() => {
    const menus = () => Array.from(document.querySelectorAll<HTMLDetailsElement>("nav.nav details.drop"));
    const closeAll = (except?: Element | null) => menus().forEach((d) => { if (d !== except) d.open = false; });
    const onToggle = (e: Event) => { const d = e.target as HTMLDetailsElement; if (d.open) closeAll(d); };
    const onClick = (e: MouseEvent) => {
      const t = e.target as Element;
      const inside = t.closest("nav.nav details.drop");
      if (!inside) closeAll();
      else if (t.closest(".menu a")) closeAll();
    };
    // Tab past the last link: an open menu would keep covering what now has the focus.
    const onFocus = (e: FocusEvent) => { if (!(e.target as Element).closest?.("nav.nav details.drop[open]")) closeAll(); };
    const onKey = (e: KeyboardEvent) => {
      if (e.defaultPrevented || e.key !== "Escape") return;
      const menu = document.activeElement?.closest("nav.nav details.drop[open]");
      closeAll();
      menu?.querySelector<HTMLElement>(":scope > summary")?.focus({ preventScroll: true });
    };
    menus().forEach((d) => d.addEventListener("toggle", onToggle));
    document.addEventListener("click", onClick);
    document.addEventListener("focusin", onFocus);
    document.addEventListener("keydown", onKey);
    return () => {
      menus().forEach((d) => d.removeEventListener("toggle", onToggle));
      document.removeEventListener("click", onClick);
      document.removeEventListener("focusin", onFocus);
      document.removeEventListener("keydown", onKey);
    };
  }, []);
  // close everything after each client-side navigation
  // ... and mark where you are: the link of the page, or of the entry it belongs to, gets aria-current, and its menu's label is highlighted.
  useEffect(() => {
    document.querySelectorAll<HTMLDetailsElement>("nav.nav details.drop").forEach((d) => (d.open = false));
    document.querySelectorAll<HTMLAnchorElement>("nav.nav a").forEach((a) => {
      const place = navPlace(a.getAttribute("href") ?? "", pathname);
      if (place) a.setAttribute("aria-current", place); else a.removeAttribute("aria-current");
    });
    document.querySelectorAll<HTMLDetailsElement>("nav.nav details.desk-menu").forEach((d) => {
      d.classList.toggle("current", Boolean(d.querySelector("a[aria-current]")));
    });
  }, [pathname]);
  return null;
}
