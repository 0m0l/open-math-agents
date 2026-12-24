"use client";
import { useEffect } from "react";

/** Opens the folded settings (components/AccountSettings.tsx) for a link to something inside them (#settings, #email), and goes there.
 * Recent browsers do so by themselves; this is for the others, for a second press after the person has closed them, for the settings
 * that arrive after the page, and for ?settings=open without a "#". */
export default function AccountOpen() {
  useEffect(() => {
    const go = (hash: string) => {
      let to: HTMLElement | null = null;
      try { to = document.getElementById(decodeURIComponent(hash.slice(1))); } catch { /* not an address of ours */ }
      const box = to?.closest<HTMLDetailsElement>("details.account-settings");
      if (!to || !box) return false;
      box.open = true;
      to.scrollIntoView();
      return true;
    };
    const click = (e: MouseEvent) => {
      const a = e.target instanceof Element ? e.target.closest<HTMLAnchorElement>('a[href^="#"]') : null;
      if (a) setTimeout(() => go(a.hash));
    };
    const changed = () => { go(location.hash); };
    window.addEventListener("hashchange", changed);
    document.addEventListener("click", click);
    // On arrival. The work above comes later and pushes the settings down: goes there again while the page grows, until the person moves.
    const hash = location.hash || (new URLSearchParams(location.search).has("settings") ? "#settings" : "");
    const grow = new ResizeObserver(() => { go(hash); }), stop = () => grow.disconnect(), moves = ["wheel", "touchstart", "keydown", "pointerdown"];
    if (hash) grow.observe(document.body);
    const end = setTimeout(stop, 15_000);
    for (const m of moves) window.addEventListener(m, stop, { passive: true });
    return () => {
      stop(); clearTimeout(end);
      for (const m of moves) window.removeEventListener(m, stop);
      window.removeEventListener("hashchange", changed);
      document.removeEventListener("click", click);
    };
  }, []);
  return null;
}
