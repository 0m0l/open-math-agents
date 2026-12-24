"use client";
import { useEffect } from "react";

/** The page's sections come after its first bytes, so the browser has nothing to go to yet when the address ends in "#proofs"
 * (the list's own tabs and pages do). Goes there once they are in, unless the person has moved meanwhile. */
export default function WorkAnchor() {
  useEffect(() => {
    if (window.scrollY > 0) return;
    let to: HTMLElement | null = null;
    try { to = document.getElementById(decodeURIComponent(location.hash.slice(1))); } catch { /* not an address of ours */ }
    to?.scrollIntoView();
  }, []);
  return null;
}
