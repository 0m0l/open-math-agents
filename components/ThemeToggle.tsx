"use client";
import { useEffect, useSyncExternalStore } from "react";
import { ta } from "@/lib/i18n";
import { applyTheme, chooseTheme, isDark, onThemeChange, SYSTEM_DARK } from "@/lib/theme";

/** The sun/moon button of the header. The icon follows data-theme in CSS, so it is right before React starts. */
export default function ThemeToggle() {
  const dark = useSyncExternalStore(onThemeChange, isDark, () => false);
  // The choice made in another tab, a page brought back by the Back button, the computer's own setting.
  useEffect(() => {
    const system = matchMedia(SYSTEM_DARK);
    window.addEventListener("storage", applyTheme);
    window.addEventListener("pageshow", applyTheme);
    system.addEventListener("change", applyTheme);
    return () => {
      window.removeEventListener("storage", applyTheme);
      window.removeEventListener("pageshow", applyTheme);
      system.removeEventListener("change", applyTheme);
    };
  }, []);
  return (
    <button type="button" className="theme-btn" aria-pressed={dark}
      {...ta("title", dark ? "Switch to light mode" : "Switch to dark mode")} aria-label="Dark mode" onClick={() => chooseTheme(!dark)}>
      <svg viewBox="0 0 24 24" width="18" height="18" fill="none" stroke="currentColor" strokeWidth="2" strokeLinecap="round" strokeLinejoin="round" aria-hidden="true">
        <path className="moon" d="M21 12.8A9 9 0 1 1 11.2 3a7 7 0 0 0 9.8 9.8z" />
        <g className="sun"><circle cx="12" cy="12" r="4" /><path d="M12 2v2M12 20v2M4.9 4.9l1.4 1.4M17.7 17.7l1.4 1.4M2 12h2M20 12h2M4.9 19.1l1.4-1.4M17.7 6.3l1.4-1.4" /></g>
      </svg>
    </button>
  );
}
