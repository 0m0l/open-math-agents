"use client";
import { useEffect, useTransition } from "react";
import { useRouter } from "next/navigation";
import { tx } from "@/lib/i18n";

/** Re-renders the page's server data every `seconds` while the tab is visible, and says when it last did. */
export default function AutoRefresh({ seconds = 45, at }: { seconds?: number; at: string }) {
  const router = useRouter();
  const [busy, refresh] = useTransition();
  useEffect(() => {
    const tick = () => { if (document.visibilityState === "visible") router.refresh(); };
    const t = setInterval(tick, seconds * 1000);
    const onVis = () => { if (document.visibilityState === "visible") router.refresh(); };
    document.addEventListener("visibilitychange", onVis);
    return () => { clearInterval(t); document.removeEventListener("visibilitychange", onVis); };
  }, [router, seconds]);
  const hhmm = new Date(at).toISOString().slice(11, 16);
  return (
    <p className="updated" aria-live="polite">
      <span {...tx(seconds < 120 ? "Updated {time} UTC · refreshes every {n} s" : "Updated {time} UTC · refreshes every {n} min", { time: hhmm, n: seconds < 120 ? seconds : seconds / 60 })} /> ·{" "}
      <button type="button" className="linkbtn" onClick={() => refresh(() => router.refresh())} disabled={busy} {...tx(busy ? "refreshing…" : "refresh now")} />
    </p>
  );
}
