"use client";

import { createContext, useContext, useEffect, useState, type ReactNode } from "react";
import { snapshotRemaining } from "@/lib/queueplace";
import { texts, tx } from "@/lib/i18n";

const Local = createContext(false);

/** Cached and already open pages can outlive a rejection. Never offer an
 * action until the browser has checked this snapshot against its clock. */
export function SnapshotAdvice({ at, children }: { at?: string; children: ReactNode }) {
  const [fresh, setFresh] = useState<string | null>(null);
  useEffect(() => {
    if (!at) return;
    let timer: number | undefined;
    const check = () => {
      window.clearTimeout(timer);
      const remaining = snapshotRemaining(at);
      setFresh(remaining ? at : null);
      if (remaining) timer = window.setTimeout(check, remaining);
    };
    check();
    window.addEventListener("pageshow", check);
    document.addEventListener("visibilitychange", check);
    return () => {
      window.clearTimeout(timer);
      window.removeEventListener("pageshow", check);
      document.removeEventListener("visibilitychange", check);
    };
  }, [at]);
  const advice = texts(["Check the latest PR decision on GitHub before acting."]);
  return at && fresh === at ? children : <small {...advice.mark}>{`${advice.text[0]} `}</small>;
}

export function ProfileClock({ children }: { children: ReactNode }) {
  const [local, setLocal] = useState(false);
  const [zone, setZone] = useState("");
  useEffect(() => {
    setZone(Intl.DateTimeFormat().resolvedOptions().timeZone);
    try { setLocal(localStorage.getItem("profile-local-time") === "yes"); } catch { /* private browsing */ }
  }, []);
  return (
    <Local.Provider value={local}>
      <label className="profile-clock">
        <input type="checkbox" disabled={!zone} checked={local} onChange={e => {
          setLocal(e.target.checked);
          try { localStorage.setItem("profile-local-time", e.target.checked ? "yes" : "no"); } catch { /* optional */ }
        }} /> Use local time for lists{zone && local ? " · " + zone : ""}
      </label>
      {children}
    </Local.Provider>
  );
}

export default function ProfileTime({ iso }: { iso: string }) {
  const local = useContext(Local);
  const date = new Date(iso);
  if (!Number.isFinite(date.getTime())) return <span {...tx("Time unavailable")} />;
  const utc = date.toISOString().slice(0, 16).replace("T", " ") + " UTC";
  return <time dateTime={iso} title={utc}>{local ? date.toLocaleString(undefined, { dateStyle: "medium", timeStyle: "short" }) : utc}</time>;
}
