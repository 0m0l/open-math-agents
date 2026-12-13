"use client";

import { createContext, useContext, useEffect, useState, type ReactNode } from "react";

const Local = createContext(false);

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
  const utc = date.toISOString().slice(0, 16).replace("T", " ") + " UTC";
  return <time dateTime={iso} title={utc}>{local ? date.toLocaleString(undefined, { dateStyle: "medium", timeStyle: "short" }) : utc}</time>;
}
