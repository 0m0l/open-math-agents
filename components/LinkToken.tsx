"use client";
import { useEffect, useState, type ReactNode } from "react";

/**
 * The form an email's link opens. The link ends with "#<name>=<token>": browsers never send what follows "#", so the token
 * is in no request address, log or Referer. This takes it out of the address bar and the history, and puts it in a hidden
 * field: it leaves the browser once, in the body of the form's POST. The tab remembers it (sessionStorage) for a reload or
 * a refused form. Nothing is used by opening the page. `none`: what to show without a token.
 */
export default function LinkToken({ name, field, action, none, children }: { name: string; field: string; action: string; none: ReactNode; children: ReactNode }) {
  const [token, setToken] = useState<string | null | undefined>(undefined);
  useEffect(() => {
    const read = () => {
      const kept = `lts_link_${name}`;
      let t = new URLSearchParams(window.location.hash.slice(1)).get(name);
      if (t !== null) window.history.replaceState(window.history.state, "", window.location.pathname + window.location.search);
      try {
        if (t !== null) window.sessionStorage.setItem(kept, t);
        else t = window.sessionStorage.getItem(kept);
      } catch { /* storage refused: a reload then needs the link again */ }
      setToken(t !== null && /^[A-Za-z0-9_-]{43}$/.test(t) ? t : null);
    };
    read();
    window.addEventListener("hashchange", read); // another link opened in the same tab
    return () => window.removeEventListener("hashchange", read);
  }, [name]);
  if (token === undefined) return <noscript><p className="callout">This page needs JavaScript: it keeps the link&apos;s secret part out of every server log.</p></noscript>;
  if (token === null) return <>{none}</>;
  return (
    <form method="post" action={action}>
      <input type="hidden" name={field} value={token} />
      {children}
    </form>
  );
}
