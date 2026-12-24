"use client";
import { useEffect, useRef, useState } from "react";
import { isFollowError, notSaved, type FollowError, type FollowKind } from "@/lib/followcore";
import { rememberPage } from "@/lib/backto";
import { ta, tx } from "@/lib/i18n";

const UNREAD = "Whether you follow this could not be read just now.";

/**
 * "Follow" on a problem or a profile. Those pages are stored once for everyone, so both forms are in them: a link to the login
 * page, and the button, which only a browser that is logged in shows (lib/loginhint.ts, app/globals.css .follow-in and
 * .follow-out). Only that browser asks whether it already follows; everybody else asks nothing.
 */
export default function FollowButton({ kind, id, name }: { kind: FollowKind; id: string; name: string }) {
  const [on, setOn] = useState(false);
  const [busy, setBusy] = useState(false);
  const [out, setOut] = useState(false); // (the login ended since: the link again)
  const [say, setSay] = useState("");
  const turn = useRef(0); // (goes up with each page and each change that was saved: an answer asked for before that is not shown)
  useEffect(() => {
    const mine = ++turn.current;
    setOn(false); setBusy(false); setSay(""); setOut(false);
    if (!document.documentElement.hasAttribute("data-in")) return;
    const stop = new AbortController();
    fetch(`/api/account/follow?kind=${kind}&id=${encodeURIComponent(id)}`, { signal: stop.signal, headers: { Accept: "application/json" } })
      .then(async (r) => {
        const a = r.ok ? ((await r.json()) as { following?: boolean }) : null;
        if (turn.current !== mine) return;
        if (r.status === 401) setOut(true);
        else if (a) setOn(a.following === true);
        else setSay((s) => s || UNREAD);
      }).catch(() => { if (turn.current === mine) setSay((s) => s || UNREAD); });
    return () => stop.abort();
  }, [kind, id]);

  async function press() {
    const mine = turn.current;
    let error: FollowError = "unavailable", now: boolean | undefined;
    setBusy(true); setSay("");
    try {
      const r = await fetch("/api/account/follow", { method: "POST", headers: { Accept: "application/json" }, body: new URLSearchParams({ do: on ? "stop" : "follow", kind, id }) });
      const a = (await r.json().catch(() => null)) as { following?: boolean; error?: string } | null;
      if (typeof a?.following === "boolean") now = a.following;
      else if (isFollowError(a?.error)) error = a.error;
    } catch { /* no answer: "unavailable" */ }
    if (turn.current !== mine) return; // (another page since)
    setBusy(false);
    if (now !== undefined) { turn.current++; setOn(now); setSay(""); }
    else if (error === "not_signed_in") { rememberPage(); location.assign("/login"); }
    else setSay(notSaved(error));
  }
  return (
    <span className="follow">
      <a className={out ? "btn" : "btn follow-out"} href="/login" onClick={rememberPage} {...ta("title", "Log in to follow")} {...tx("Follow")} />
      {!out && <button type="button" className={on ? "btn follow-in on" : "btn follow-in"} aria-pressed={on} disabled={busy} onClick={press}
        title={on ? `Stop following ${name}` : `Follow ${name}: see what is new on your account. Only you can see it.`} {...tx(on ? "Following" : "Follow")} />}
      <span role="status" className={say ? "follow-say" : undefined}>{say}</span>
    </span>
  );
}
