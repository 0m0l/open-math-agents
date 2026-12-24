"use client";
import { useEffect, useRef, useState } from "react";
import { N, ta, tx } from "@/lib/i18n";
import { keepVote, logIn, readMine, sendVote, takeVote, type Waiting } from "@/lib/voteclient";
import { shares, VOTE_ERRORS, VOTERS_MIN, VOTES_EACH, type MyVotes, type VoteError, type VoteTotals } from "@/lib/votecore";
import type { Card } from "@/lib/votehome";

const SAVED = N("Saved. The totals follow within a few minutes.");
const YOUNG = N("Your account is less than a day old: your votes are saved, and count once it is a day old.");
const FULL = N("You have used your 3 votes. To move one, take it back in the full list.");
const left = (n: number) => (n > 1 ? tx("You have {n} votes left, and you can move them at any time.", { n })
  : n ? tx("You have {n} vote left, and you can move your votes at any time.", { n }) : tx("You have used your {n} votes, and you can move them at any time.", { n: VOTES_EACH }));

/**
 * The three cards of the home page (components/VoteHome.tsx). As they arrive they are links to /vote, the same for everybody. In a browser:
 *  - when they come near, it draws its own three (lib/votehome.ts), before they are on screen: no call, one file kept by the browser;
 *  - when they are on screen, it reads the shared totals (/api/votes) and, only if it is logged in, its own votes. Never before;
 *  - a click votes. Logged out, it leads to the login, comes back here, and votes once (lib/voteclient.ts keepVote).
 * Without an answer there is no figure at all, and the links stay. Nothing here can make the page fail or move.
 */
export default function VoteHomeCards({ first, open, all }: { first: Card[]; open: boolean; all: number }) {
  const [cards, setCards] = useState(first);
  const [totals, setTotals] = useState<VoteTotals | null>(null);
  const [mine, setMine] = useState<MyVotes | null>(null);
  const [signed, setSigned] = useState(false);
  const [busy, setBusy] = useState("");
  const [say, setSay] = useState<VoteError | null>(null);
  const [saved, setSaved] = useState(false);
  const [acted, setActed] = useState(false); // (what changes before is not read out)
  const list = useRef<HTMLUListElement>(null), waiting = useRef<Waiting | null | undefined>(undefined), did = useRef({ draw: false, read: false, press: false });

  useEffect(() => {
    const here = open && document.documentElement.hasAttribute("data-in");
    setSigned(here);
    if (waiting.current === undefined) {
      waiting.current = takeVote(here);
      if (waiting.current) { void draw(); void press(waiting.current.field, true, true); }
    }
    if (!list.current || typeof IntersectionObserver === "undefined") return;
    const when = (margin: string, go: () => void) => {
      const o = new IntersectionObserver((seen) => { if (seen.some((x) => x.isIntersecting)) { o.disconnect(); go(); } }, { rootMargin: margin });
      o.observe(list.current!);
      return o;
    };
    const near = when("600px 0px", () => void draw()), on = when("0px", () => void read(here));
    return () => { near.disconnect(); on.disconnect(); };
    // eslint-disable-next-line react-hooks/exhaustive-deps -- once, when the page is there
  }, []);

  async function draw() {
    if (did.current.draw) return;
    did.current.draw = true;
    try {
      const { nextThree, theseThree, PLACE_KEY } = await import("@/lib/votehome");
      const again = waiting.current && theseThree(waiting.current.three);
      if (again) { setCards(again); return; }
      // Somebody is already on one of them: they keep these three.
      if (did.current.press || list.current?.matches(":hover, :focus-within")) return;
      let kept: string | null = null;
      try { kept = localStorage.getItem(PLACE_KEY); } catch { /* storage blocked: three by chance each time */ }
      const next = nextThree(kept);
      setCards(next.three);
      try { localStorage.setItem(PLACE_KEY, next.keep); } catch { /* as above */ }
    } catch { /* the three of the page stay */ }
  }

  async function read(here: boolean) {
    if (did.current.read) return;
    did.current.read = true;
    if (here) void readMine().then((a) => { if (a === "not_signed_in") setSigned(false); else if (typeof a !== "string") setMine((m) => m ?? a); });
    try {
      const r = await fetch("/api/votes", { headers: { Accept: "application/json" } }), t = r.ok ? ((await r.json()) as VoteTotals) : null;
      if (t?.votes && typeof t.votes === "object" && Number.isInteger(t.voters)) setTotals(t);
    } catch { /* no figures */ }
  }

  /** back: after a login, without another click. It then never leads to the login again. */
  async function press(field: string, on: boolean, back = false) {
    if (busy) return;
    did.current.press = true;
    setActed(true); setSaved(false); setSay(null);
    if (on && mine && mine.votes.length >= VOTES_EACH) { setSay("full"); return; }
    setBusy(field);
    const a = await sendVote(field, on);
    setBusy("");
    if (typeof a !== "string") { setMine(a); setSaved(true); }
    else if (a === "not_signed_in" && !back) toLogin(field);
    else { setSay(a); if (a === "not_signed_in") setSigned(false); }
  }
  function toLogin(field: string) {
    keepVote(field, cards.map((c) => c.id));
    logIn("next-field");
  }
  const link = (field: string) => (e: React.MouseEvent) => { if (e.button || e.metaKey || e.ctrlKey || e.shiftKey || e.altKey) return; e.preventDefault(); toLogin(field); };

  const rows = totals && shares(Object.keys(totals.votes), totals.votes), most = rows?.[0]?.tenths ?? 0, early = !totals || totals.voters < VOTERS_MIN;
  const used = mine?.votes.length ?? 0;
  return (
    <>
      <ul ref={list}>
        {cards.map((c) => {
          const on = !!mine?.votes.includes(c.id), r = rows?.find((x) => x.id === c.id), votes = r?.votes ?? 0, tenths = r?.tenths ?? 0;
          const count = votes === 1 ? "{n} vote" : "{n} votes", names = `vb-${c.id} vn-${c.id}`;
          return (
            <li key={c.id} className={on ? "on" : undefined}>
              <h3 id={`vn-${c.id}`} {...tx(c.name)} />
              <p {...tx(c.ask)} />
              <div className="vh-m">
                {!rows?.length ? null : early ? <span className="vh-few" {...tx(count, { n: votes })} />
                  : <><span className="vh-bar" aria-hidden="true"><i style={{ width: `${most ? (100 * tenths) / most : 0}%` }} /></span>
                    <span className="vh-p" {...ta("title", count, { n: votes })}><span {...tx("{x}%", { x: tenths / 10 })} /></span></>}
              </div>
              {!open ? null : signed ? <button type="button" className="vh-btn" id={`vb-${c.id}`} aria-pressed={on} aria-labelledby={names} aria-disabled={busy === c.id || undefined} onClick={() => press(c.id, !on)}>
                {on && <svg viewBox="0 0 16 16" width="14" height="14" aria-hidden="true"><path d="M3 8.5l3.2 3.2L13 5" fill="none" stroke="currentColor" strokeWidth="2.2" strokeLinecap="round" strokeLinejoin="round" /></svg>}
                <span {...tx(on ? "Voted" : "Vote")} /></button>
                : <a className="vh-btn" id={`vb-${c.id}`} href={`/vote#${c.id}`} aria-labelledby={names} onClick={link(c.id)} {...tx("Vote")} />}
            </li>
          );
        })}
      </ul>
      <p className="vh-n" aria-live={acted ? "polite" : "off"}>
        {say ? <span role="alert" {...tx(say === "full" ? FULL : VOTE_ERRORS[say])} />
          : <>{open && <><span {...(mine ? left(VOTES_EACH - used) : tx("You have {n} votes, and you can move them at any time.", { n: VOTES_EACH }))} />{" "}</>}
            <span {...tx(mine?.young && used ? YOUNG : saved ? SAVED : totals && !rows?.length ? "No votes counted yet: yours can be the first." : "Three other fields appear at your next visit.")} /></>}
        {" "}<a href="/vote" className={say === "full" ? "show" : undefined} {...tx("See all {n} →", { n: all })} />
      </p>
    </>
  );
}
