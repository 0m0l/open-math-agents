"use client";
import { useEffect, useMemo, useState } from "react";
import { flushSync } from "react-dom";
import { ta, tr, tx } from "@/lib/i18n";
import { logIn, readMine, sendVote } from "@/lib/voteclient";
import { shares, VOTE_ERRORS, VOTERS_MIN, VOTES_EACH, type MyVotes, type VoteError, type VoteTotals } from "@/lib/votecore";
import { VOTE_FIELDS, VOTE_GROUPS, VOTE_IDS } from "@/lib/votefields";
import css from "./Vote.module.css";

const STEP = 12, BY_ID = new Map(VOTE_FIELDS.map((f) => [f.id, f]));
/** Without accents and capitals: "energie" finds "Énergie". */
const plain = (s: string) => s.normalize("NFD").replace(/\p{M}/gu, "").toLowerCase();
const Check = () => <svg viewBox="0 0 16 16" width="14" height="14" aria-hidden="true"><path d="M3 8.5l3.2 3.2L13 5" fill="none" stroke="currentColor" strokeWidth="2.2" strokeLinecap="round" strokeLinejoin="round" /></svg>;

/**
 * The list of /vote. The page is stored once for everyone: the totals in it are the same for all, and both the button and the link to
 * the login page are there; the browser shows one (lib/loginhint.ts, app/globals.css .follow-in and .follow-out). Only a browser that is
 * logged in asks for its own votes. open: sign-in exists on this site.
 */
export default function VoteBoard({ totals, open }: { totals: VoteTotals | null; open: boolean }) {
  const rows = useMemo(() => shares(VOTE_IDS, totals?.votes ?? {}), [totals]);
  const early = !totals || totals.voters < VOTERS_MIN, most = rows[0].tenths, sum = rows.reduce((a, r) => a + r.votes, 0);
  const [q, setQ] = useState("");
  const [group, setGroup] = useState("");
  const [hits, setHits] = useState<ReadonlySet<string> | null>(null); // (what the words match; null without words)
  const [shown, setShown] = useState(STEP);
  const [mine, setMine] = useState<MyVotes | null>(null);
  const [unread, setUnread] = useState(false);
  const [out, setOut] = useState(false); // (the login ended since: the links again)
  const [busy, setBusy] = useState("");
  const [say, setSay] = useState<{ field: string; error: VoteError } | null>(null);
  const [saved, setSaved] = useState(false);

  useEffect(() => {
    if (!open || !document.documentElement.hasAttribute("data-in")) return;
    let gone = false;
    void readMine().then((a) => {
      if (gone) return;
      if (a === "not_signed_in") setOut(true);
      else if (typeof a === "string") setUnread(true);
      else setMine((m) => m ?? a);
    });
    return () => { gone = true; };
  }, [open]);

  // /vote#field: that field is shown, however far down the list it is.
  useEffect(() => {
    const go = () => {
      const at = rows.findIndex((r) => r.id === location.hash.slice(1));
      if (at < 0) return;
      flushSync(() => { setQ(""); setHits(null); setGroup(""); setShown((n) => Math.max(n, Math.ceil((at + 1) / STEP) * STEP)); });
      document.getElementById(rows[at].id)?.scrollIntoView({ block: "center" });
    };
    go();
    addEventListener("hashchange", go);
    return () => removeEventListener("hashchange", go);
  }, [rows]);

  /** The words are looked for in what the reader sees, in their language, and in the English. */
  function search(text: string) {
    setQ(text); setShown(STEP);
    const words = plain(text).split(/\s+/).filter(Boolean);
    if (!words.length) { setHits(null); return; }
    const seen = (id: string) => document.getElementById(id)?.textContent ?? "";
    setHits(new Set(VOTE_FIELDS.filter((f) => {
      const all = plain([f.name, f.ask, VOTE_GROUPS.find((g) => g.id === f.group)!.name, seen(`n-${f.id}`), seen(`a-${f.id}`), seen(`g-${f.group}`)].join(" "));
      return words.every((w) => all.includes(w));
    }).map((f) => f.id)));
  }
  const choose = (g: string) => { setGroup(g); setShown(STEP); };

  async function press(field: string, on: boolean) {
    if (busy) return;
    if (on && mine && mine.votes.length >= VOTES_EACH) { setSay({ field, error: "full" }); return; }
    setBusy(field); setSay(null); setSaved(false);
    const a = await sendVote(field, on);
    setBusy("");
    if (typeof a !== "string") { setMine(a); setUnread(false); setSaved(true); }
    else if (a === "not_signed_in") logIn(field);
    else setSay({ field, error: a });
  }
  const link = (field?: string) => (e: React.MouseEvent) => { if (e.button || e.metaKey || e.ctrlKey || e.shiftKey || e.altKey) return; e.preventDefault(); logIn(field); };

  const wanted = rows.filter((r) => (!group || BY_ID.get(r.id)!.group === group) && (!hits || hits.has(r.id)));
  const visible = new Set(wanted.slice(0, shown).map((r) => r.id)), left = wanted.length - visible.size;
  const used = mine?.votes.length ?? 0;
  const dots = (n: number) => <span className={css.dots} aria-hidden="true">{Array.from({ length: VOTES_EACH }, (_, i) => <i key={i} className={i < n ? css.full : undefined} />)}</span>;
  const all = VOTE_FIELDS.length;

  return (
    <>
      <div className={css.top}>
        <div>
          <h1 className="ptitle" {...tx("Vote for the next fields")} />
          <p className="lead2" {...tx("Mathematics, physics, biology, chemistry and computer science are already open: tell us which field should come next.")} />
        </div>
        {open && !out && <div className={`${css.mine} follow-in`} role="status">
          <b {...tx("You have {n} votes", { n: VOTES_EACH })} />
          {dots(used)}
          {mine ? <p {...tx("{used} used, {left} left", { used, left: VOTES_EACH - used })} /> : <p {...tx(unread ? "Your votes could not be read just now. Reload the page." : "Reading your votes…")} />}
          {used > 0 && <ul>{mine!.votes.map((id) => BY_ID.has(id) && <li key={id}><a href={`#${id}`} {...tx(BY_ID.get(id)!.name)} /></li>)}</ul>}
          {mine?.young && used > 0 ? <p {...tx("Your account is less than a day old: your votes are saved, and count once it is a day old.")} />
            : saved && <p {...tx("Saved. The totals follow within a few minutes.")} />}
        </div>}
        {open && <div className={out ? css.mine : `${css.mine} follow-out`}>
          <b {...tx("You have {n} votes", { n: VOTES_EACH })} />
          {dots(0)}
          <a className={css.login} href="/login" onClick={link()} {...tx("Log in to vote")} />
        </div>}
      </div>

      <input className={`input ${css.q}`} type="search" value={q} maxLength={80} onChange={(e) => search(e.target.value)} {...ta("placeholder", "Search {n} fields…", { n: all })} aria-labelledby="vote-search" />
      <span id="vote-search" className="sr-only" {...tx("Search the fields")} />
      <div className={`tabs ${css.chips}`} role="group" {...ta("aria-label", "Groups of fields")}>
        <button type="button" className="tab" aria-pressed={!group} onClick={() => choose("")}><span {...tx("All")} /><small>{all}</small></button>
        {VOTE_GROUPS.map((g) => <button key={g.id} type="button" className="tab" aria-pressed={group === g.id} onClick={() => choose(g.id)}><span id={`g-${g.id}`} {...tx(g.name)} /><small>{g.fields.length}</small></button>)}
      </div>
      <select className={`select ${css.pick}`} value={group} onChange={(e) => choose(e.target.value)} {...ta("aria-label", "Groups of fields")}>
        <option value="" {...tx("All groups ({n} fields)", { n: all })} />
        {VOTE_GROUPS.map((g) => <option key={g.id} value={g.id} {...tx(g.name)} />)}
      </select>

      <div className={css.info}>
        {!totals ? <p {...tr("<b>{n} fields</b>. The votes could not be read just now: reload the page in a few minutes.", {}, { n: all })} />
          : !sum ? <p {...tr("<b>{n} fields</b>. No votes counted yet: yours can be the first.", {}, { n: all })} />
            : early ? <p {...tr("<b>{n} fields</b>. Votes so far: {votes}. People: {people}. It is too early for percentages: they show from {min} people on.", {}, { n: all, votes: sum, people: totals.voters, min: VOTERS_MIN })} />
              : <p {...tr("<b>{n} fields</b>, ranked by their share of all {votes} votes, from {people} people.", {}, { n: all, votes: sum, people: totals.voters })} />}
        <p className={css.small} {...tx("The votes guide our choice. They are not a promise.")} />
      </div>

      <div className={`${css.list}${early ? ` ${css.fresh}` : ""}${open ? "" : ` ${css.shut}`} vote-list`}>
        {rows.map((r) => {
          const f = BY_ID.get(r.id)!, on = !!mine?.votes.includes(r.id);
          return (
            <article key={r.id} id={r.id} hidden={!visible.has(r.id)} className={on ? `${css.row} ${css.on}` : css.row}>
              {!early && <span className={r.votes && r.rank <= 3 ? `${css.rank} ${css.lead}` : css.rank}>{r.votes ? r.rank : "–"}</span>}
              <div className={css.name}>
                <div className={css.head}><h2><a id={`n-${r.id}`} href={`#${r.id}`} {...tx(f.name)} /></h2>{f.hard && <span className={css.hard} {...tx("Hard to check today")} />}</div>
                <p id={`a-${r.id}`} {...tx(f.ask)} />
                {say?.field === r.id && <p className={css.say} role="alert" {...tx(VOTE_ERRORS[say.error])} />}
              </div>
              <div className={css.meter}>
                {early ? sum > 0 && <span className={css.votes} {...tx(r.votes === 1 ? "{n} vote" : "{n} votes", { n: r.votes })} />
                  : <><span className={css.bar} aria-hidden="true"><i style={{ width: `${most ? (100 * r.tenths) / most : 0}%` }} /></span>
                    <b className={css.pct} {...ta("title", r.votes === 1 ? "{n} vote" : "{n} votes", { n: r.votes })}><span {...tx("{x}%", { x: r.tenths / 10 })} /></b></>}
              </div>
              {open && !out && <button type="button" id={`b-${r.id}`} className={`${css.btn} follow-in`} aria-pressed={on} aria-labelledby={`b-${r.id} n-${r.id}`} disabled={!mine && !unread} aria-disabled={busy === r.id || undefined} onClick={() => press(r.id, !on)}>
                {on && <Check />}<span {...tx(on ? "Voted" : "Vote")} /></button>}
              {open && <a id={`l-${r.id}`} className={out ? css.btn : `${css.btn} follow-out`} href="/login" onClick={link(r.id)} aria-labelledby={`l-${r.id} n-${r.id}`} {...tx("Vote")} />}
            </article>
          );
        })}
        {!wanted.length && <p className={css.none} role="status" {...tx("No field matches. Try another word, or all the groups.")} />}
      </div>
      {/* "Suggest a field" goes here, once there is such a form. */}
      <div className={css.end}>
        {left > 0 && <button type="button" className="btn" onClick={() => setShown(shown + STEP)} {...tx("Show {n} more", { n: Math.min(STEP, left) })} />}
        {wanted.length > 0 && <p {...tx("{shown} of {n} fields shown", { shown: visible.size, n: wanted.length })} />}
        <p {...tx("\"Hard to check today\" marks the fields where no program or clear rule can settle most answers yet.")} />
        {totals && <p {...tx("The votes were last counted at {time} UTC.", { time: new Date(totals.at).toISOString().slice(11, 16) })} />}
      </div>
    </>
  );
}
