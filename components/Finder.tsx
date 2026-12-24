"use client";
import { useEffect, useRef, useState, type MouseEvent } from "react";
import Link from "@/components/Link";
import ProblemRow from "./ProblemRow";
import type { Answer, Options } from "@/lib/find";
import { N, ta, tas, tr, tx } from "@/lib/i18n";
import { filtersOf, hrefOf, levelLabel, queryOf, stateLabel, LEVELS, NONE, PAGE_MAX, PER_PAGE, Q_MAX, SORTS, STATES, type Filters } from "@/lib/searchwords";

/** After the last key, before a search is sent: longer than the older box (180 ms), so a word typed is one search, not five. */
const WAIT_MS = 400;
const NAMES = { q: N("Words"), field: N("Field"), level: N("Difficulty"), year: N("Year"), source: N("Source list"), state: N("State") } as const;
type Name = keyof typeof NAMES;
const valueOf = (f: Filters, k: Name) => (k === "level" ? levelLabel(f.level) : k === "state" ? stateLabel(f.state) : k === "year" ? (f.year === "none" ? N("No year known") : f.year) : f[k]);

/**
 * The search by plain words (lib/find.ts). It is a plain form that sends its fields to /search: it works without JavaScript,
 * and with it the list changes in place. The address always holds the search, to be shared.
 */
export default function Finder({ filters, first, options }: { filters: Filters; first: Answer; options: Options }) {
  const [f, setF] = useState(filters);
  const [shown, setShown] = useState({ f: filters, a: first });
  const [busy, setBusy] = useState(false);
  const [failed, setFailed] = useState(false);
  const seen = useRef(new Map<string, Answer>([[queryOf(filters), first]]));
  /** The search asked for last, as in the address. */
  const last = useRef(queryOf(filters));
  const run = useRef<{ timer?: ReturnType<typeof setTimeout>; ctl?: AbortController }>({});
  const top = useRef<HTMLDivElement>(null), formRef = useRef<HTMLFormElement>(null);

  /** A choice (a filter, a page, another reading) is a step the Back button undoes; letters typed are not. */
  function search(next: Filters, wait = 0, step = !wait) {
    setF(next);
    clearTimeout(run.current.timer);
    run.current.ctl?.abort();
    const known = { fields: options.fields.map(([x]) => x), sources: options.sources.map(([x]) => x) };
    const clean = filtersOf((k) => (k === "exact" || k === "text" ? (next[k] ? "1" : "") : String(next[k as keyof Filters])), known);
    // One letter is not a search yet.
    if (clean.q.length === 1 && wait) { setBusy(false); return; }
    const key = (last.current = queryOf(clean));
    const show = (a: Answer) => {
      setShown({ f: clean, a }); setBusy(false); setFailed(false);
      const to = hrefOf(clean);
      if (to === window.location.pathname + window.location.search) return;
      if (step) window.history.pushState(null, "", to);
      else window.history.replaceState(window.history.state, "", to);
    };
    const old = seen.current.get(key);
    if (old) { show(old); return; }
    run.current.timer = setTimeout(async () => {
      const ctl = (run.current.ctl = new AbortController());
      setBusy(true);
      try {
        const r = await fetch(`/api/search?${key}`, { signal: ctl.signal });
        if (!r.ok) throw new Error(String(r.status));
        const a = (await r.json()) as Answer;
        if (seen.current.size > 40) seen.current.clear();
        seen.current.set(key, a);
        if (!ctl.signal.aborted) show(a);
      } catch {
        if (!ctl.signal.aborted) { setBusy(false); setFailed(true); }
      }
    }, wait);
  }
  // On start, two things can be ahead of the filters this page was made with: the address (the browser's Back button, when
  // the router kept an older page), and the form, when words were typed before this script had loaded (a slow phone).
  useEffect(() => {
    const known = { fields: options.fields.map(([x]) => x), sources: options.sources.map(([x]) => x) };
    const form = new FormData(formRef.current!), typed = filtersOf((k) => form.get(k) as string | null, known);
    const same = (["q", "field", "level", "year", "source", "state"] as const).every((k) => typed[k] === filters[k]);
    if (!same) search({ ...typed, page: 1 }, 0, false);
    else follow();
    function follow() {
      if (window.location.pathname !== "/search") return;
      const sp = new URLSearchParams(window.location.search), now = filtersOf((k) => sp.get(k), known);
      if (queryOf(now) !== last.current) search(now, 0, false);
    }
    window.addEventListener("popstate", follow);
    const r = run.current;
    return () => { window.removeEventListener("popstate", follow); clearTimeout(r.timer); r.ctl?.abort(); };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, []);

  /** A link that changes the search in place when it can, and is an ordinary link otherwise (new tab, no JavaScript). */
  const go = (next: Partial<Filters>, up = false) => {
    const to = { ...shown.f, page: 1, ...next };
    return { href: hrefOf(to), rel: "nofollow", onClick: (e: MouseEvent) => {
      if (e.metaKey || e.ctrlKey || e.shiftKey || e.altKey || e.button) return;
      e.preventDefault();
      search(to);
      if (up) top.current?.scrollIntoView({ block: "start" });
    } };
  };
  const pick = (k: keyof Filters) => (e: { target: { value: string } }) => search({ ...f, page: 1, [k]: e.target.value });

  const { a, f: s } = shown, { read } = a;
  const on = (["field", "level", "year", "source", "state"] as const).filter((k) => s[k]);
  const pages = Math.min(PAGE_MAX, Math.max(1, Math.ceil(a.total / PER_PAGE)));
  const from = (s.page - 1) * PER_PAGE;
  const select = (k: "field" | "source" | "level" | "year" | "state", any: string, opts: readonly (readonly [string, string, number?])[], label: string = NAMES[k]) => (
    <label className="find-f"><span {...tx(label)} />
      <select className="select" name={k} value={f[k]} onChange={pick(k)}>
        <option value="" {...tx(any)} />
        {opts.map(([v, word, n]) => <option key={v} value={v} {...(n === undefined ? tx(word) : tx("{word} ({n})", { word, n }))} />)}
      </select>
    </label>
  );
  return (
    <div className="find" ref={top}>
      <form ref={formRef} autoComplete="off" action="/search" method="get" role="search" onSubmit={(e) => { e.preventDefault(); search({ ...f, page: 1 }); }}>
        <div className="find-q">
          <input className="input q" type="search" name="q" maxLength={Q_MAX} autoComplete="off" enterKeyHint="search" value={f.q}
            {...tas({ "aria-label": N("Search the problems"), placeholder: N("prime numbers, graph colouring, Collatz, Erdős 535…") })} onChange={(e) => search({ ...f, q: e.target.value, exact: false, text: false, page: 1 }, WAIT_MS)} />
          <button className="btn" type="submit" {...tx("Search")} />
        </div>
        <div className="find-row">
          {select("field", N("Any field"), options.fields.map(([x, n]) => [x, x, n] as const))}
          {select("level", N("Any difficulty"), LEVELS.map(([k, name], i) => [k, name, options.levels[i][1]] as const))}
          {select("year", N("Any year"), [...options.years.map(([y, n]) => [y, y, n] as const), ["none", N("No year known"), options.noYear]], N("Year asked or posted"))}
          {select("source", N("Any source"), options.sources.map(([x, n]) => [x, x, n] as const))}
          {select("state", N("Any state"), STATES)}
          <label className="find-f"><span {...tx("Order")} />
            <select className="select" name="sort" value={f.sort} onChange={pick("sort")}>
              {/* the usual order is sent empty: without JavaScript, words typed in a page that had none get the best match first */}
              {SORTS.filter(([k]) => k !== "best" || f.q).map(([k, name]) => <option key={k} value={k === (f.q ? "best" : "known") ? "" : k} {...tx(name)} />)}
            </select>
          </label>
        </div>
      </form>
      <details className="find-help">
        <summary {...tx("What the filters mean")} />
        <p {...tx("Difficulty is the level shown next to each problem, an estimate from 1 to 100 by rank in the catalogue, cut in four: easier 1 to 25, medium 26 to 50, hard 51 to 75, very hard 76 to 100.")} />
        <p {...tx("The year is the one a question was asked on MathOverflow or a paper was posted on arXiv. {n} of the {all} problems have one. The other {rest}, from Erdős, the OEIS, Wikipedia and other lists, have no year in our data.", { n: options.total - options.noYear, all: options.total, rest: options.noYear })} />
        <p {...tx("“Reported solved elsewhere, being checked” means someone sent a link to a published solution. It is not confirmed yet, and the desk does not offer the problem meanwhile.")} />
        <p {...tx("“Not handed out now” means an answer or a proof was published elsewhere, a solution has been announced but not checked, the formal statement was found wrong and is not fixed yet, or the problem is listed twice and the other listing has an accepted proof.")} />
      </details>

      {on.length > 0 && <p className="find-on">{on.map((k) => <a key={k} className="badge" {...go({ [k]: "" })} {...ta("aria-label", "Remove the filter {word}: {word2}", { word: NAMES[k], word2: valueOf(s, k) })}><span {...tx("{word}: {word2}", { word: NAMES[k], word2: valueOf(s, k) })} /> <span aria-hidden="true">×</span></a>)}
        {on.length > 1 && <a {...go({ field: "", level: "", year: "", source: "", state: "" })} {...tx("Remove all filters")} />}</p>}

      <div aria-live="polite" className="count">
        {failed || busy || a.total === 0 ? <span key="none" {...tx(failed ? "The search did not answer. Try again in a moment." : busy ? "Searching…" : "No problem found")} /> : <>
          <b {...tx(a.total === 1 ? "{n} problem" : a.capped ? "{n} or more problems" : "{n} problems", { n: a.total })} />
          {a.total > PER_PAGE && <> · <span {...tx("{from} to {to} shown", { from: from + 1, to: Math.min(a.total, from + a.items.length) })} /></>}
        </>}
      </div>
      {a.unsure && !busy && !failed && <p className="find-read" {...tx("The reports of solutions found elsewhere could not be read just now: a problem shown as open here may be one of them.")} />}
      {!busy && !failed && <Reading a={a} s={s} go={go} />}

      {a.items.length > 0 && <div className="results" aria-busy={busy}>{a.items.map((p) => <ProblemRow key={p.id} p={p} />)}</div>}
      {a.total === 0 && !busy && !failed && (
        <div className="results"><div className="row find-none"><div>
          <h3 {...(s.q ? tx(on.length ? "Nothing matches “{q}” with these filters." : "Nothing matches “{q}”.", { q: s.q }) : tx("Nothing matches these filters."))} />
          {a.without.length > 0 ? <ul>{a.without.map(([k, n]) => <li key={k}><a {...go({ [k]: "" })} {...tx("Without {word}: {word2}", { word: NAMES[k as Name], word2: valueOf(s, k as Name) })} /> · <span {...tx(n === 1 ? "{n} problem" : "{n} problems", { n })} /></li>)}</ul>
            : on.length > 1 || (on.length && s.q) ? <p><a {...go({ field: "", level: "", year: "", source: "", state: "" })} {...tx("Search without the filters")} /></p> : null}
          {s.q && read.titles && <p><a {...go({ text: true })} {...tx("Look in the statements too, not only in the titles")} /></p>}
          <p><span {...tx("Try one word instead of several, or the English name. Some searches that work:")} /> {["prime numbers", "graph colouring", "sums of squares", "knots"].map((q, i) => <span key={q}>{i ? ", " : ""}<a {...go({ ...NONE, q })}>{q}</a></span>)}.</p>
          <p {...tr("Is the problem missing? <a>Propose it</a>.", { a: "/propose" })} />
        </div></div></div>
      )}
      {a.total > 0 && a.items.length === 0 && !busy && <p><span {...tx("This page is past the last result.")} /> <a {...go({ page: 1 }, true)} {...tx("Go to the first page")} /></p>}
      {pages > 1 && a.items.length > 0 && (
        <nav className="find-pages" {...ta("aria-label", "Pages of results")}>
          {s.page > 1 ? <a className="btn" {...go({ page: s.page - 1 }, true)} {...tx("Previous")} /> : <span />}
          <span {...tx("Page {page} of {last}", { page: s.page, last: pages })} />
          {s.page < pages ? <a className="btn" {...go({ page: s.page + 1 }, true)} {...tx("Next")} /> : <span />}
        </nav>
      )}
    </div>
  );
}

/** How the words were read, whenever that is not simply as typed, with the way back to the exact words. */
function Reading({ a, s, go }: { a: Answer; s: Filters; go: (next: Partial<Filters>) => { href: string; rel: string; onClick: (e: MouseEvent) => void } }) {
  const { read } = a, lines: React.ReactNode[] = [];
  if (s.exact) return <p className="find-read"><span {...tx(read.titles ? "Exact words only, in the titles." : "Exact words only.")} /> <a {...go({ exact: false })} {...tx("Search in the usual way")} /></p>;
  if (read.number && !read.numberFound) lines.push(<><span {...tx("{q} is not in the catalogue.", { q: read.number })} />{a.total ? <> <span {...tx("These problems mention it.")} /></> : null}</>);
  if (read.respelt) lines.push(<span {...tr("Showing results for <b>{q}</b>.", {}, { q: read.respelt })} />);
  if (read.as) lines.push(<span {...tx("Read as: {q}.", { q: read.as })} />);
  if (read.level) lines.push(<span {...tx("Difficulty read from your words: {word}.", { word: levelLabel(read.level) })} />);
  if (read.some) lines.push(<span {...tx("No problem has all these words. These have at least one of them.")} />);
  if (read.cut) lines.push(<span {...tx("Only the first words were used: the search takes eight, small ones not counted.")} />);
  if (a.noYear) lines.push(<span {...tx(a.noYear === 1 ? "{n} more matches but has no year known." : "{n} more match but have no year known.", { n: a.noYear })} />);
  if (read.titles && a.total) lines.push(<><span {...tx("These have the words in their title.")} /> <a {...go({ text: true })} {...tx("Look in the statements too")} /></>);
  if (!lines.length) return null;
  return <p className="find-read">{lines.map((l, i) => <span key={i}>{l} </span>)}{(read.respelt || read.as || read.level) && <a {...go({ exact: true })} {...tx("Search the exact words instead")} />}</p>;
}
