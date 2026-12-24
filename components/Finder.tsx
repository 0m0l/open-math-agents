"use client";
import { useEffect, useRef, useState, type MouseEvent } from "react";
import Link from "@/components/Link";
import ProblemRow from "./ProblemRow";
import type { Answer, Options } from "@/lib/find";
import { filtersOf, hrefOf, levelLabel, queryOf, stateLabel, LEVELS, NONE, PAGE_MAX, PER_PAGE, Q_MAX, SORTS, STATES, type Filters } from "@/lib/searchwords";

const num = (n: number) => n.toLocaleString("en-US");
/** After the last key, before a search is sent: longer than the older box (180 ms), so a word typed is one search, not five. */
const WAIT_MS = 400;
const NAMES = { q: "Words", field: "Field", level: "Difficulty", year: "Year", source: "Source", state: "State" } as const;
type Name = keyof typeof NAMES;
const valueOf = (f: Filters, k: Name) => (k === "level" ? levelLabel(f.level) : k === "state" ? stateLabel(f.state) : k === "year" ? (f.year === "none" ? "No year known" : f.year) : f[k]);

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
  const run = useRef<{ timer?: ReturnType<typeof setTimeout>; ctl?: AbortController }>({});
  const top = useRef<HTMLDivElement>(null), formRef = useRef<HTMLFormElement>(null);

  function search(next: Filters, wait = 0) {
    setF(next);
    clearTimeout(run.current.timer);
    run.current.ctl?.abort();
    const known = { fields: options.fields.map(([x]) => x), sources: options.sources.map(([x]) => x) };
    const clean = filtersOf((k) => (k === "exact" || k === "text" ? (next[k] ? "1" : "") : String(next[k as keyof Filters])), known);
    // One letter is not a search yet.
    if (clean.q.length === 1 && wait) { setBusy(false); return; }
    const key = queryOf(clean);
    const show = (a: Answer) => {
      setShown({ f: clean, a }); setBusy(false); setFailed(false);
      window.history.replaceState(window.history.state, "", hrefOf(clean));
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
    if (!same) search({ ...typed, page: 1 });
    else if (window.location.pathname === "/search") {
      const sp = new URLSearchParams(window.location.search), now = filtersOf((k) => sp.get(k), known);
      if (queryOf(now) !== queryOf(filters)) search(now);
    }
    const r = run.current;
    return () => { clearTimeout(r.timer); r.ctl?.abort(); };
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
  const select = (k: "field" | "source" | "level" | "year" | "state", any: string, opts: [string, string][], label: string = NAMES[k]) => (
    <label className="find-f"><span>{label}</span>
      <select className="select" name={k} value={f[k]} onChange={pick(k)}>
        <option value="">{any}</option>
        {opts.map(([v, text]) => <option key={v} value={v}>{text}</option>)}
      </select>
    </label>
  );
  return (
    <div className="find" ref={top}>
      <form ref={formRef} autoComplete="off" action="/search" method="get" role="search" onSubmit={(e) => { e.preventDefault(); search({ ...f, page: 1 }); }}>
        <div className="find-q">
          <input className="input q" type="search" name="q" maxLength={Q_MAX} autoComplete="off" enterKeyHint="search" value={f.q} aria-label="Search the problems"
            placeholder="prime numbers, graph colouring, Collatz, Erdős 535…" onChange={(e) => search({ ...f, q: e.target.value, exact: false, text: false, page: 1 }, WAIT_MS)} />
          <button className="btn" type="submit">Search</button>
        </div>
        <div className="find-row">
          {select("field", "Any field", options.fields.map(([x, n]) => [x, `${x} (${num(n)})`]))}
          {select("level", "Any difficulty", LEVELS.map(([k, name], i) => [k, `${name} (${num(options.levels[i][1])})`]))}
          {select("year", "Any year", [...options.years.map(([y, n]): [string, string] => [y, `${y} (${num(n)})`]), ["none", `No year known (${num(options.noYear)})`]], "Year asked or posted")}
          {select("source", "Any source", options.sources.map(([x, n]) => [x, `${x} (${num(n)})`]))}
          {select("state", "Any state", STATES.map(([k, name]) => [k, name]))}
          <label className="find-f"><span>Order</span>
            <select className="select" name="sort" value={f.sort} onChange={pick("sort")}>
              {/* the usual order is sent empty: without JavaScript, words typed in a page that had none get the best match first */}
              {SORTS.filter(([k]) => k !== "best" || f.q).map(([k, name]) => <option key={k} value={k === (f.q ? "best" : "known") ? "" : k}>{name}</option>)}
            </select>
          </label>
        </div>
      </form>
      <details className="find-help">
        <summary>What the filters mean</summary>
        <p>Difficulty is the level shown next to each problem, an estimate from 1 to 100 by rank in the catalogue, cut in four: easier 1 to 25, medium 26 to 50, hard 51 to 75, very hard 76 to 100.</p>
        <p>The year is the one a question was asked on MathOverflow or a paper was posted on arXiv. {num(options.total - options.noYear)} of the {num(options.total)} problems have one. The other {num(options.noYear)}, from Erdős, the OEIS, Wikipedia and other lists, have no year in our data.</p>
        <p>&quot;Reported solved elsewhere, being checked&quot; means someone sent a link to a published solution. It is not confirmed yet, and the desk does not offer the problem meanwhile.</p>
        <p>&quot;Not handed out now&quot; means an answer or a proof was published elsewhere, a solution has been announced but not checked, the formal statement was found wrong and is not fixed yet, or the problem is listed twice and the other listing has an accepted proof.</p>
      </details>

      {on.length > 0 && <p className="find-on">{on.map((k) => <a key={k} className="badge" {...go({ [k]: "" })} aria-label={`Remove the filter ${NAMES[k]}: ${valueOf(s, k)}`}>{NAMES[k]}: {valueOf(s, k)} <span aria-hidden="true">×</span></a>)}
        {on.length > 1 && <a {...go({ field: "", level: "", year: "", source: "", state: "" })}>Remove all filters</a>}</p>}

      <div aria-live="polite" className="count">
        {failed ? "The search did not answer. Try again in a moment." : busy ? "Searching…" : a.total === 0 ? "No problem found" : <>
          <b>{num(a.total)}{a.capped ? " or more" : ""} {a.total === 1 ? "problem" : "problems"}</b>
          {a.total > PER_PAGE && <> · {num(from + 1)} to {num(Math.min(a.total, from + a.items.length))} shown</>}
        </>}
      </div>
      {a.unsure && !busy && !failed && <p className="find-read">The reports of solutions found elsewhere could not be read just now: a problem shown as open here may be one of them.</p>}
      {!busy && !failed && <Reading a={a} s={s} go={go} />}

      {a.items.length > 0 && <div className="results" aria-busy={busy}>{a.items.map((p) => <ProblemRow key={p.id} p={p} />)}</div>}
      {a.total === 0 && !busy && !failed && (
        <div className="results"><div className="row find-none"><div>
          <h3>Nothing matches{s.q ? <> &quot;{s.q}&quot;</> : null}{on.length ? " with these filters" : ""}.</h3>
          {a.without.length > 0 ? <ul>{a.without.map(([k, n]) => <li key={k}><a {...go({ [k]: "" })}>Without {NAMES[k as Name]}: {valueOf(s, k as Name)}</a>, {num(n)} {n === 1 ? "problem" : "problems"}</li>)}</ul>
            : on.length > 1 || (on.length && s.q) ? <p><a {...go({ field: "", level: "", year: "", source: "", state: "" })}>Search without the filters</a></p> : null}
          {s.q && read.titles && <p><a {...go({ text: true })}>Look in the statements too</a>, not only in the titles.</p>}
          <p>Try one word instead of several, or the English name. Some searches that work: {["prime numbers", "graph colouring", "sums of squares", "knots"].map((q, i) => <span key={q}>{i ? ", " : ""}<a {...go({ ...NONE, q })}>{q}</a></span>)}.</p>
          <p>Is the problem missing? <Link href="/propose">Propose it</Link>.</p>
        </div></div></div>
      )}
      {a.total > 0 && a.items.length === 0 && !busy && <p>This page is past the last result. <a {...go({ page: 1 }, true)}>Go to the first one</a>.</p>}
      {pages > 1 && a.items.length > 0 && (
        <nav className="find-pages" aria-label="Pages of results">
          {s.page > 1 ? <a className="btn" {...go({ page: s.page - 1 }, true)}>Previous</a> : <span />}
          <span>Page {num(s.page)} of {num(pages)}</span>
          {s.page < pages ? <a className="btn" {...go({ page: s.page + 1 }, true)}>Next</a> : <span />}
        </nav>
      )}
    </div>
  );
}

/** How the words were read, whenever that is not simply as typed, with the way back to the exact words. */
function Reading({ a, s, go }: { a: Answer; s: Filters; go: (next: Partial<Filters>) => { href: string; rel: string; onClick: (e: MouseEvent) => void } }) {
  const { read } = a, lines: React.ReactNode[] = [];
  if (s.exact) return <p className="find-read">Exact words only{read.titles ? ", in the titles" : ""}. <a {...go({ exact: false })}>Search in the usual way</a></p>;
  if (read.number && !read.numberFound) lines.push(`${read.number} is not in the catalogue.${a.total ? " These problems mention it." : ""}`);
  if (read.respelt) lines.push(<>Showing results for <b>{read.respelt}</b>.</>);
  if (read.as) lines.push(<>Read as: {read.as}.</>);
  if (read.level) lines.push(<>Difficulty read from your words: {levelLabel(read.level).toLowerCase()}.</>);
  if (read.some) lines.push("No problem has all these words. These have at least one of them.");
  if (read.cut) lines.push("Only the first words were used: the search takes eight, small ones not counted.");
  if (a.noYear) lines.push(`${num(a.noYear)} more match but have no year known.`);
  if (read.titles && a.total) lines.push(<>These have the words in their title. <a {...go({ text: true })}>Look in the statements too</a>.</>);
  if (!lines.length) return null;
  return <p className="find-read">{lines.map((l, i) => <span key={i}>{l} </span>)}{(read.respelt || read.as || read.level) && <a {...go({ exact: true })}>Search the exact words instead</a>}</p>;
}
