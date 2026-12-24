import "server-only";
import { META, PROBLEMS, FIELDS, SOURCES, getProblem, inOrder, resolveId, withExcerpts, type Card, type Problem } from "@/lib/catalog";
import { catalogMatch } from "@/lib/d1";
import { cachedJSON } from "@/lib/edgecache";
import CLEARED from "@/data/elsewhere_cleared.json";
import { getElsewhereReports, getLiveMap, getStats } from "@/lib/db";
import { openReports, type Cleared } from "@/lib/elsewherestore";
import { handoutStop } from "@/lib/handoutstop";
import { outcomeOf, shownSolved, statementUnderReview } from "@/lib/outcome";
import { solvedIds } from "@/lib/solved-index";
import { twinOf } from "@/lib/taken-core";
import { withdrawnFrom } from "@/lib/withdrawn";
import { ask, inText, inTitles, levelStep, match, named, plain, queryOf, respell, stateLabel, startsLike, usualName, yearOf, LEVELS, PER_PAGE, type Filters, type Group, type State } from "@/lib/searchwords";

/**
 * The search by plain words (/search, /api/search and, with NEXT_PUBLIC_SEARCH, the home page). It extends the search
 * agents use (lib/catalog.ts search, /api/problems, unchanged): the words are first read by lib/searchwords.ts, the same
 * D1 full-text index answers them, and everything else (filters, order, counts) runs in memory.
 *
 * Bounded whatever is typed: 8 words, and at most five index queries of HITS rows a table for one reading (the titles, then the statements
 * and tags too when fewer than ENOUGH titles have the words; the same for the respelt words when that found next to nothing;
 * the titles with any of the words when nothing has them all). Reading the titles first is what keeps a common word cheap:
 * a common word is in far more texts than titles. And the list found, already in order, is kept an hour in
 * the data centre, so another filter, order or page of the same words neither reads the index nor ranks again.
 *
 * Never a false "nothing found": the HITS closest are enough to show the best ones, not to filter or to order. When the
 * index has more of them and a filter or another order is chosen, all of them are read first (ALL_HITS; no more rows are read
 * in D1, which sorts every match anyway). And when no title is left after the filters, the statements are looked at too.
 * So a search has at most four readings: the closest titles, all of them, the closest statements, all of them.
 */
const HITS = 2000, HITS_TTL = 3600, SOME = 200, RANKED = 1000, ENOUGH = 100, ALL_HITS = 100_000;
/** The answer to one address: as fresh as /api/problems shows a new proof to a visitor (its browser copy is 60 s). */
const ANSWER_TTL = 60;

/** The catalogue this isolate has: a new one never reads a list kept for another. A change to how the words are read or ranked,
 * or to what is kept, needs a new number in "find3" (and "search3" below), or copies of the old reading are served for an hour. */
const BUILD = `${META.upstreamCommit.slice(0, 12)}:${META.total}`;
async function hitsOf(expr: string, text: boolean, most: number): Promise<{ ids: string[]; full: boolean; titles: boolean }> {
  if (!text) {
    const t = await catalogMatch(inTitles(expr), most, true);
    if (t.ids.length >= ENOUGH) return { ...t, titles: true };
  }
  return { ...(await catalogMatch(expr, most, true)), titles: false };
}

/** What the desk knows and the catalogue does not: the problems proved here, and those reported solved elsewhere whose
 * report is not decided yet. */
export type Known = { solved: ReadonlySet<string>; reported: ReadonlySet<string> };

/** Why the desk does not offer a problem that has no proof here (app/api/desk/next: elsewhere, handoutStop, underReview, twinTaken), or null. */
export function heldWhy(p: Problem, k: Known): "reported" | "stopped" | "claimed" | "statement" | "withdrawn" | "twin" | null {
  if (k.reported.has(p.id)) return "reported";
  if (handoutStop(p.id)) return "stopped";
  if (p.claim) return "claimed";
  if (statementUnderReview(p.id)) return "statement";
  if (withdrawnFrom(p.id)) return "withdrawn";
  const twin = twinOf(p.id);
  return twin && k.solved.has(twin) ? "twin" : null;
}
const HELD_TEXT = {
  reported: "Someone sent a link to a solution published elsewhere. It is not confirmed yet, and the desk does not offer the problem until it is checked",
  stopped: "An answer or a proof was published elsewhere, so the desk no longer offers this problem. The source is on its page",
  claimed: "The desk does not offer this problem for now", withdrawn: "Withdrawn from its list, so the desk does not offer it",
  statement: "The formal statement was found wrong and is not fixed yet, so the desk does not offer this problem",
  twin: "The same problem is listed twice and a proof of the other listing was accepted, so the desk does not offer this one",
} as const;

/** One state per problem, from the build's lists, the live solved list and the reports. "reported" and "held": the desk
 * does not offer it, so it is never shown as open. */
export function stateOf(p: Problem, k: Known): State {
  if (k.solved.has(p.id)) {
    const o = outcomeOf(p.kind, p.id);
    return o === "open" ? "solved" : o === "pending" ? "checking" : o === "misstated" ? "held" : "done";
  }
  const why = heldWhy(p, k);
  if (why) return why === "reported" ? "reported" : "held";
  return p.kind === "open" ? "open" : p.kind === "unformalized" ? "unstated" : "known";
}

const HERE = new Set(["solved", "checking", "done"]), KIND_OF: Record<string, string> = { open: "open", unstated: "unformalized" };
/** stateOf(p) === want, without judging the problems that cannot be in that state (most of the catalogue). */
const stateIs = (p: Problem, want: string, k: Known) =>
  (!HERE.has(want) || k.solved.has(p.id)) && (want !== "reported" || k.reported.has(p.id)) && (!KIND_OF[want] || p.kind === KIND_OF[want]) && stateOf(p, k) === want;

/** The reports the desk reads (lib/db.ts), without those a review cleared: their problems only, one copy a minute in the data
 * centre. Null when there is none at all: the list could not be read (it has thousands), and the answer says so. */
const reportedIds = () => cachedJSON<string[] | null>("find3:reported", 60, async () => {
  const ids = Object.keys(openReports(await getElsewhereReports(), (CLEARED as unknown as { entries: Record<string, Cleared> }).entries));
  return ids.length ? ids : null;
});

/** Words of the titles and fields (4 letters or more, in three titles or more) with their number of titles: read only when
 * a search finds next to nothing, and made once a day per data centre. */
const words = async () => new Map(await cachedJSON<[string, number][]>(`find3:words:${BUILD}`, 86_400, async () => {
  const all = new Map<string, number>();
  const add = (text: string, n: number) => { for (const w of new Set(plain(text).split(" "))) if (w.length >= 4 && w.length <= 24 && !/\d/.test(w)) all.set(w, (all.get(w) ?? 0) + n); };
  for (const p of PROBLEMS) add(p.title, 1);
  for (const f of FIELDS) add(f, 5);
  return [...all].filter(([, n]) => n >= 3);
}));

export type Options = { fields: [string, number][]; sources: [string, number][]; levels: [string, number][]; years: [string, number][]; noYear: number; total: number };
/** What the filters offer, with how many problems of the catalogue each has. Counted once a day per data centre. */
export const optionsOf = (): Promise<Options> => cachedJSON(`find3:options:${BUILD}`, 86_400, async () => {
  const f = new Map<string, number>(), s = new Map<string, number>(), l = new Map<string, number>(), y = new Map<string, number>();
  const add = (m: Map<string, number>, k: string) => m.set(k, (m.get(k) ?? 0) + 1);
  let noYear = 0;
  for (const p of PROBLEMS) {
    for (const x of p.fields) add(f, x);
    add(s, p.source); add(l, levelStep(p.level));
    const yr = yearOf(p.id);
    if (yr === null) noYear++; else add(y, String(yr));
  }
  return { fields: FIELDS.map((x) => [x, f.get(x) ?? 0]), sources: SOURCES.map((x) => [x, s.get(x) ?? 0]), levels: LEVELS.map(([k]) => [k, l.get(k) ?? 0]),
    years: [...y].sort((a, b) => Number(b[0]) - Number(a[0])), noYear, total: PROBLEMS.length };
});

export type Found = Card & { liveAgents: number; solved: boolean; state: State; stateText: string; stateWhy: string; year: number | null; why: string };
export type Answer = {
  total: number;
  /** The index had more matches than are read: total counts the closest ones only. */
  capped: boolean;
  items: Found[];
  /** How the words were read, when that is not simply as typed. */
  read: { as: string; level: string; respelt: string; some: boolean; number: string; numberFound: boolean; titles: boolean; cut: boolean };
  /** With a year chosen: problems that match everything else and have no year. */
  noYear: number;
  /** The reports of solutions elsewhere could not be read: a problem shown as open may be one of them. */
  unsure: boolean;
  /** Nothing found: how many problems each filter alone keeps out. */
  without: [keyof Filters, number][];
};

type Reading = { list: Problem[] | null; groups: Group[]; read: Answer["read"]; capped: boolean; first: Set<string>; words: string[] };
/** A reading as it is kept: the ids, best first (null: the whole catalogue, "hard problems": a difficulty and nothing else). */
type Kept = { ids: string[] | null; first: number; groups: Group[]; read: Answer["read"]; capped: boolean };
const read1 = async (q: string, exact: boolean, text: boolean, most: number): Promise<Kept> => {
  const r = await reading(q, exact, text, most);
  return { ids: r.list && (r.groups.length ? best(r, r.list) : r.list).map((p) => p.id), first: r.first.size, groups: r.groups, read: r.read, capped: r.capped };
};
const kept = (q: string, exact: boolean, text: boolean) => cachedJSON<Kept>(`find3:${BUILD}:${exact ? "x" : "w"}${text ? "t" : ""}:${q.toLowerCase()}`, HITS_TTL, () => read1(q, exact, text, HITS));
const byIds = (ids: readonly string[]) => ids.map((id) => getProblem(id)).filter((p): p is Problem => Boolean(p));

async function reading(q: string, exact: boolean, text: boolean, most: number): Promise<Reading> {
  const read: Answer["read"] = { as: "", level: "", respelt: "", some: false, number: "", numberFound: false, titles: false, cut: false };
  // A number in a source, or an id: found in memory, first.
  const n = named(q), first = new Set<string>();
  if (n) {
    read.number = n.label;
    for (const p of PROBLEMS) if (n.erdos !== undefined ? p.erdos === n.erdos : n.starts.some((s) => startsLike(p.id, s))) first.add(p.id);
    read.numberFound = first.size > 0;
  } else if (/^[\w.«»'-]{3,160}$/.test(q) && /[.-]/.test(q)) {
    const id = resolveId(q);
    if (id) first.add(id);
  }
  if (n?.erdos !== undefined && first.size) return { list: byIds([...first]), groups: [], read, capped: false, first, words: [] };

  let asked = ask(q, exact);
  read.level = asked.level ?? "";
  read.cut = asked.cut;
  if (!asked.groups.length) return { list: asked.level ? null : byIds([...first]), groups: [], read, capped: false, first, words: [] };
  let { ids, full, titles } = await hitsOf(match(asked.groups, "all", exact), text, most);
  if (ids.length < 5 && !exact && !first.size && !n) {
    const v = await words();
    let far = false;
    const fixed = asked.words.map((w) => {
      const g = asked.groups.find((x) => x.typed === w && x.any.length === 1 && x.any[0] === w);
      const r = g ? respell(w, v) : null;
      if (r && (w.length < 6 || (v.get(w) ?? 0) > 0)) far = true;
      return r ?? w;
    });
    // With a few matches as typed, only a longer word no title has is taken for a slip.
    if (fixed.some((w, i) => w !== asked.words[i]) && (!ids.length || !far)) {
      const again = ask(fixed.join(" "));
      const more = await hitsOf(match(again.groups, "all"), text, most);
      if (more.ids.length > ids.length) { asked = again; ({ ids, full, titles } = more); read.respelt = fixed.join(" "); }
    }
  }
  // (the problem named by its number or its id is found already: nothing else is looked for in its place)
  if (!ids.length && !exact && !first.size && asked.groups.filter((g) => !g.weak).length > 1) {
    ({ ids, full } = await catalogMatch(inTitles(match(asked.groups, "some")), most > HITS ? most : SOME, true));
    read.some = ids.length > 0;
  }
  const as = asked.groups.filter((g) => !g.weak && (g.any.length > 1 || g.any[0] !== g.typed)).map((g) => `${g.typed} = ${g.any.join(" or ")}`);
  read.as = as.join(", ");
  read.titles = titles;
  // "Chromatic number of the plane" is Erdős problem 508, whose title is its number.
  const usual = exact ? undefined : usualName(asked.groups), known = usual && getProblem(usual);
  if (known) first.add(known.id);
  const rest = ids.filter((id) => !first.has(id));
  return { list: byIds([...first, ...rest]), groups: asked.groups, read, capped: full, first, words: asked.words };
}

/** The closest first: the index's order, lifted by a title that has the words (more when it is these words, and few others),
 * by fame, and by being open. A special case of a problem comes after the problem. Only the RANKED closest are weighed: the
 * index already puts titles first, and the rest keep its order. */
function best(r: Reading, list: Problem[]): Problem[] {
  const phrase = r.groups.map((g) => g.any[0]).join(" "), typed = r.words.join(" ");
  const strong = r.groups.filter((g) => !g.weak), weak = r.groups.filter((g) => g.weak);
  // A problem described in a sentence ("every even number is the sum of two primes") is seldom named so: its title counts less.
  const inTitle = strong.length >= 3 ? 0.4 : 1;
  const scored = list.slice(0, RANKED).map((p, i) => {
    const title = plain(p.title);
    let found = 0;
    for (const g of strong) found += inText(g, title);
    const part = strong.length ? found / strong.length : 0;
    let s = 0.3 * (1 - i / list.length) + 0.8 * (p.fame / 100) + inTitle * part * (0.45 + 0.25 * Math.min(1, r.groups.length / (title.split(" ").length || 1)));
    if (weak.length && part && weak.every((g) => inText(g, title))) s += 0.1;
    if (typed && part) {
      const main = p.title.includes(" — ") ? plain(p.title.split(" — ")[0]) : title;
      if (main === typed || main === phrase) s += 0.6;
      else if (r.words.length > 1 && (title.includes(typed) || title.includes(phrase))) s += 0.2;
    }
    if (p.kind === "known" || p.kind === "warmup") s -= 0.05;
    if (/\.variants?\b/.test(p.id)) s -= 0.12;
    if (r.first.has(p.id)) s += 10;
    return { p, s };
  });
  return [...scored.sort((a, b) => b.s - a.s).map((x) => x.p), ...list.slice(RANKED)];
}

/** Why a problem is in the list, in a few words: where each word was found. */
function whyOf(p: Problem, r: Kept): string {
  if (r.first && r.ids && r.ids.indexOf(p.id) < r.first) return r.read.number ? `${r.read.number}, by its number` : "By its id or usual name";
  const title = plain(p.title), at: Record<"title" | "field" | "text", string[]> = { title: [], field: [], text: [] };
  for (const g of r.groups) {
    if (g.weak) continue;
    const say = (has: (one: Group) => number) => g.any.find((a) => has({ ...g, any: [a] }));
    const t = say((x) => inText(x, title)), f = t ? undefined : p.fields.find((x) => inText(g, plain(x)));
    if (t) at.title.push(t); else if (f) { if (!at.field.includes(f)) at.field.push(f); } else at.text.push(g.any[0]);
  }
  const parts = [at.title.length ? `title: ${at.title.join(", ")}` : "", at.field.length ? `field: ${at.field.join(", ")}` : "",
    at.text.length ? `${r.read.some ? "not in the title" : "statement or tags"}: ${at.text.join(", ")}` : ""].filter(Boolean);
  return parts.length ? `Found in ${parts.join(" · ")}` : "";
}

/** The first n by year, newest first: within a year by the source's own number, which grows with time in each source;
 * problems without a year last, most known first. Only those n are really sorted. */
function newest(ps: Problem[], n: number): Problem[] {
  const keys = Float64Array.from(ps, (p) => { const y = yearOf(p.id); return y === null ? p.fame : y * 1e7 + (Number(/\d+/.exec(p.id)![0]) % 1e7); });
  const least = keys.length > n ? keys.slice().sort()[keys.length - n] : -1;
  const top: { p: Problem; k: number }[] = [];
  for (let i = 0; i < ps.length; i++) if (keys[i] >= least) top.push({ p: ps[i], k: keys[i] });
  return top.sort((a, b) => b.k - a.k || (a.p.id < b.p.id ? -1 : 1)).map((x) => x.p);
}

// The dearest test last.
const FILTERS = ["source", "field", "level", "state", "year"] as const;
type Test = (typeof FILTERS)[number];
const NOTHING_READ: Answer["read"] = { as: "", level: "", respelt: "", some: false, number: "", numberFound: false, titles: false, cut: false };
export async function find(f: Filters, desk: Known, live: ReadonlyMap<string, number>): Promise<Answer> {
  let r = f.q ? await kept(f.q, f.exact, f.text) : null;
  // More matches than were read: enough for "best match", not for a filter or another order. Not kept: such a list can be large,
  // and this isolate's few large places are for the solved list (lib/edgecache.ts); the answer itself is kept a minute.
  if (r?.capped && ((f.sort && f.sort !== "best") || r.read.level || FILTERS.some((k) => f[k]))) r = await read1(f.q, f.exact, f.text, ALL_HITS);
  // A difficulty chosen in the list wins over one read in the words.
  const read = { ...(r?.read ?? NOTHING_READ), ...(f.level ? { level: "" } : {}) };
  const want = { ...f, level: f.level || read.level };
  const sort = f.sort || (r?.ids && r.groups.length ? "best" : "known");
  const hits = r?.ids ? byIds(r.ids) : null;
  // Without words the catalogue's own orders, kept in memory (lib/catalog.ts), already narrowed to one source and field.
  const list = hits ?? inOrder(sort === "easiest" ? "easiest" : "famous", { source: f.source, field: f.field });
  const tests: Record<Test, (p: Problem) => boolean> = {
    source: (p) => p.source === want.source, field: (p) => p.fields.includes(want.field), level: (p) => levelStep(p.level) === want.level,
    state: (p) => stateIs(p, want.state, desk), year: (p) => { const y = yearOf(p.id); return want.year === "none" ? y === null : y === Number(want.year); },
  };
  const on = FILTERS.filter((k) => want[k] && (hits || (k !== "source" && k !== "field")));
  const keep: Problem[] = [];
  let noYear = 0;
  for (const p of list) {
    let ok = true;
    for (const k of on) if (!tests[k](p)) { ok = false; if (k === "year" && yearOf(p.id) === null) noYear++; break; }
    if (ok) keep.push(p);
  }
  // No title left: the statements have the last word before "nothing found".
  if (!keep.length && read.titles && !f.text) return find({ ...f, text: true }, desk, live);
  // Nothing left: how many each filter alone keeps out, so that the page can say which one to drop.
  const alone = new Map<keyof Filters, number>();
  if (!keep.length && r) for (const p of hits ?? list) {
    const out = on.filter((k) => !tests[k](p));
    if (out.length === 1) alone.set(out[0], (alone.get(out[0]) ?? 0) + 1);
  }
  if (hits && sort === "known") keep.sort((a, b) => b.fame - a.fame || b.difficulty - a.difficulty || a.id.localeCompare(b.id));
  if (hits && sort === "easiest") keep.sort((a, b) => a.level - b.level || a.difficulty - b.difficulty || a.id.localeCompare(b.id));
  const from = (f.page - 1) * PER_PAGE;
  const shown = (sort === "newest" ? newest(keep, from + PER_PAGE) : keep).slice(from, from + PER_PAGE);
  const cards = await withExcerpts(shown);
  return {
    total: keep.length, capped: Boolean(r?.capped), read, unsure: false, noYear: want.year && want.year !== "none" ? noYear : 0,
    without: [...alone].filter(([k]) => k !== "level" || f.level).sort((a, b) => b[1] - a[1]),
    items: shown.map((p, i) => {
      const state = stateOf(p, desk), why = state === "held" || state === "reported" ? heldWhy(p, desk) ?? "statement" : null;
      return { ...cards[i], liveAgents: live.get(p.id) ?? 0, solved: shownSolved(desk.solved, p.kind, p.id), state,
        stateText: p.kind === "warmup" && state === "known" ? "Warm-up" : stateLabel(state), stateWhy: why ? HELD_TEXT[why] : "", year: yearOf(p.id), why: r ? whyOf(p, r) : "" };
    }),
  };
}

/** The answer to one address, kept a minute in the data centre: the page and /api/search share it. */
export const answer = (f: Filters): Promise<Answer> => cachedJSON(`search3:${queryOf(f)}`, ANSWER_TTL, async () => {
  const [live, stats, reported] = await Promise.all([getLiveMap(), getStats(), reportedIds()]);
  return { ...(await find(f, { solved: solvedIds(stats.solved), reported: new Set(reported ?? []) }, live)), unsure: reported === null };
});
