/**
 * What a visitor types in the search, turned into words the catalogue uses, and the filters of /search as they stand in
 * its address. Pure functions, no imports, safe in the browser: lib/find.ts runs the search, components/Finder.tsx shows
 * it, tests/find.test.mjs checks both on the real catalogue.
 */

/** WORDS_MAX words of the subject are read; the small ones between them ("the", "is", "of") do not use up that number. */
export const Q_MAX = 120, WORDS_MAX = 8, WORDS_ALL = 20;
export const PER_PAGE = 30, PAGE_MAX = 60;

/** Lower case, no accents, no TeX marks, one space between words. */
export function plain(s: string): string {
  let t = s.toLowerCase();
  if (!/[^\x00-\x7f]/.test(t)) return t.replace(/['`]s\b/g, "").replace(/[^a-z0-9]+/g, " ").trim();
  // "x²+1", as the site itself writes a title, is "x^2+1" in the index: the exponent is a word of its own there.
  t = t.replace(/[²³¹⁰-ₜⁱᵏᵢⱼ]+/g, " $& ").replace(/≠/g, " ne ").replace(/ß/g, "ss").replace(/ø/g, "o").replace(/ł/g, "l").normalize("NFKD").replace(/[\u0300-\u036f]/g, "").replace(/[’‘]/g, "'");
  return t.replace(/['`]s\b/g, "").replace(/[^\p{L}\p{N}]+/gu, " ").trim();
}

// Words that say nothing about the subject (English, and the French ones a French visitor puts between two nouns).
const STOP = new Set(("a an the of in on for and or is are to by with from about all any some what which how who there do does can it its that this " +
  "me show find problem problems question questions math maths mathematics mathematical open unsolved " +
  "le la les un une des du de d l et en sur pour dans au aux est probleme problemes ouvert ouverts").split(" "));
// Words many titles have and many visitors leave out or mix up: they lift a title that has them, they never exclude one.
const WEAK = new Set("conjecture conjectures theorem theorems hypothesis hypotheses number numbers formula equation equations every each always no not non without".split(" "));

/** Everyday, British and French words, and the words the catalogue uses for them. Longest phrase first. */
const SAME: [string, string][] = [
  // American and British spelling, digits and words
  ["colour", "color"], ["colouring", "coloring"], ["colourings", "coloring"], ["colorings", "coloring"], ["coloration", "coloring"], ["coloriage", "coloring"], ["chromatique", "chromatic"], ["colored", "coloring"], ["coloured", "coloring"],
  ["neighbour", "neighbor"], ["centre", "center"], ["tiling", "tiling|tile"], ["tilings", "tiling|tile"], ["tiles", "tiling|tile"],
  // everyday words
  ["prime numbers", "prime"], ["prime number", "prime"], ["whole numbers", "integer"], ["whole number", "integer"], ["square numbers", "perfect square|square"],
  ["networks", "graph|network"], ["network", "graph|network"], ["shapes", "polygon|polyhedron|convex"], ["chance", "probability|random"], ["odds", "probability"],
  ["infinity", "infinite|infinity|cardinal"], ["randomness", "random"], ["balls", "ball|sphere"], ["oranges", "sphere packing"], ["sudoku", "latin square"], ["loops", "cycle|loop"], ["maps", "planar|map"],
  ["computers", "complexity|algorithm"], ["million dollar", "millennium"], ["million dollars", "millennium"], ["3x 1", "collatz"], ["3n 1", "collatz"], ["syracuse", "collatz"],
  ["p vs np", "p ne np|p vs np"], ["p versus np", "p ne np|p vs np"], ["p np", "p ne np|p vs np"], ["bsd", "birch swinnerton dyer|bsd"], ["flt", "fermat last theorem|flt"], ["rh", "riemann hypothesis"], ["pde", "partial differential|pde|pdes"],
  // French
  ["nombres premiers jumeaux", "twin prime"], ["nombres premiers", "prime"], ["nombre premier", "prime"], ["premiers jumeaux", "twin prime"], ["theorie des nombres", "number theory"], ["theorie des graphes", "graph"], ["theorie des groupes", "group theory"],
  ["hypothese", "hypothesis"], ["geometrie", "geometry"], ["algebre", "algebra"], ["topologie", "topology"], ["probabilites", "probability"], ["probabilite", "probability"], ["combinatoire", "combinatorics"], ["analyse", "analysis"], ["logique", "logic"],
  ["graphe", "graph"], ["graphes", "graph"], ["groupe", "group"], ["groupes", "group"], ["entiers", "integer"], ["entier", "integer"], ["carre", "square"], ["carres", "square"], ["somme", "sum"], ["sommes", "sum"], ["parfaits", "perfect"], ["parfait", "perfect"],
  ["noeud", "knot"], ["noeuds", "knot"], ["quatre", "four"], ["couleurs", "color"], ["couleur", "color"], ["polynome", "polynomial"], ["polynomes", "polynomial"], ["espace", "space"], ["ensemble", "set"], ["ensembles", "set"], ["pavage", "tiling|tile"], ["pavages", "tiling|tile"],
  ["nombre", "number"], ["nombres", "number"], ["theoreme", "theorem"], ["fonction", "function"], ["fonctions", "function"], ["courbe", "curve"], ["courbes", "curve"], ["courbes elliptiques", "elliptic curve"], ["matrice", "matrix|matrices"],
  // irregular plurals
  ["matrix", "matrix|matrices"], ["matrices", "matrix|matrices"], ["vertex", "vertex|vertices"], ["vertices", "vertex|vertices"], ["polyhedra", "polyhedron|polyhedra"], ["polyhedron", "polyhedron|polyhedra"], ["primes", "prime"], ["genera", "genus"], ["indices", "index"],
  ...["two 2", "three 3", "four 4", "five 5", "six 6", "seven 7", "eight 8", "nine 9", "ten 10"].map((x) => x.split(" ")).flatMap(([w, d]): [string, string][] => [[w, `${w}|${d}`]]),
];
const SAME_MAP = new Map(SAME);
const PHRASE_MAX = Math.max(...SAME.map(([k]) => k.split(" ").length));

// Words about difficulty rather than about the subject.
const LEVEL_WORDS: Record<string, string> = {};
for (const [step, words] of Object.entries({
  easier: "easy easier easiest simple simplest beginner beginners facile faciles", hard: "hard harder difficult difficile difficiles", veryhard: "hardest impossible",
})) for (const w of words.split(" ")) LEVEL_WORDS[w] = step;

/** One thing the visitor asked for: the word as typed, and the words any of which answers it (each may be a phrase). */
export type Group = { typed: string; any: string[]; weak: boolean };
export type Asked = { groups: Group[]; level: string | null; words: string[]; cut: boolean };

/** A simple plural and its singular share this stem ("squares" and "square", "cardinalities" and "cardinality"). */
export function stem(w: string): string {
  if (w.length > 5 && w.endsWith("ies")) return w.slice(0, -3);
  if (w.length > 4 && /(ss|sh|ch|x|z)es$/.test(w)) return w.slice(0, -2);
  if (w.length > 3 && w.endsWith("s") && !/(ss|us|is)$/.test(w)) return w.slice(0, -1);
  return w;
}

/** The query as groups of words. `exact`: the words as typed, nothing read into them. */
export function ask(q: string, exact = false): Asked {
  const all = plain(q.slice(0, Q_MAX)).split(" ").filter(Boolean), words: string[] = [];
  let count = 0;
  for (const w of all) {
    if (words.length === WORDS_ALL || ((exact || !STOP.has(w)) && ++count > WORDS_MAX)) break;
    words.push(w);
  }
  const cut = words.length < all.length;
  if (exact) return { groups: words.map((w) => ({ typed: w, any: [w], weak: false })), level: null, words, cut };
  let level: string | null = null;
  let groups: Group[] = [];
  for (let i = 0; i < words.length; ) {
    let n = Math.min(PHRASE_MAX, words.length - i), hit: string | undefined;
    for (; n > 0; n--) if ((hit = SAME_MAP.get(words.slice(i, i + n).join(" ")))) break;
    if (hit) {
      const typed = words.slice(i, i + n).join(" ");
      groups.push({ typed, any: hit.split("|"), weak: n === 1 && WEAK.has(hit) });
      i += n;
      continue;
    }
    const w = words[i++];
    if (Object.hasOwn(LEVEL_WORDS, w) && words.length > 1) { level = LEVEL_WORDS[w]; continue; }
    groups.push({ typed: w, any: [w], weak: WEAK.has(w) || STOP.has(w) });
  }
  // Without any other word, the small words are the query ("open", "numbers").
  if (groups.some((g) => !g.weak)) groups = groups.filter((g) => !STOP.has(g.typed));
  else groups = level ? [] : groups.slice(0, WORDS_MAX).map((g) => ({ ...g, weak: false }));
  return { groups, level, words, cut };
}

const quoted = (w: string) => `"${w.replace(/[^\p{L}\p{N}]/gu, "")}"`;
/** One word as an FTS5 term: any ending from 4 letters on ("squar" finds "squares"), else the word and its plural. */
function term(w: string, whole: boolean): string {
  const s = stem(w);
  return whole ? quoted(w) : s.length >= 4 ? `${quoted(s)}*` : s.length >= 2 && /\D/.test(s) ? `(${quoted(s)} OR ${quoted(`${s}s`)})` : quoted(s);
}
/** The groups as an FTS5 query. Every term is letters and digits between double quotes: nothing typed is ever an operator. */
export function match(groups: Group[], how: "all" | "some", exact = false): string {
  const need = groups.filter((g) => !g.weak);
  const one = (g: Group) => {
    const alts = g.any.map((a) => a.split(" ").map((w) => term(w, exact)).join(" AND "));
    return alts.length > 1 ? `(${alts.map((a) => `(${a})`).join(" OR ")})` : `(${alts[0]})`;
  };
  return need.map(one).join(how === "all" ? " AND " : " OR ");
}
/** The same query on the titles alone. */
export const inTitles = (expr: string) => `{title} : (${expr})`;

type Needle = { whole: string[]; start: string };
const needles = new WeakMap<Group, Needle[][]>();
/** How well a group is found in a text already made plain: 1 as a whole word (or its plural), 0.7 as the start of a longer
 * one, 0 when it is not there. */
export function inText(g: Group, text: string): number {
  let alts = needles.get(g);
  if (!alts) needles.set(g, alts = g.any.map((a) => a.split(" ").map((w) => { const s = stem(w); return { whole: [...new Set([` ${s} `, ` ${s}s `, ` ${w} `])], start: s.length >= 4 ? ` ${s}` : "" }; })));
  const t = ` ${text} `;
  let top = 0;
  for (const words of alts) {
    let v = 1;
    for (const n of words) {
      if (n.start && !t.includes(n.start)) { v = 0; break; }
      if (n.whole.some((x) => t.includes(x))) continue;
      if (!n.start) { v = 0; break; }
      v = 0.7;
    }
    if (v > top) top = v;
    if (top === 1) break;
  }
  return top;
}

/** Edits between two words (one letter added, dropped, changed, or two neighbours swapped), or max + 1 when more. */
export function edits(a: string, b: string, max: number): number {
  if (Math.abs(a.length - b.length) > max) return max + 1;
  let p2: number[] = [], p1 = Array.from({ length: b.length + 1 }, (_, i) => i);
  for (let i = 1; i <= a.length; i++) {
    const row = [i];
    let best = i;
    for (let j = 1; j <= b.length; j++) {
      let v = Math.min(p1[j] + 1, row[j - 1] + 1, p1[j - 1] + (a[i - 1] === b[j - 1] ? 0 : 1));
      if (i > 1 && j > 1 && a[i - 1] === b[j - 2] && a[i - 2] === b[j - 1]) v = Math.min(v, p2[j - 2] + 1);
      row.push(v);
      if (v < best) best = v;
    }
    if (best > max) return max + 1;
    p2 = p1; p1 = row;
  }
  return p1[b.length];
}

/** The word of the catalogue's titles that a misspelt one most likely is, or null. `vocab`: word to number of titles. */
export function respell(w: string, vocab: ReadonlyMap<string, number>): string | null {
  if (w.length < 4 || /\d/.test(w)) return null;
  const own = Math.max(vocab.get(w) ?? 0, vocab.get(stem(w)) ?? 0);
  const max = w.length >= 7 ? 2 : 1;
  let best: string | null = null, score = 0;
  for (const [v, n] of vocab) {
    if (v === w || Math.abs(v.length - w.length) > max || n < Math.max(2, own * 20)) continue;
    const d = edits(w, v, max);
    if (d > max) continue;
    const s = (d === 1 ? 1000 : 1) * (v[0] === w[0] ? 10 : 1) * Math.log2(1 + n);
    if (s > score) { score = s; best = v; }
  }
  return best;
}

/** Names people use for a problem whose title is only its number: the strong words typed, and the problem's id. */
const USUAL = new Map([["chromatic plane", "Erdos508.HadwigerNelsonProblem"], ["hadwiger nelson", "Erdos508.HadwigerNelsonProblem"], ["erdos straus", "Erdos242.erdos_242"]]);
export const usualName = (groups: Group[]) => USUAL.get(groups.filter((g) => !g.weak).map((g) => g.typed).join(" "));

// --- numbers and ids ---------------------------------------------------------------------------------------------------
/** A query that names a problem by its number in its source: how the ids of that problem start, or its Erdős number. */
export function named(q: string): { erdos?: number; starts: string[]; label: string } | null {
  const s = q.trim().toLowerCase().normalize("NFKD").replace(/[\u0300-\u036f]/g, "").replace(/^https?:\/\/(www\.)?/, "").slice(0, Q_MAX);
  let m: RegExpExecArray | null;
  if ((m = /^erd(?:o|oe)s(?:problems\.com\/(?:forum\/thread\/)?|[\s_-]*(?:problem|probleme)?[\s#_-]*(?:no\.?|number|n°)?\s*)(\d{1,4})$/.exec(s))) return { erdos: Number(m[1]), starts: [], label: `Erdős problem ${m[1]}` };
  // "A7598" is A007598 with its zeros left out.
  if ((m = /^(?:oeis(?:\.org)?[\s:/-]*)?a(\d{4,7})$/.exec(s))) { const a = m[1].padStart(6, "0"); return { starts: [`oeis-a${a}`, `OeisA${Number(a)}.`], label: `OEIS A${a}` }; }
  if ((m = /^(?:arxiv(?:\.org\/(?:abs|pdf|html))?[\s:/-]*)?(\d{4}\.\d{4,5})(?:v\d+)?(?:\.pdf)?$/.exec(s))) return { starts: [`arxiv-${m[1]}`, `Arxiv.${m[1]}.`, `Arxiv.«${m[1]}».`], label: `arXiv ${m[1]}` };
  if ((m = /^(?:mathoverflow(?:\.net\/(?:questions|q))?|mo)[\s:#/-]*(\d{2,7})(?:\/.*)?$/.exec(s))) return { starts: [`mo-${m[1]}`, `Mathoverflow${m[1]}.`], label: `MathOverflow question ${m[1]}` };
  if ((m = /^(?:math\.stackexchange\.com\/questions|mse)[\s:#/-]*(\d{2,8})(?:\/.*)?$/.exec(s))) return { starts: [`mse-${m[1]}`], label: `Mathematics Stack Exchange question ${m[1]}` };
  if ((m = /^green(?:'s)?(?:\s+open)?(?:\s+problem)?[\s#]*(\d{1,3})$/.exec(s))) return { starts: [`Green${m[1]}.`], label: `Green's open problem ${m[1]}` };
  return null;
}
export const startsLike = (id: string, start: string) => id === start || ((start.endsWith(".") || id[start.length] === ".") && id.startsWith(start));

// --- the year ----------------------------------------------------------------------------------------------------------
// Two sources carry a date in the catalogue: a MathOverflow question (the day it was asked) and an arXiv paper (its number
// starts with the year and month it was posted). MathOverflow numbers its questions in the order they are asked, so the
// first number of each year gives the year without storing a date per problem. The numbers below come from the 35,608 dated
// questions of data/extra3.json.gz: right for all but the three named here (tests/find.test.mjs compares every one).
const MO_FIRST: [number, number][] = [[2026, 506545], [2025, 485143], [2024, 461389], [2023, 437602], [2022, 412908], [2021, 380141], [2020, 349482], [2019, 319854], [2018, 289656],
  [2017, 258493], [2016, 227440], [2015, 191883], [2014, 153344], [2013, 117797], [2012, 84679], [2011, 50867], [2010, 10449], [2009, 0]];
const MO_ODD: Record<number, number> = { 194146: 2014, 194392: 2014, 290213: 2017 };
/** The year a problem's question was asked (MathOverflow) or its paper posted (arXiv); null when the catalogue has none. */
export function yearOf(id: string): number | null {
  const c = id.charCodeAt(0) | 32;
  if (c !== 109 && c !== 97) return null; // only "mo-", "Mathoverflow", "arxiv-" and "Arxiv."
  let m = /^(?:mo-|Mathoverflow)(\d+)(?=$|\.)/.exec(id);
  if (m) { const n = Number(m[1]); return MO_ODD[n] ?? MO_FIRST.find(([, from]) => n >= from)![0]; }
  m = /^(?:arxiv-|Arxiv\.«?)(\d\d)(?:0[1-9]|1[0-2])\.\d{4,5}(?!\d)/.exec(id);
  return m ? 2000 + Number(m[1]) : null;
}
export const YEAR_FIRST = 2007;

// --- the filters, as they stand in the address ----------------------------------------------------------------------------
/** Four steps of the level every problem already shows (lib/levelcore.ts: harder than about level% of the catalogue). */
export const LEVELS = [["easier", "Easier", 1, 25], ["medium", "Medium", 26, 50], ["hard", "Hard", 51, 75], ["veryhard", "Very hard", 76, 100]] as const;
export const levelStep = (level: number) => LEVELS.find(([, , , hi]) => level <= hi)?.[0] ?? "veryhard";
export const levelLabel = (k: string) => LEVELS.find(([x]) => x === k)?.[1] ?? k;

export const STATES = [
  ["open", "Open, ready to prove"], ["unstated", "Open, needs a Lean statement"], ["checking", "Proof accepted, being verified"], ["solved", "Solved here"],
  ["known", "Known result, needs a Lean proof"], ["done", "Known result, proved in Lean here"],
  ["reported", "Reported solved elsewhere, being checked"], ["held", "Not handed out now"],
] as const;
export type State = (typeof STATES)[number][0];
export const stateLabel = (k: string) => STATES.find(([x]) => x === k)?.[1] ?? k;

export const SORTS = [["best", "Best match"], ["known", "Most known"], ["easiest", "Easiest"], ["newest", "Newest"]] as const;
export type Sort = (typeof SORTS)[number][0];

export type Filters = { q: string; field: string; level: string; year: string; source: string; state: string; sort: string; page: number; exact: boolean; text: boolean };
export const NONE: Filters = { q: "", field: "", level: "", year: "", source: "", state: "", sort: "", page: 1, exact: false, text: false };
type Known = { fields: readonly string[]; sources: readonly string[] };

/** The filters of an address. A value the catalogue does not have is dropped, never searched. */
export function filtersOf(get: (k: string) => string | null | undefined, known: Known): Filters {
  const one = (k: string, ok: (v: string) => boolean) => { const v = (get(k) ?? "").slice(0, 120); return v && ok(v) ? v : ""; };
  const q = (get("q") ?? "").slice(0, Q_MAX).replace(/[\u0000-\u001f\u007f]+/g, " ").replace(/\s+/g, " ").trim();
  const year = one("year", (v) => v === "none" || (/^\d{4}$/.test(v) && Number(v) >= YEAR_FIRST && Number(v) <= 2099));
  const sort = one("sort", (v) => SORTS.some(([k]) => k === v));
  const page = /^\d{1,3}$/.test(get("page") ?? "") ? Math.min(PAGE_MAX, Math.max(1, Number(get("page")))) : 1;
  return {
    q, year, page, field: one("field", (v) => known.fields.includes(v)), source: one("source", (v) => known.sources.includes(v)),
    level: one("level", (v) => LEVELS.some(([k]) => k === v)), state: one("state", (v) => STATES.some(([k]) => k === v)),
    // The usual order is not written: best match with words, most known without.
    sort: sort === (q ? "best" : "known") || (!q && sort === "best") ? "" : sort, exact: Boolean(q) && get("exact") === "1",
    // Look in the statements too, even when many titles have the words (lib/find.ts).
    // One letter is in nearly every statement: never looked for there.
    text: q.length > 1 && get("text") === "1",
  };
}
/** The filters as a query string, always in this order and without the empty ones: one search, one address, one stored copy. */
export function queryOf(f: Filters): string {
  const sp = new URLSearchParams();
  for (const k of ["q", "field", "level", "year", "source", "state", "sort"] as const) if (f[k]) sp.set(k, f[k]);
  if (f.exact) sp.set("exact", "1");
  if (f.text) sp.set("text", "1");
  if (f.page > 1) sp.set("page", String(f.page));
  return sp.toString();
}
export const hrefOf = (f: Filters) => { const s = queryOf(f); return s ? `/search?${s}` : "/search"; };
