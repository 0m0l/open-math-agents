/**
 * The figures of /live/labs: every row of the solved list (lib/db.ts getSolvedWhole, the source of /live, /solved and
 * /calendar) in exactly one line, so that the lines add up to the total those pages show. Pure and in one pass. The contract
 * for the page is the type LabsReport. Tests: tests/labstats.test.mjs.
 *
 * A row is a problem or a step proved, once, with its proof on record. Its line: the lab that made the model declared in the
 * pull request (lib/modelnames.ts), or "several" (models of two labs or more), "unclear" (a text that names no model we
 * know, or only a tool), "none" (nothing declared) or "closed" (a problem closed by the proofs of all its steps: it has no
 * pull request, and so no declaration, of its own).
 */
import type { Lab } from "@/lib/labs";
import { modelsNamed } from "@/lib/modelnames";
import type { Outcome } from "@/lib/outcome";
import type { LabRanking, LabRow } from "@/lib/rankcore";

export type StatRow = { problem_id: string; handle: string; agent?: string | null; model?: string | null; points?: number; created_at: string };
export type Figures = {
  /** Rows. = open + pending + misstated + known + warmup + steps. */
  total: number;
  /** Open problems: statement checked and right; still waiting for that check; checked and found mis-stated. */
  open: number; pending: number; misstated: number;
  known: number; warmup: number; steps: number;
  /** open + pending + known. */
  problems: number;
  /** The 24 hours to `at`, as /live. */
  day: number;
  /** The last 7 full UTC days, and the 7 before, as /live and /calendar. */
  week: number; before: number;
  /** Of `day` and of `week`: open problems solved (statement checked), and problems proved. */
  dayOpen: number; dayProblems: number; weekOpen: number; weekProblems: number;
  /** Different accounts: ever, in `week`, in `before`. Not additive: one person can be in several lines. */
  people: number; active: number; activeBefore: number;
  points: number;
};
/** One line of the page. */
export type Line = Figures & {
  /** Proofs of each of the DAYS full UTC days before today, oldest first: the last 7 make `week`, the 7 before them `before`. */
  days: number[];
  /** The 5 fields of mathematics with most rows, [name, rows]; a step counts in its problem's field. They do not add up to `total`. */
  fields: [string, number][];
};
export type ModelLine = Figures & { name: string; /** The most used spellings, as declared, at most 5, and how many there are. */ spellings: string[]; spelled: number };
export type LabLine = Line & {
  /** rank: by the rule on the page (byRule). rankProblems: by problems proved, which does not depend on how far the checking has got. */
  lab: Lab; rank: number; rankProblems: number;
  /** Every model of the lab, most proofs first; they add up to `total`. A run of several models of the lab is in SAME_LAB. */
  models: ModelLine[];
  /** Rows of the "several" line that name this lab too. Not in `total`. */
  shared: number;
};
export type LabsReport = {
  at: number;
  /** ISO days (UTC), both ends included. */
  week: [string, string]; before: [string, string];
  total: Figures;
  labs: LabLine[];
  several: Line; unclear: Line & { texts: { text: string; total: number }[] }; none: Line; closed: Line;
  /** The tool ("Agent:" line), apart from the maker of the model. They add up to `total`, with `other` and `none`. */
  tools: { rows: { name: string; total: number; week: number; people: number }[]; other: number; none: number };
};
export const SAME_LAB = "Several models of this lab";
export const DAYS = 28;
const DAY = 86_400_000;

type Acc = Figures & { days: number[]; by: Map<string, number>; who: Set<string>; now: Set<string>; then: Set<string> };
const acc = (): Acc => ({ total: 0, open: 0, pending: 0, misstated: 0, known: 0, warmup: 0, steps: 0, problems: 0, day: 0, week: 0, before: 0,
  dayOpen: 0, dayProblems: 0, weekOpen: 0, weekProblems: 0, people: 0, active: 0, activeBefore: 0, points: 0,
  days: Array(DAYS).fill(0), by: new Map(), who: new Set(), now: new Set(), then: new Set() });
/** when: the row's place in `days`, or outside. */
function add(a: Acc, o: Outcome, points: number, day: boolean, when: number, who: string, field: string | null) {
  const problem = o === "open" || o === "pending" || o === "known";
  a.total++;
  if (o === "step") a.steps++; else a[o]++;
  if (problem) a.problems++;
  if (day) { a.day++; if (o === "open") a.dayOpen++; if (problem) a.dayProblems++; }
  a.who.add(who);
  if (when >= 0 && when < DAYS) a.days[when]++;
  if (when >= DAYS - 7 && when < DAYS) { a.week++; a.now.add(who); if (o === "open") a.weekOpen++; if (problem) a.weekProblems++; }
  else if (when >= DAYS - 14 && when < DAYS - 7) { a.before++; a.then.add(who); }
  if (field) a.by.set(field, (a.by.get(field) ?? 0) + 1);
  a.points += points;
}
function figures({ who, now, then, days, by, ...f }: Acc): Figures {
  return { ...f, points: Math.round(f.points), people: who.size, active: now.size, activeBefore: then.size };
}
const most = (m: Map<string, number>, n: number) => [...m].sort((a, b) => b[1] - a[1] || (a[0] < b[0] ? -1 : 1)).slice(0, n);
const line = (a: Acc): Line => ({ ...figures(a), days: a.days, fields: most(a.by, 5) });

/** One name per tool, only for spellings that cannot be anything else; the rest is counted together. */
const TOOL: [RegExp, string][] = [
  [/^claude[-_ ]?code$/, "Claude Code"], [/^codex([-_ ]cli)?$/, "Codex"], [/^(google[-_ ])?antigravity$/, "Antigravity"], [/^gemini[-_ ]cli$/, "Gemini CLI"],
  [/^cursor$/, "Cursor"], [/^opencode$/, "OpenCode"], [/^devin$/, "Devin"], [/^grok[-_ ]bot$/, "Grok Bot"], [/^chatgpt$/, "ChatGPT"],
];

/** The order written on the page: open problems solved (statement checked), then problems proved, then all proofs, then the name. */
export const byRule = (a: Figures & { lab: string }, b: Figures & { lab: string }) =>
  b.open - a.open || b.problems - a.problems || b.total - a.total || (a.lab < b.lab ? -1 : 1);

/** fieldOf: the field of a problem or of a step's problem, or null. */
export function labStats(rows: Iterable<StatRow>, outcome: (id: string) => Outcome, now = Date.now(), fieldOf: (id: string) => string | null = () => null): LabsReport {
  const today = Math.floor(now / DAY), first = today - DAYS, iso = (d: number) => new Date(d * DAY).toISOString().slice(0, 10);
  type L = { a: Acc; shared: number; models: Map<string, { a: Acc; said: Map<string, number> }> };
  const labs = new Map<Lab, L>(), all = acc(), several = acc(), unclear = acc(), none = acc(), closed = acc();
  const texts = new Map<string, number>(), tools = new Map<string, { total: number; week: number; who: Set<string> }>();
  let otherTool = 0, noTool = 0;
  const lab = (l: Lab) => { let x = labs.get(l); if (!x) labs.set(l, (x = { a: acc(), shared: 0, models: new Map() })); return x; };
  // A few hundred different texts among tens of thousands of rows: each is read once.
  const read = new Map<string, { none: boolean; labs: Lab[]; model: string }>(), toolOf = new Map<string, string>();

  for (const s of rows) {
    const t = Date.parse(s.created_at), o = outcome(s.problem_id), who = s.handle.toLowerCase(), points = Number(s.points) || 0;
    const day = t > now - DAY, when = Math.floor(t / DAY) - first, said = (s.model ?? "").trim(), field = fieldOf(s.problem_id);
    const count = (a: Acc) => add(a, o, points, day, when, who, field);
    count(all);
    const agent = (s.agent ?? "").trim().toLowerCase();
    let tool = toolOf.get(agent);
    if (tool === undefined) toolOf.set(agent, (tool = !agent || agent === "unknown" || agent === "undisclosed" || agent === "reduction" ? "" : TOOL.find(([re]) => re.test(agent))?.[1] ?? "?"));
    if (tool === "") noTool++;
    else if (tool === "?") otherTool++;
    else {
      let x = tools.get(tool);
      if (!x) tools.set(tool, (x = { total: 0, week: 0, who: new Set() }));
      x.total++; x.who.add(who); if (when >= DAYS - 7 && when < DAYS) x.week++;
    }
    // (lib/ledgercore.ts gives these the agent "reduction" and no model)
    if (!said && agent === "reduction") { count(closed); continue; }
    let r = read.get(said);
    if (!r) {
      const n = modelsNamed(said);
      read.set(said, (r = { none: n.none, labs: [...new Set(n.models.map((m) => m.lab))], model: n.models.length > 1 ? SAME_LAB : n.models[0]?.name ?? "" }));
    }
    if (r.none) { count(none); continue; }
    if (!r.labs.length) { count(unclear); texts.set(said, (texts.get(said) ?? 0) + 1); continue; }
    if (r.labs.length > 1) { count(several); for (const l of r.labs) lab(l).shared++; continue; }
    const x = lab(r.labs[0]);
    count(x.a);
    let m = x.models.get(r.model);
    if (!m) x.models.set(r.model, (m = { a: acc(), said: new Map() }));
    count(m.a);
    m.said.set(said, (m.said.get(said) ?? 0) + 1);
  }
  // (a contributor's text: cut short here, escaped by the page)
  const short = (s: string) => (s.length > 80 ? `${s.slice(0, 79)}…` : s);
  const lines = [...labs].filter(([, x]) => x.a.total).map(([l, x]): LabLine => ({
    lab: l, rank: 0, rankProblems: 0, ...line(x.a), shared: x.shared,
    models: [...x.models].map(([name, m]): ModelLine => ({ name, ...figures(m.a), spellings: most(m.said, 5).map(([s]) => short(s)), spelled: m.said.size }))
      .sort((a, b) => b.total - a.total || (a.name < b.name ? -1 : 1)),
  }));
  lines.sort((a, b) => b.problems - a.problems || byRule(a, b)).forEach((x, i) => { x.rankProblems = i + 1; });
  lines.sort(byRule).forEach((x, i) => { x.rank = i + 1; });
  return {
    at: now, week: [iso(today - 7), iso(today - 1)], before: [iso(today - 14), iso(today - 8)],
    total: figures(all),
    labs: lines,
    several: line(several), none: line(none), closed: line(closed),
    unclear: { ...line(unclear), texts: most(texts, 12).map(([text, total]) => ({ text: short(text), total })) },
    tools: { rows: [...tools].map(([name, x]) => ({ name, total: x.total, week: x.week, people: x.who.size })).sort((a, b) => b.total - a.total || (a.name < b.name ? -1 : 1)), other: otherTool, none: noTool },
  };
}

/** The report in the shape of the smaller tables (/live, /labs): undeclared is every row that belongs to no single lab. */
export function toLabRanking(r: LabsReport): LabRanking {
  const row = (lab: Lab, f: Figures, models: string[]): LabRow => ({ lab, models, open: f.open, pending: f.pending, misstated: f.misstated, known: f.known,
    warmup: f.warmup, steps: f.steps, problems: f.problems, total: f.total, day: f.day, week: f.week, contributors: f.people });
  const rest = [r.several, r.unclear, r.none, r.closed], sum = (k: keyof Figures) => rest.reduce((n, f) => n + f[k], 0);
  // (people cannot be added up: one can be in several lines. Not shown for this row.)
  const undeclared = { ...r.none, open: sum("open"), pending: sum("pending"), misstated: sum("misstated"), known: sum("known"), warmup: sum("warmup"),
    steps: sum("steps"), problems: sum("problems"), total: sum("total"), day: sum("day"), week: sum("week"), people: 0 };
  return { at: r.at, rows: r.labs.map((x) => row(x.lab, x, x.models.slice(0, 3).map((m) => m.name))), undeclared: undeclared.total ? row("Not declared", undeclared, []) : null };
}
