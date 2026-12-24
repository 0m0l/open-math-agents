/**
 * What /live/labs shows (components/LabsRanking.tsx), cut from the figures of lib/labstats.ts, and its arithmetic. Nothing here
 * counts a proof. Client-safe: types only from the site. Tests: tests/labsview.test.mjs.
 */
import type { Figures, LabsReport } from "@/lib/labstats";

/** The four choices above the ranking. week: all proofs of the last 7 full days. */
export const VIEWS = ["open", "problems", "proofs", "week"] as const;
export type View = (typeof VIEWS)[number];
export const readView = (v: unknown): View => VIEWS.find((x) => x === v) ?? "open";

export type Line = {
  /** "none": no model declared. "other": several labs, unknown names, problems closed by their steps. Both without a rank. */
  kind: "lab" | "none" | "other";
  name: string;
  open: number; problems: number; proofs: number; week: number;
  before: number; day: number; people: number;
  pending: number; known: number; steps: number; rest: number;
  /** Proofs of open problems whose statement has been checked (right or mis-stated), and all of them. */
  checked: number; sent: number;
  /** [name, proofs], most first; `more`: how many models are left out. */
  models: [string, number][]; more: number;
  fields: [string, number][];
  /** Proofs of each full UTC day, oldest first. */
  days: number[];
};
export type LabsView = { at: number; from: string; to: string; week: [string, string]; labs: Line[]; tools: [string, number][] };
export const ROWS = 8;
const MODELS = 5;
const DAY = 86_400_000;

const line = (kind: Line["kind"], name: string, f: Figures & { days: number[]; fields?: [string, number][] }): Line => ({
  kind, name, open: f.open, problems: f.problems, proofs: f.total, week: f.week, before: f.before, day: f.day, people: f.people,
  pending: f.pending, known: f.known, steps: f.steps, rest: f.misstated + f.warmup, checked: f.open + f.misstated, sent: f.open + f.misstated + f.pending, models: [], more: 0, fields: f.fields ?? [], days: f.days,
});

/** The page's own small copy: every lab, then the two lines without a rank. The lines add up to the report's total. */
export function labsView(r: LabsReport): LabsView {
  const labs = r.labs.map((l) => ({ ...line("lab", l.lab, l), models: l.models.slice(0, MODELS).map((m): [string, number] => [m.name, m.total]), more: Math.max(0, l.models.length - MODELS) }));
  const parts = [["Models of several labs", r.several], ["Name not recognised", r.unclear], ["Closed by the proofs of all their steps", r.closed]] as const;
  const sum = (k: "open" | "problems" | "total" | "week" | "before" | "day" | "pending" | "known" | "steps" | "misstated" | "warmup") => parts.reduce((n, [, f]) => n + f[k], 0);
  const other: Line = { kind: "other", name: "", open: sum("open"), problems: sum("problems"), proofs: sum("total"), week: sum("week"), before: sum("before"), day: sum("day"),
    people: 0, pending: sum("pending"), known: sum("known"), steps: sum("steps"), rest: sum("misstated") + sum("warmup"), checked: sum("open") + sum("misstated"), sent: sum("open") + sum("misstated") + sum("pending"),
    models: parts.map(([name, f]): [string, number] => [name, f.total]), more: 0, fields: [],
    days: r.none.days.map((_, i) => parts.reduce((n, [, f]) => n + f.days[i], 0)) };
  const days = r.none.days.length, to = Date.parse(r.week[1]);
  return { at: r.at, from: new Date(to - (days - 1) * DAY).toISOString().slice(0, 10), to: r.week[1], week: r.week,
    labs: [...labs, line("none", "", r.none), other], tools: r.tools.rows.map((t): [string, number] => [t.name, t.total]) };
}

/** "2026-12-24 19:02" (UTC) once the figures are late (they are made about every 10 minutes), else null. */
export const lateSince = (at: number, now = Date.now()) => (now - at < 1_800_000 ? null : new Date(at).toISOString().slice(0, 16).replace("T", " "));
/** How far the checking of the statements has got, in all: "28%". */
export const checkedOf = (labs: Line[]) => share(labs.reduce((n, l) => n + l.checked, 0), labs.reduce((n, l) => n + l.sent, 0));
export const totalOf = (v: LabsView, by: View) => v.labs.reduce((n, l) => n + l[by], 0);
/** The rule written on the page: the most of what is chosen, then problems proved, then all proofs, then the alphabet. */
export const inOrder = (v: LabsView, by: View) => v.labs.filter((l) => l.kind === "lab")
  .sort((a, b) => b[by] - a[by] || b.problems - a.problems || b.proofs - a.proofs || (a.name < b.name ? -1 : 1));

/** "50%", "4.3%", "<1%": never 0% for something, never 100% for less than all. */
export function share(n: number, of: number): string {
  if (!of || !n) return "0%";
  const p = (100 * n) / of;
  return p < 1 ? "<1%" : p < 9.95 ? `${p.toFixed(1).replace(/\.0$/, "")}%` : `${n < of ? Math.min(99, Math.round(p)) : 100}%`;
}
/** The last 7 full days against the 7 before, in whole %; null where the numbers are too small to say. */
export const change = (l: Line) => (l.before >= 30 ? Math.round((100 * (l.week - l.before)) / l.before) : null);
/** The models that made at least a twentieth of a lab's proofs and have a full name, at most n, for the line under it. */
export const mainModels = (l: Line, n = 2) => (l.kind === "lab" ? l.models.filter(([m, c]) => c * 20 >= l.proofs && !m.includes("(") && !m.startsWith("Several ")).map(([m]) => m).slice(0, n) : []);
