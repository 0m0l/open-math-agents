/**
 * Why an open pull request or a site file is still waiting, and for how long: one plain line for each on the signed-in person's own
 * page (components/WorkView.tsx) and in its file (lib/workcore.ts exportOf). No I/O: the reads are lib/work.ts, the tests
 * tests/account-work.test.mjs.
 *
 * A time is a range worked out from what is measured (verdicts of the last hour, pull requests re-checked an hour, site files decided
 * an hour), never a date promised. With no number to divide by, the line says what it waits for.
 */
import type { PrList, PublishedPr, Submission } from "@/lib/submissions";
import type { SiteFile, SiteHour, SiteLine } from "@/lib/workcore";
import { REPO_URL } from "@/lib/site";

const HOUR = 60, DAY = 24 * HOUR, DAY_MS = 86_400_000, prUrl = (k: number) => `${REPO_URL}/pull/${k}`;

/** Text with links. */
export type Bit = string | { t: string; href: string };
/** Minutes from now. */
export type Range = { lo: number; hi: number };
/** why: the reason, with its links. time: when, in a few words. range: the same as numbers, when there are some. */
export type Say = { why: Bit[]; time: string; range: Range | null };
export const plain = (bits: Bit[]) => bits.map((b) => (typeof b === "string" ? b : b.t)).join("");

const two = (a: number, b: number, one: string, many: string) => (a === b ? `about ${a} ${a === 1 ? one : many}` : `about ${a} to ${b} ${many}`);
/** "about 2 to 3 days", "about 4 to 9 hours", "up to about 40 min": one unit, whole numbers, no more precision than the range has. */
export function spanText({ lo, hi }: Range): string {
  if (hi >= 2 * DAY) return lo < 0.75 * DAY ? `up to about ${Math.ceil(hi / DAY)} days` : two(Math.round(lo / DAY), Math.ceil(hi / DAY), "day", "days");
  if (hi >= 90) return lo < 45 ? `up to about ${Math.ceil(hi / HOUR)} hours` : two(Math.round(lo / HOUR), Math.ceil(hi / HOUR), "hour", "hours");
  const five = (m: number) => Math.max(5, Math.round(m / 5) * 5);
  return lo < 5 ? `up to about ${five(hi)} min` : two(five(lo), five(hi), "min", "min");
}
const cap = (s: string) => s.charAt(0).toUpperCase() + s.slice(1);
const n = (x: number) => x.toLocaleString("en-US");
const plus = (a: Range, b: Range): Range => ({ lo: a.lo + b.lo, hi: a.hi + b.hi });

// --- the re-checks: .github/batch-check-*, read from main by .github/batch_round.py ----------------------------------------
/** The rate the re-checks are planned to run at. Used only while they are stopped (0), and said to be the plan. */
export const PLANNED_ROUND = 120;
/** batch_round.py: a set-aside one is tried again a week after its last try; one place in 30 of each half-hour round is theirs. */
const WEEK_S = 7 * 86_400, RETRIES = 30, ROUND_MOST = 240;
export type Aside = { pr: number; memory: boolean; since: number; lines: number };
export type RoundFiles = { round: number; first: number[]; aside: Aside[] };
/** The four files as they are on main; throws when the first is not what it should be. */
export function roundFiles(round: string, first: string, large: string, heavy: string): RoundFiles {
  const m = /^\s*(\d{1,5})\s*(?:\r?\n|$)/.exec(round);
  if (!m) throw new Error("not a round file");
  const rows = (text: string) => text.split("\n").filter((l) => /^[1-9]\d*\s+[0-9a-f]{40}(\s|$)/.test(l)).map((l) => l.trim().split(/\s+/));
  const aside = new Map<number, Aside>();
  for (const [text, memory] of [[large, false], [heavy, true]] as const) for (const r of rows(text)) {
    aside.set(Number(r[0]), { pr: Number(r[0]), memory, since: Number(r[3]) || 0, lines: Number(r[4]) || 0 });
  }
  return { round: Number(m[1]), first: rows(first).map((r) => Number(r[0])), aside: [...aside.values()].sort((a, b) => a.since - b.since || a.pr - b.pr) };
}

/** Where a pull request's file goes: by its kind when the list has it, else by its name (X.R1 is a reduction). */
export function pathOf(p: { id: string; kind?: string | null; f?: string }): string {
  if (p.f && /^(proofs|statements|reductions)\/[^/]+\.lean$/.test(p.f)) return p.f;
  const dir = p.kind === "statement" ? "statements" : p.kind === "reduction" || (!p.kind && /\.R\d+$/.test(p.id)) ? "reductions" : "proofs";
  return `${dir}/${p.id}.lean`;
}
const idOf = (path: string) => path.replace(/^[a-z]+\//, "").replace(/\.lean$/, "");
/** The proofs that would make this file pointless: those of every problem or step above it (X.R1.H2.R3.H1: X.R1.H2 and X). */
export function above(id: string): string[] {
  const out: string[] = [];
  for (let s = id; ;) {
    const up = s.replace(/\.(?:H|R)\d+$/, "");
    if (up === s) return out;
    s = up;
    if (!/\.R\d+$/.test(s)) out.push(`proofs/${s}.lean`);
  }
}
/** The reduction a step belongs to; null for anything else. */
export const reductionOf = (path: string) => (/^proofs\/.+\.R\d+\.H\d+\.lean$/.test(path) ? `reductions/${idOf(path).replace(/\.H\d+$/, "")}.lean` : null);

/**
 * What everyone shares. order: the pull requests to be re-checked that the list describes, in the order of the rounds; unseen: for each,
 * how many open ones the list only counts by number (titled otherwise than by a problem id, such as [batch]) come before it, null when
 * the list has no such numbers. aside: every one set aside, listed or not. passed: those whose version the merger already took
 * (or whose check passed) and that are neither merged nor refused: the rounds leave them alone.
 */
export type Recheck = { round: number; order: number[]; unseen: number[] | null; aside: Aside[]; passed: number[] };
/** batch_round.py's order: the listed ones as listed, then every open one with no answer, by number. Not in it: those checking, answered, set
 * aside or already taken by the merger, and those whose file is on main (GitHub finds them in conflict, so no round takes them). */
export function recheckOf(list: Pick<PrList, "prs" | "open">, files: RoundFiles, passed: ReadonlySet<number>, onMain: ReadonlySet<string>): Recheck {
  const aside = new Set(files.aside.map((a) => a.pr)), first = new Map(files.first.map((pr, i) => [pr, i]));
  const known = new Map(list.prs.map((p) => [p.pr, p])), at = (pr: number) => first.get(pr) ?? Infinity;
  const sort = (v: number[]) => v.sort((a, b) => (at(a) === at(b) ? a - b : at(a) - at(b)));
  const order = sort([...known.values()].filter((p) => !p.st && !aside.has(p.pr) && !passed.has(p.pr) && !onMain.has(pathOf(p))).map((p) => p.pr));
  const others = list.open && sort(list.open.filter((pr) => !known.has(pr) && !aside.has(pr) && !passed.has(pr)));
  let k = 0;
  const before = (a: number, b: number) => (at(a) === at(b) ? a < b : at(a) < at(b));
  return {
    round: files.round, order, aside: files.aside, passed: [...passed].filter((pr) => known.has(pr) && !known.get(pr)!.st),
    unseen: others ? order.map((pr) => { while (k < others.length && before(others[k], pr)) k++; return k; }) : null,
  };
}
/**
 * How many are really checked before one, from what the list knows. On 23 Dec (49,175 open pull requests, those GitHub could merge and the
 * merger had not answered): from 0.65 of the known ones plus a fifth of the unseen, to all of the known plus 0.6 of the unseen.
 */
export const aheadOf = (known: number, unseen: number): Range => ({ lo: 0.65 * known + 0.2 * unseen, hi: known + 0.6 * unseen });
/** Two figures: 5,480 is "5,500". */
const rough = (x: number) => n(Number(Math.round(x).toPrecision(2)));
export const aheadText = ({ lo, hi }: Range) => (hi < 1 ? "It is the next one" : rough(lo) === rough(hi) || lo < 5 ? `Up to about ${rough(hi)} are checked before it` : `About ${rough(lo)} to ${rough(hi)} are checked before it`);

// --- one person's facts ---------------------------------------------------------------------------------------------------------
/** onMain: of the paths asked, those on main. sure: the copy of main is whole and recent, so a path it lacks is not there. receipts: files
 * still waiting in the site's queue, by path, first received first. */
export type Facts = { onMain: string[]; sure: boolean; receipts: { path: string; seq: number; at: string; own: boolean }[] };

export type WaitCtx = {
  now: number;
  list: PrList | null;
  /** The list is under 30 minutes old. */
  fresh: boolean;
  recheck: Recheck | null;
  facts: { onMain: ReadonlySet<string>; sure: boolean; receipts: ReadonlyMap<string, Facts["receipts"]> } | null;
  line: SiteLine | null;
  hours: SiteHour[] | null;
  /** The statement of this problem is flagged in review: its proofs are held. */
  flagged: (id: string) => boolean;
};
export const factsOf = (f: Facts): NonNullable<WaitCtx["facts"]> => {
  const receipts = new Map<string, Facts["receipts"]>();
  for (const r of f.receipts) receipts.set(r.path, [...(receipts.get(r.path) ?? []), r]);
  return { onMain: new Set(f.onMain), sure: f.sure, receipts };
};

type Index = { byPr: Map<number, PublishedPr>; byPath: Map<string, PublishedPr[]>; line: Map<number, number> };
const indexes = new WeakMap<PrList, Index>();
function indexOf(list: PrList): Index {
  let x = indexes.get(list);
  if (x) return x;
  x = { byPr: new Map(list.prs.map((p) => [p.pr, p])), byPath: new Map(), line: new Map() };
  for (const p of x.byPr.values()) if (p.st !== "rejected") {
    const k = pathOf(p).toLowerCase(), same = x.byPath.get(k);
    if (same) same.push(p); else x.byPath.set(k, [p]);
  }
  [...x.byPr.values()].filter((p) => p.st === "verdict").sort((a, b) => a.since.localeCompare(b.since) || a.pr - b.pr).forEach((p, i) => x!.line.set(p.pr, i + 1));
  indexes.set(list, x);
  return x;
}

// --- how long --------------------------------------------------------------------------------------------------------------------
/** lib/workcore.ts RANGE_LO and RANGE_HI, measured on 22 Dec: the merger's line from half to three times place / verdicts of the last hour. */
const LINE_LO = 0.5, LINE_HI = 3;
function lineRange(c: WaitCtx, place: number): Range | null {
  const per = c.list?.queue.perHour;
  if (!per || !Number.isFinite(per)) return null;
  const mid = (place / per) * HOUR;
  // Fewer than 6 verdicts in that hour, or a list over 30 minutes old: the pace is hardly known, so the far end goes further.
  const far = per < 6 || !c.fresh ? 2 : 1;
  return { lo: mid * LINE_LO, hi: Math.max(5, mid * LINE_HI * far) };
}
/** From its check to its verdict: behind everyone in line now. */
const afterCheck = (c: WaitCtx): Range | null => lineRange(c, (c.list ? indexOf(c.list).line.size : 0) + 1);

/** The re-check of one with `ahead` before it: a round every half hour takes its share. GitHub starts some rounds late or not at all, and some
 * checks have to be run twice, hence half as long again at the far end, and never under a day. */
function roundRange(perHour: number, ahead: Range): Range {
  const per = Math.min(2 * ROUND_MOST, perHour);
  return { lo: (ahead.lo / per) * HOUR * 0.8, hi: Math.max(DAY, (ahead.hi / per) * HOUR * 1.5 + 2 * HOUR) };
}
type When = { range: Range | null; time: string };
/** No round takes a pull request that GitHub cannot merge, and no list the site has tells which: every re-check's time says it. */
const CLEAN = "if GitHub shows no conflict on it";
/** A range that begins when the re-checks run: at their rate now or, while they are stopped, at the planned one. */
function byRound(c: WaitCtx, ahead: Range): When {
  const r = c.recheck!;
  if (r.round > 0) { const range = roundRange(r.round, ahead); return { range, time: `${cap(spanText(range))}, ${CLEAN}` }; }
  return { range: null, time: `Re-checks are paused. Once they run again: ${spanText(roundRange(PLANNED_ROUND, ahead))}, ${CLEAN}` };
}
/** A pull request open far longer than the wait worked out for it: that wait is not true for this one, so it gets none. */
function late(c: WaitCtx, p: PublishedPr, r: Range | null): string | null {
  const open = (Date.parse(c.list!.at) - Date.parse(p.since)) / 60_000;
  return r && open > Math.max(6 * HOUR, 4 * r.hi) ? `Late: open for ${open >= 2 * DAY ? `${Math.floor(open / DAY)} days` : `${Math.floor(open / HOUR)} hours`}, so no time is given` : null;
}
/** Whole days: "30 Dec". */
const day = (ms: number) => new Date(ms).toLocaleDateString("en-GB", { day: "numeric", month: "short", timeZone: "UTC" });
function asideTime(c: WaitCtx, a: Aside, rank: number): When {
  const due = (a.since + WEEK_S) * 1000, from = Math.max(due, c.now), rate = c.recheck!.round || PLANNED_ROUND;
  const perRound = Math.max(1, Math.floor(Math.min(ROUND_MOST, rate / 2) / RETRIES));
  const hi = from + ((rank / (2 * perRound)) * HOUR + DAY) * 60_000; // (and a day, for rounds that start late)
  const span = day(from) === day(hi) ? `about ${day(from)}` : `about ${day(from)} to ${day(hi)}`;
  if (!c.recheck!.round) return { range: null, time: due > c.now ? `Not before ${day(due)}, and re-checks are paused now` : "When re-checks run again: they are paused now" };
  return { range: { lo: (from - c.now) / 60_000, hi: (hi - c.now) / 60_000 }, time: `Next try ${span}, ${CLEAN}` };
}

const median = (v: number[]) => { const s = [...v].sort((a, b) => a - b); return s.length ? s[s.length >> 1] : 0; };
/**
 * A file sent through the site. The order is loose: in 12 past queues (11 to 22 Dec) the oldest tenth waited little less than the
 * middle, the newest about 1.5 times as long. So a file counts for half the queue plus half its place. The near end: the mean of files
 * decided an hour in the last 24 (it holds bursts of duplicates refused together), half of it off; the far end: three times their median
 * (in those queues, nine new files in ten were decided within about 18 days).
 */
export function siteRange(line: SiteLine | null, hours: SiteHour[] | null, place: number): Range | null {
  if (!line?.total || !hours?.length) return null;
  const per = hours.map((h) => h.landed + h.rejected), mean = per.reduce((a, b) => a + b, 0) / per.length;
  if (mean < 1) return null;
  const ahead = (line.total + place) / 2;
  return { lo: (ahead / mean) * HOUR * 0.5, hi: (ahead / Math.max(median(per), mean / 5)) * HOUR * 3 };
}

/** When an open pull request (anyone's) should be decided, as far as the lists tell; null when they do not. */
function rangeOf(c: WaitCtx, p: PublishedPr): When | null {
  if (p.st === "verdict") {
    const range = lineRange(c, indexOf(c.list!).line.get(p.pr) ?? 1), slow = late(c, p, range);
    return slow ? { range: null, time: slow } : range && { range, time: cap(spanText(range)) };
  }
  if (p.st === "checking") {
    const then = afterCheck(c), range = then && plus({ lo: 1, hi: HOUR }, then), slow = late(c, p, range);
    return slow ? { range: null, time: slow } : range && { range, time: cap(spanText(range)) };
  }
  if (p.st || !c.recheck || c.recheck.passed.includes(p.pr)) return null;
  const k = c.recheck.aside.findIndex((a) => a.pr === p.pr);
  if (k >= 0) return asideTime(c, c.recheck.aside[k], k + 1);
  const ahead = aheadIn(c.recheck, p.pr);
  return ahead && byRound(c, ahead);
}
function aheadIn(r: Recheck, pr: number): Range | null {
  const at = r.order.indexOf(pr);
  return at < 0 || !r.unseen ? null : aheadOf(at, r.unseen[at]);
}

// --- why --------------------------------------------------------------------------------------------------------------------------
const pr = (k: number): Bit => ({ t: `PR #${k}`, href: prUrl(k) });
const page = (path: string, t: string): Bit => ({ t, href: `/p/${encodeURIComponent(idOf(path))}` });
const after = (c: WaitCtx, k: number): When => {
  const p = c.list && indexOf(c.list).byPr.get(k), when = p && p.st !== "rejected" ? rangeOf(c, p) : null;
  if (!when) return { range: null, time: `After PR #${k}: no date is known` };
  return { range: when.range, time: `After PR #${k}: ${when.time.charAt(0).toLowerCase()}${when.time.slice(1)}` };
};
const NOTHING = "Nothing for you to do.";

/** Never an advice to close: someone who filed first can still be credited (content/compensation/, tools/close_rejected.py). */
export const KEEP_OPEN = "If yours was opened before that one was merged, leave it open.";
/** Someone's file is on main where this one would go, or its problem is proved: the line, or null. */
export function provedSay(c: WaitCtx, p: PublishedPr): Say | null {
  const path = pathOf(p), main = c.facts?.onMain;
  if (!main) return null;
  if (main.has(path)) {
    if (!path.startsWith("proofs/")) return { why: [`A ${path.startsWith("statements/") ? "statement" : "reduction"} with this name is `, page(path, "already on main"), `, and a second one is not taken. ${KEEP_OPEN}`], time: "No merge is expected", range: null };
    return { why: ["A proof of this is ", page(path, "already on main"), `. Yours can replace it only if it is at least 5% shorter. ${KEEP_OPEN}`], time: "No merge is expected, unless yours is shorter", range: null };
  }
  const up = above(p.id).find((x) => main.has(x));
  return up ? { why: [page(up, idOf(up)), ` is proved on main, so this part of it adds nothing any more. ${KEEP_OPEN}`], time: "No merge is expected", range: null } : null;
}

/** The line of an open pull request that is not rejected. s: as lib/submissions.ts tells it. */
export function saysPr(s: Submission, c: WaitCtx): Say {
  const x = c.list && indexOf(c.list), p = x?.byPr.get(s.pr ?? 0) ?? { pr: s.pr ?? 0, id: s.id, by: "", since: s.at };
  if (!c.list || !x) return { why: ["The queue list could not be read just now."], time: "Reload in a few minutes", range: null };
  const path = pathOf(p), root = p.id.split(/\.R\d+(?:\.|$)/)[0];

  // Its turn, or its check, is now: nothing else matters.
  if (s.state === "verdict" && !s.blocker) {
    const place = x.line.get(p.pr) ?? s.place ?? 1;
    return { why: [`Its check is done. The merger takes it in turn: about #${n(place)} of ${n(x.line.size || place)}.`], ...(rangeOf(c, { ...p, st: "verdict" }) ?? { range: null, time: "No verdict was given in the last hour: it keeps its place until the merger goes on" }) };
  }
  const proved = s.state === "checking" ? null : provedSay(c, p);
  if (proved) return proved;
  if (c.flagged(root) && path.startsWith("proofs/") && root === p.id) {
    return { why: ["The statement of ", page(path, root), " is flagged: it may not say what the problem means. Its proofs are held until the statement is corrected or cleared."], time: "When that review ends: no date is set", range: null };
  }
  if (s.blocker) {
    const parent = Number(/\bPR #(\d+)/.exec(s.blocker)?.[1]) || 0, what = /^Blocked: (reduction|step|Lean statement) PR/.exec(s.blocker)?.[1] ?? "file";
    if (parent) return { why: [`It needs the ${what} of `, pr(parent), " on main first. Then it is checked."], ...after(c, parent) };
    return { why: ["The statement or reduction it needs is not on main, and no open pull request brings it. It has to be sent first."], time: "When that file is on main", range: null };
  }
  const needs = reductionOf(path);
  if (needs && c.facts?.sure && !c.facts.onMain.has(needs)) {
    const by = c.facts.receipts.get(needs)?.[0];
    return by
      ? { why: ["It needs ", { t: idOf(needs), href: `/r/${by.seq}` }, " on main first: that file is waiting in the site's queue."], ...siteTime(c, by.seq, "After it: ") }
      : { why: [`It needs ${needs} on main first, and nobody has sent that file yet, or it was refused.`], time: "When that file is on main", range: null };
  }
  if (s.state === "review") return { why: ["It is marked for a person to read before it can be merged."], time: "When someone has read it: no date is set", range: null };
  if (s.state === "checking") return { why: ["Lean is checking it now. The merger then takes it in turn."], ...(rangeOf(c, { ...p, st: "checking" }) ?? { range: null, time: "Its check is running" }) };

  const older = x.byPath.get(path.toLowerCase())?.filter((o) => o.pr < p.pr).sort((a, b) => a.pr - b.pr)[0];
  if (older) {
    // (a bare title does not tell a proof from a statement)
    const same = older.kind && p.kind;
    return { why: [pr(older.pr), ` ${same ? "has the same file" : "is for the same problem"} and was opened first, so it is decided first.${path.startsWith("proofs/") ? ` If ${same ? "it" : "the same file"} is merged, yours is taken only if it is at least 5% shorter.` : ""}`], ...after(c, older.pr) };
  }
  const receipt = c.facts?.receipts.get(path)?.find((r) => r.at < p.since);
  if (receipt) return { why: ["The same file was ", { t: `sent${receipt.own ? " by you" : ""} through the site`, href: `/r/${receipt.seq}` }, " before this pull request was opened, so that one is decided first."], ...siteTime(c, receipt.seq, "After it: ") };
  if (!c.recheck) return { why: ["The list has no result for it."], time: "Whether and when it is checked again could not be read just now: reload in a few minutes", range: null };
  if (c.recheck.passed.includes(p.pr)) {
    return { why: ["The merger already took this version, and neither merged nor refused it. Its last comment on ", pr(p.pr), " says what is missing, if it left one."], time: "No date is known", range: null };
  }
  const k = c.recheck.aside.findIndex((a) => a.pr === p.pr);
  if (k >= 0) {
    const a = c.recheck.aside[k];
    return { why: [`Set aside: ${a.memory ? "its check ran out of memory" : `its file${a.lines ? ` (${n(a.lines)} lines)` : ""} is too long for the memory of our machines`}. That says nothing about your proof. It is tried again alone, once a week.`], ...asideTime(c, a, k + 1) };
  }
  const ahead = aheadIn(c.recheck, p.pr), when = ahead && byRound(c, ahead), none = "No date is known";
  // A bare title can be a statement: the one of this name being on main then ends it, and nothing here tells.
  const bare = !p.kind && !/\.[RH]\d+$/.test(p.id) && c.facts?.onMain.has(`statements/${p.id}.lean`) ? " If it adds the statement, that is on main already and no second one is taken." : "";
  if (Date.parse(c.list.at) - Date.parse(p.since) < 3 * 3600_000) {
    return { why: [`Just opened: no word of its check yet. If GitHub does not start it, we run it in turn.${bare}`], range: null, time: when ? `When its check ends. If we have to run it: ${when.time.charAt(0).toLowerCase()}${when.time.slice(1)}` : "When its check ends" };
  }
  return {
    why: [`The list has no result for it. Most often its check never started, or ended on our side with no answer: it is then run again in turn.${ahead ? ` ${aheadText(ahead)}.` : ""} With a conflict on GitHub it is not checked: update it from main.${bare}`],
    ...(when ?? { range: null, time: none }),
  };
}

// --- files sent through the site ---------------------------------------------------------------------------------------------------
/** Files per block of receipt numbers in SiteLine (lib/workcore.ts SITE_BUCKET, sitePlace). */
const BLOCK = 500;
function placeIn(line: SiteLine | null, seq: number): number {
  let before = 0;
  for (const [b, k] of line?.buckets ?? []) if (b < Math.floor(seq / BLOCK)) before += k; else if (b === Math.floor(seq / BLOCK)) before += Math.round((k * (seq % BLOCK)) / BLOCK);
  return before + 1;
}
function siteTime(c: WaitCtx, seq: number, head = "") {
  const range = siteRange(c.line, c.hours, placeIn(c.line, seq));
  const text = range ? spanText(range) : "the pace could not be read just now";
  return { range, time: head ? head + text : cap(text) };
}
const FROM_ORDER = /^an (?:earlier )?open (?:batch|pull request) from another author\b.*?\(?#(\d+)\)?/;
const NEEDS = /\b((?:statements|reductions|proofs)\/[A-Za-z0-9_.'-]+?)(?:\.lean)?(?=[\s,;)]|$)/;
/** The line of a file sent through the site and not decided. */
export function saysFile(f: SiteFile, c: WaitCtx): Say {
  const r = (f.reason ?? "").trim(), lane = r.replace(/^accept lane: /, "");
  if (f.busy) return { why: ["A checking server has it now."], time: "Up to about 1 hour, or it goes back in line", range: { lo: 1, hi: HOUR } };
  if (/flagged in review/.test(r)) return { why: ["The statement of ", page(f.path, idOf(f.path)), " is flagged: it may not say what the problem means. Its proofs are held until the statement is corrected or cleared."], time: "When that review ends: no date is set", range: null };
  const own = siteTime(c, f.seq), first = FROM_ORDER.exec(r);
  if (first) {
    const k = Number(first[1]), when = after(c, k);
    return { why: [pr(k), " has the same file or problem and was opened first, so it is decided first."], ...when };
  }
  if (/^its |needs its reduction merged first/.test(lane.replace(/^rejected: lint: a step /, ""))) {
    const need = NEEDS.exec(lane)?.[1], by = need && c.list ? indexOf(c.list).byPath.get(`${need}.lean`.toLowerCase())?.[0] : null;
    return { range: null, time: "When that file is on main, then in its turn: no date is known", why: need ? [`It needs ${need} on main first`, ...(by ? [" (", pr(by.pr), ")"] : []), ". It is tried again once that is there."] : ["It needs another file on main first. It is tried again once that is there."] };
  }
  if (/^shadow: /.test(lane)) return { why: ["Our checking server accepted it. It still waits for its last check and the merge."], ...own };
  if (/^rejected: /.test(lane)) return { why: [`A first check refused it (${lane.slice(10, 170).replace(/[\s.]+$/, "")}). A second one gives the answer.`], ...own };
  if (/not checked|tried again|could not be read|server's doing|\bfault\b/i.test(r)) return { why: [`Its last try ended on our side with no answer. It is tried again. ${NOTHING}`], ...own };
  return { why: [r ? `Back in line: ${r.slice(0, 200)}` : "In line for its check, then its merge."], ...own };
}
