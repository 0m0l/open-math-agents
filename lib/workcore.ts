/**
 * The rules behind a signed-in person's own page (app/account/work): no I/O, so tests run them alone
 * (tests/account-work.test.mjs). The reads are lib/work.ts, the page components/WorkView.tsx.
 */
import type { Submission } from "@/lib/submissions";
import type { Work } from "@/lib/work";
import type { StoredIdentity } from "@/lib/authcore";
import { recentQueue } from "@/lib/queueplace";
import { above, factsOf, KEEP_OPEN, pathOf, plain, provedSay, reductionOf, saysFile, saysPr, spanText, type Say, type WaitCtx } from "@/lib/waitcore";
import { SITE } from "@/lib/site";
import { fieldWorkId } from "@/lib/otherprs-core";

// --- whose data ---------------------------------------------------------------------------------------------------------
export const GITHUB_FRESH_MS = 24 * 3600_000;
/**
 * Whether GitHub itself said within the last 24 hours that this account holds its handle. Everything here is kept by
 * handle, and a handle can change hands on GitHub (a rename frees it): an older answer is not enough to show what only its
 * holder should see. Older, the Worker asks GitHub again by itself (lib/work.ts confirmName). verified_at: supabase/migrations/042_account_work.sql.
 */
export function githubFresh(ids: readonly (StoredIdentity & { verified_at?: string | null })[], now = Date.now()): boolean {
  const t = Date.parse(ids.find((i) => i.provider === "github" && i.handle)?.verified_at ?? "");
  return Number.isFinite(t) && now - t < GITHUB_FRESH_MS && t - now < 5 * 60_000;
}

// --- the wait ----------------------------------------------------------------------------------------------------------
/**
 * How far the wait shown for a pull request can be from what happens, measured on 22 Dec 2026.
 *  - The order holds: in five published or saved lines, those that left were the oldest, almost without exception.
 *  - The pace does not. Real wait / (place / pace at which the line had moved), over 1,956 merges: 9 in 10 between 0.47 and 1.48.
 *  - And the pace the list gives counts every verdict, also of pull requests that never stood in this line (failed ones are
 *    taken first). Followed live
 *    from 22:40 to 23:29 UTC, 219 of the 751 in line left: the real wait was about 1.9 times place / verdicts of the last hour,
 *    and 9 in 10 between 0.9 and 2.8.
 * Hence RANGE_LO and RANGE_HI around place / verdicts of the last hour. With under MIN_PER_HOUR verdicts in that hour, or a list over
 * 30 minutes old, the pace is hardly known: the far end is then twice as far (owner, 23 Dec: a wide range rather than no time).
 */
export const RANGE_LO = 0.5, RANGE_HI = 3, MIN_PER_HOUR = 6;

/** The wait, in minutes from when the list was made, until its turn (merge, rejection or hold) of the pull request at `place` (1-based);
 * fresh: the list is under 30 minutes old. Null: no place, or not one verdict in that hour. */
export type Wait = { lo: number; hi: number; perHour: number } | null;
export function waitOf(place: number | undefined, perHour: number | null | undefined, fresh: boolean): Wait {
  if (!place || place < 1 || !perHour || !Number.isFinite(perHour)) return null;
  const mid = (place / perHour) * 60, far = fresh && perHour >= MIN_PER_HOUR ? 1 : 2;
  return { lo: Math.max(1, Math.round(mid * RANGE_LO)), hi: Math.max(5, Math.round(mid * RANGE_HI * far)), perHour };
}

/** "14:05 UTC", from an ISO time. */
export const clock = (iso: string) => `${new Date(iso).toISOString().slice(11, 16)} UTC`;
/** listed: when the list was made; the wait runs from then, not from now (it can be 30 minutes old). */
export function waitText(w: Wait, listed: string, now: number): string {
  if (!w) return "No verdict was given in the last hour: it keeps its place until the merger goes on";
  if (now > Date.parse(listed) + w.hi * 60_000) return `Verdict expected by now, from the list of ${clock(listed)}`;
  return `Verdict ${spanText(w)} after ${clock(listed)}`;
}

// --- what is waiting ---------------------------------------------------------------------------------------------------
export const GROUPS = {
  turn: { label: "In line for a verdict", about: "The check is done. The merger takes them roughly oldest first (failed ones go earlier) and merges or rejects each one." },
  check: { label: "Waiting for a check", about: "Lean has not finished with these yet. A pass puts them in line for a verdict." },
  review: { label: "Waiting for a person", about: "Marked for a manual review." },
  blocked: { label: "Blocked by another pull request", about: "These cannot merge before the one they depend on." },
  held: { label: "Waiting for its check or its turn", about: "Not in line for a verdict yet. Each line says why, then about how long." },
  proved: { label: "Already proved meanwhile", about: "Someone's file was merged first. Each line says what that means for yours." },
  fix: { label: "Rejected, still open", about: "Push a fix to the same pull request." },
  close: { label: "Rejected, nothing to fix", about: `A file merged first settles these. Only a clearly shorter proof can still replace the one on main. ${KEEP_OPEN}` },
} as const;
export type Group = keyof typeof GROUPS;
export const GROUP_KEYS = Object.keys(GROUPS) as Group[];

export type Waiting = { group: Group; s: Submission; wait: Wait; say: Say };

/** The group of an open pull request, or null for one that is not waiting (merged, closed, sent without a number). */
export function groupOf(s: Submission): Group | null {
  if (!s.pr) return null;
  if (s.state === "rejected") return isFinal(s.reason) ? "close" : "fix";
  if (s.state !== "queued" && s.state !== "checking" && s.state !== "verdict" && s.state !== "review" && s.state !== "sent") return null;
  if (s.blocker) return "blocked";
  if (s.state === "verdict") return "turn";
  if (s.state === "review") return "review";
  return s.state === "sent" ? "held" : "check";
}

/** What the lines are made from (lib/waitcore.ts), out of what was read for the page. A part that is missing leaves its lines without a time, never without a reason. */
export function waitCtx(w: Work, flagged: (id: string) => boolean = () => false): WaitCtx {
  const list = w.list.ok ? w.list.value : null;
  return {
    now: w.at, list, fresh: !!list && recentQueue(list, w.at), recheck: w.recheck.ok ? w.recheck.value : null, facts: w.facts.ok ? factsOf(w.facts.value) : null,
    line: w.line.ok ? w.line.value : null, hours: w.hours.ok ? w.hours.value : null, flagged,
  };
}

/** A refusal: the list often has no reason for it, and then the comment on the pull request does. */
const fixSay = (s: Submission): Say => (s.reason ? { why: [], time: "Waiting for you: push a fix", range: null }
  : { why: ["Refused. The merger's comment on ", { t: `PR #${s.pr}`, href: s.url ?? "" }, " says why."], time: "Waiting for you, if that is something to fix", range: null });

/** What the page and the file say of the pull requests they cannot show. */
export const UNLISTED = "Only pull requests whose title is a problem id are listed. Others, such as [batch] ones, are not shown here even when they are open.";

/** Open pull requests with their group, wait and line: first in line first, the others newest first. Only those the published list still has. */
export function waitingOf(items: Submission[], c: WaitCtx): Waiting[] {
  const out: Waiting[] = [], open = new Map(c.list?.prs.map((p) => [p.pr, p]));
  for (const s of items) {
    const p = s.pr ? open.get(s.pr) : undefined;
    let group = p ? groupOf(s) : null;
    if (!p || !group) continue;
    // The merger often keeps no reason for a rejection; a file already on main is one.
    const proved = group === "held" || group === "check" && s.state !== "checking" || group === "blocked" || group === "fix" && !s.reason ? provedSay(c, p) : null;
    if (proved) group = group === "fix" ? "close" : "proved";
    const say: Say = proved ?? (group === "fix" ? fixSay(s) : group === "close" ? { why: [], time: "No merge is expected", range: null } : saysPr(s, c));
    out.push({ group, s, wait: group === "turn" && say.range ? waitOf(s.place, c.list?.queue.perHour, c.fresh) : null, say });
  }
  const at = (w: Waiting) => w.s.place ?? Infinity;
  return out.sort((a, b) => GROUP_KEYS.indexOf(a.group) - GROUP_KEYS.indexOf(b.group) || (at(a) === at(b) ? 0 : at(a) - at(b)) || b.s.at.localeCompare(a.s.at));
}

/** The paths to look up for a person's own open pull requests: `main`, on main or not; `site`, waiting in the site's queue or not. */
export function factPaths(prs: { id: string; kind?: string | null; f?: string; st?: string }[]) {
  const main = new Set<string>(), site = new Set<string>();
  for (const p of prs) {
    const path = pathOf(p), needs = reductionOf(path);
    if (p.st === "verdict" || p.st === "checking") continue;
    main.add(path);
    if (!p.kind && path.startsWith("proofs/") && !/\.H\d+$/.test(p.id)) main.add(`statements/${p.id}.lean`);
    if (p.st === "rejected") continue;
    for (const x of above(p.id)) main.add(x);
    if (needs) { main.add(needs); site.add(needs); }
    site.add(path);
  }
  return { main: [...main].slice(0, 15_000), site: [...site].slice(0, 5_000) };
}

// --- files sent through the site ---------------------------------------------------------------------------------------
export const SITE_BUCKET = 500;
/** Files waiting per block of SITE_BUCKET receipt numbers, as [block, count]. */
export type SiteLine = { buckets: [number, number][]; total: number };
/** busy: a checking server has it now. */
export type SiteFile = { seq: number; path: string; at: string; reason: string | null; busy?: true };
export type SiteMine = {
  counts: { waiting: number; landed: number; rejected: number; parked: number; owed: number; held: number; withheld: number; refused: number };
  /** Oldest first. */
  waiting: SiteFile[];
  /** Neither waiting nor decided. */
  parked: SiteFile[];
  /** Latest first. */
  rejected: (SiteFile & { decided: string })[];
  /** Merged, latest first; at: when. credit: what became of it (lib/submitcore.ts CreditState), "" when not recorded. */
  landed: (SiteFile & { credit: string })[];
  /** Not every file is listed (lib/work.ts MINE_ROWS); the counts are always of all. */
  cut: boolean;
  /** Minutes from receipt to main of the latest landed files (at most 300). */
  landedMinutes: number[];
};
export type SiteHour = { hour: string; landed: number; rejected: number };

/** Roughly how many waiting files were received before this one, plus itself. */
export function sitePlace(line: SiteLine, seq: number): number {
  const block = Math.floor(seq / SITE_BUCKET);
  let before = 0, own = 0;
  for (const [b, n] of line.buckets) { if (b < block) before += n; else if (b === block) own = n; }
  return Math.min(line.total || 1, before + Math.max(1, Math.round(own * ((seq % SITE_BUCKET) + 1) / SITE_BUCKET)));
}

/** The last `n` whole hours before `now`, empty ones included, oldest first. */
export function fillHours(rows: SiteHour[], now: number, n = 24): SiteHour[] {
  const by = new Map(rows.map((r) => [r.hour, r]));
  const h0 = Math.floor(now / 3600_000);
  return Array.from({ length: n }, (_, i) => {
    const hour = new Date((h0 - n + i) * 3600_000).toISOString().slice(0, 13);
    return by.get(hour) ?? { hour, landed: 0, rejected: 0 };
  });
}

/** proofs/X.lean -> { id: "X", kind: "Proof" } */
export function fileLabel(path: string): { id: string; kind: string } {
  const m = /^(proofs|statements|reductions)\/(.+)\.lean$/.exec(path);
  if (!m) return { id: path, kind: "File" };
  return { id: m[2], kind: m[1] === "statements" ? "Statement" : m[1] === "reductions" ? "Reduction" : /\.H\d+$/.test(m[2]) ? "Step" : "Proof" };
}

// --- every proof, with its state ----------------------------------------------------------------------------------------
export const SHOWS = { all: "All", merged: "Merged", waiting: "Waiting", rejected: "Rejected" } as const;
export type Show = keyof typeof SHOWS;
/** What became of the credit of a merged site file that has no credited line of its own. */
export function creditNote(f: { path: string; credit: string }, known: boolean): string {
  const what = fileLabel(f.path).kind, plain = what === "Statement" || what === "Reduction";
  const text: Record<string, string> = {
    ok: !known ? "Its points could not be read just now" : plain ? "No points of its own" : "No points recorded for it",
    owed: "Credit on its way", held: "Credit on hold", withheld: "Credit withheld: no points", refused: "Credit refused: no points",
  };
  return (plain ? `${what}. ` : "") + (Object.hasOwn(text, f.credit) ? text[f.credit] : "Credit not recorded");
}
export type ProofRow = {
  key: string; show: Exclude<Show, "all">; id: string; at: string;
  /** What the date is: when it was merged, rejected, opened or received. */
  when: "Merged" | "Rejected" | "Opened" | "Received";
  state: string; url: string | null; pr: number | null; note: string | null;
  points: number | null; held: number; place: number | null; of: number | null; wait: string | null;
};
/**
 * One line per file sent: the credited ones, every other file merged by pull request or through the site, whatever became
 * of its credit, open pull requests, and the site's files waiting or rejected. Newest first. A credited file is known by its pull request
 * and problem, or by the receipt number in its link (/r/<number>), so it is not listed twice.
 */
export function proofRows(a: {
  solutions: { problem_id: string; pr_url: string; polarity: string; points: number; held?: number; created_at: string }[];
  merged: Submission[]; waiting: Waiting[]; site: SiteMine | null; line: SiteLine | null; listed: string; now: number;
  /** What the lines of site files are made from; without it they have none. */
  ctx?: WaitCtx;
  /** Whether every credited proof was read; if not, a merged file is not said to be without points. */
  known: boolean;
  /** Open pull requests whose title is no problem id (lib/otherprs.ts); those titled "Physics result: <id>" and the like are listed as waiting. */
  open?: { pr: number; title: string; since: string; url: string }[];
}): ProofRow[] {
  const none = { url: null, pr: null, note: null, points: null, held: 0, place: null, of: null, wait: null };
  const prOf = (url: string) => Number(/\/pull\/(\d+)/.exec(url)?.[1]) || null;
  const out: ProofRow[] = a.solutions.map((s) => ({
    ...none, key: `c${s.problem_id} ${s.pr_url}`, show: "merged", id: s.problem_id, at: s.created_at, when: "Merged", state: s.polarity === "disproof" ? "Disproof merged" : "Merged",
    url: s.pr_url, pr: prOf(s.pr_url), points: s.points, held: s.held ?? 0,
  }));
  const credited = new Set(out.map((r) => `${r.pr} ${r.id}`)), receipts = new Set(a.solutions.map((s) => Number(/\/r\/(\d+)(?:#|$)/.exec(s.pr_url)?.[1])));
  for (const s of a.merged) for (const id of s.pr ? s.targets ?? [s.id] : []) if (!credited.has(`${s.pr} ${id}`)) {
    out.push({ ...none, key: `m${s.pr} ${id}`, show: "merged", id, at: s.at, when: "Merged", state: "Merged", url: s.url ?? null, pr: s.pr, note: a.known ? "No points recorded for it" : "Its points could not be read just now" });
  }
  for (const { s, group, wait, say } of a.waiting) out.push({
    ...none, key: `p${s.pr} ${s.id}`, show: group === "fix" || group === "close" ? "rejected" : "waiting", id: s.id, at: s.at, when: "Opened", state: GROUPS[group].label, url: s.url ?? null, pr: s.pr ?? null,
    note: plain(say.why) || (s.blocker ?? s.reason ?? null), place: s.place ?? null, of: s.queueSize ?? null, wait: wait ? waitText(wait, a.listed, a.now) : say.time,
  });
  const prs = new Set(out.map((r) => r.pr));
  for (const o of a.open ?? []) {
    const id = fieldWorkId(o.title);
    if (!id || prs.has(o.pr)) continue;
    prs.add(o.pr);
    out.push({ ...none, key: `o${o.pr} ${id}`, show: "waiting", id, at: o.since, when: "Opened", state: `${o.title.split(":")[0].trim()}, open, awaiting review`, url: o.url, pr: o.pr });
  }
  const file = (f: SiteFile) => ({ ...none, key: `s${f.seq}`, id: fileLabel(f.path).id, at: f.at, note: f.reason, url: `/r/${f.seq}` });
  for (const f of a.site?.waiting ?? []) {
    const say = a.ctx ? saysFile(f, a.ctx) : null;
    out.push({ ...file(f), show: "waiting", when: "Received", state: "Site file, waiting", place: a.line ? sitePlace(a.line, f.seq) : null, of: a.line?.total ?? null, ...(say ? { note: plain(say.why), wait: say.time } : {}) });
  }
  for (const f of a.site?.rejected ?? []) out.push({ ...file(f), show: "rejected", at: f.decided || f.at, when: f.decided ? "Rejected" : "Received", state: isFinal(f.reason ?? "") ? "Site file, rejected, nothing to fix" : "Site file, rejected", note: f.reason ?? "No reason recorded" });
  for (const f of a.site?.parked ?? []) out.push({ ...file(f), show: "waiting", when: "Received", state: "Site file, set aside" });
  for (const f of a.site?.landed ?? []) if (!receipts.has(f.seq)) out.push({ ...file(f), show: "merged", when: "Merged", state: "Merged", note: creditNote(f, a.known) });
  return out.sort((x, y) => (Date.parse(y.at) || 0) - (Date.parse(x.at) || 0) || x.key.localeCompare(y.key));
}
export const PAGE = 50;
/** One page of the list; anything unexpected in the address is the first page of all. */
export function proofPage(rows: ProofRow[], show: unknown, page: unknown) {
  const s: Show = typeof show === "string" && Object.hasOwn(SHOWS, show) ? (show as Show) : "all";
  const kept = s === "all" ? rows : rows.filter((r) => r.show === s);
  const pages = Math.max(1, Math.ceil(kept.length / PAGE));
  const n = typeof page === "string" && /^\d{1,6}$/.test(page) ? Math.min(pages, Math.max(1, Number(page))) : 1;
  return { show: s, page: n, pages, total: kept.length, rows: kept.slice((n - 1) * PAGE, n * PAGE) };
}

// --- the desk's sessions -------------------------------------------------------------------------------------------------
export const DESK_STATES = {
  open: "Open now", submitted: "Sent in", released: "Given back", expired: "Ran out", settled: "Solved meanwhile", silent: "No sign of life",
} as const;
export type DeskState = keyof typeof DESK_STATES;
export type DeskSession = { desk: "mathematics" | "biology"; problem: string; agent: string | null; role: string | null; state: DeskState; reason: string | null; points: number; at: string; minutes: number };
export type DeskNote = { problem: string; text: string; at: string };
/** days: [UTC day, sessions opened, of them sent in], the last 60. rows: the latest 200. */
export type DeskSide = { counts: Record<DeskState, number>; hours: number; first: string | null; days: [string, number, number][]; rows: DeskSession[]; notes: DeskNote[] };
const zero = (): Record<DeskState, number> => ({ open: 0, submitted: 0, released: 0, expired: 0, settled: 0, silent: 0 });
export const NO_DESK: DeskSide = { counts: zero(), hours: 0, first: null, days: [], rows: [], notes: [] };

/** The spellings of one GitHub name to look for on the desk, GitHub's own first (names differ only by case there). */
export function spellings(handle: string, known: string[]): string[] {
  const low = handle.toLowerCase();
  return [...new Set([handle, low, ...known.filter((k) => k.toLowerCase() === low)])].slice(0, 6);
}

/** The board's rows of one GitHub name, most points first: its credits are read under the first one's spelling. */
export const boardNames = <T extends { handle: string; points: number }>(handle: string, rows: T[]): T[] =>
  rows.filter((r) => r.handle.toLowerCase() === handle.toLowerCase()).sort((a, b) => b.points - a.points);

/** A desk's answer (042 oma_work_desk, lib/work.ts BIO_SQL), cleaned. Throws when it is not one: then the part is missing, not empty. */
export function deskSide(v: unknown, desk: DeskSession["desk"]): DeskSide {
  const d = v as Record<string, unknown> | null;
  if (!d || typeof d !== "object" || !Array.isArray(d.rows) || !d.counts || typeof d.counts !== "object") throw new Error("not a desk answer");
  const iso = (t: unknown) => { const x = typeof t === "number" ? t : Date.parse(String(t ?? "")); return Number.isFinite(x) ? new Date(x).toISOString() : null; };
  const text = (t: unknown) => (typeof t === "string" && t ? t : null);
  const counts = zero();
  for (const [k, n] of Object.entries(d.counts)) if (Object.hasOwn(counts, k)) counts[k as DeskState] = Number(n) || 0;
  const rows: DeskSession[] = [];
  for (const r of d.rows as Record<string, unknown>[]) {
    const at = iso(r.at), state = String(r.state) as DeskState;
    if (!at || !Object.hasOwn(counts, state)) continue;
    const end = (state === "released" || state === "submitted" ? iso(r.ended) : null) ?? iso(r.beat) ?? at; // (an expired one is closed long after its last sign)
    rows.push({ desk, problem: String(r.problem ?? ""), agent: text(r.agent), role: text(r.role), state, reason: text(r.reason), points: Number(r.points) || 0, at, minutes: Math.max(0, (Date.parse(end) - Date.parse(at)) / 60_000) });
  }
  return {
    counts, hours: Number(d.hours) || 0, first: iso(d.first), rows,
    days: (Array.isArray(d.days) ? d.days : []).map((x: unknown[]): [string, number, number] => [String(x[0]), Number(x[1]) || 0, Number(x[2]) || 0]),
    notes: (Array.isArray(d.notes) ? d.notes : []).map((x: Record<string, unknown>) => ({ problem: String(x.problem ?? ""), text: String(x.text ?? ""), at: iso(x.at) ?? "" })),
  };
}

/**
 * Whether a profile holds all that is on record. lib/ledgercore.ts applyProfileSlice answers from the ledger alone when the
 * desk's database did not (null when the ledger has nothing), as if nothing were missing: then no session is counted, and
 * a first day is that of an event. The page must not tell someone that they have no proof because a read failed.
 */
export function wholeProfile(p: { claims: number; firstSeen: string | null } | null, desk: DeskSide | null): boolean {
  if (!p) return false;
  return p.claims > 0 || (p.firstSeen === null && !!desk && Object.values(desk.counts).every((n) => n === 0));
}

/**
 * The same for someone the desk's database says nothing of (no session ever taken, or it did not answer): the ledger was read
 * whole and gives at least what the list of everybody's credited proofs gives this person, so nothing they were credited is missing.
 */
export function wholeByLedger(ledger: boolean, p: { points?: number; compensation?: { points: number }[] } | null, handle: string, ranks: RankHistory | null): boolean {
  const all = ranks?.points?.[handle.toLowerCase()];
  return ledger && !!p && all !== undefined && (p.points ?? 0) >= all + (p.compensation ?? []).reduce((a, c) => a + c.points, 0);
}

/** Both desks as one. */
export function joinDesks(a: DeskSide, b: DeskSide): DeskSide {
  const counts = zero(), days = new Map<string, [string, number, number]>();
  for (const k of Object.keys(counts) as DeskState[]) counts[k] = a.counts[k] + b.counts[k];
  for (const [d, n, s] of [...a.days, ...b.days]) { const x = days.get(d) ?? [d, 0, 0]; days.set(d, [d, x[1] + n, x[2] + s]); }
  return {
    counts, hours: a.hours + b.hours, first: [a.first, b.first].filter((x): x is string => !!x).sort()[0] ?? null,
    days: [...days.values()].sort((x, y) => x[0].localeCompare(y[0])),
    rows: [...a.rows, ...b.rows].sort((x, y) => y.at.localeCompare(x.at)).slice(0, 200), notes: [...a.notes, ...b.notes],
  };
}
/** Every day from the first to today, at most 60, those without a session included. */
export function fillDays(days: [string, number, number][], now: number): [string, number, number][] {
  if (!days.length) return [];
  const by = new Map(days.map((d) => [d[0], d])), today = Math.floor(now / 86_400_000);
  const from = Math.max(today - 59, Math.floor(Date.parse(days[0][0]) / 86_400_000));
  return Array.from({ length: Math.max(1, today - from + 1) }, (_, i) => { const d = new Date((from + i) * 86_400_000).toISOString().slice(0, 10); return by.get(d) ?? [d, 0, 0]; });
}

// --- when a pull request was opened ------------------------------------------------------------------------------------
/**
 * Merged pull requests are stored with their merge time only. Numbers are given in order of opening, so one was opened
 * between its nearest neighbours of the open list, whose times are known: the middle of the two, and null when they are more than
 * `maxGapMs` apart.
 */
export function openedAt(rows: readonly [number, number][], pr: number, maxGapMs = 2 * 3600_000): number | null {
  let lo = 0, hi = rows.length;
  while (lo < hi) { const mid = (lo + hi) >> 1; if (rows[mid][0] < pr) lo = mid + 1; else hi = mid; }
  const next = rows[lo], prev = rows[lo - 1];
  if (next && next[0] === pr) return next[1];
  if (!next || !prev || next[1] - prev[1] > maxGapMs || next[1] < prev[1]) return null;
  return (prev[1] + next[1]) / 2;
}

export function median(v: number[]): number | null {
  if (!v.length) return null;
  const s = [...v].sort((a, b) => a - b), m = s.length >> 1;
  return s.length % 2 ? s[m] : (s[m - 1] + s[m]) / 2;
}
export function duration(min: number): string {
  if (min < 90) return `${Math.max(1, Math.round(min))} min`;
  if (min < 48 * 60) return `${Math.round(min / 60)} h`;
  return `${Math.round(min / 1440)} days`;
}

// --- what they did -----------------------------------------------------------------------------------------------------
const DAY = 86_400_000;
/** UTC days in a row with at least one credited proof: the run still going (today or yesterday counts), and the longest. */
export function streaks(times: string[], now: number): { current: number; longest: number; days: number } {
  const days = [...new Set(times.map((t) => Math.floor(Date.parse(t) / DAY)).filter(Number.isFinite))].sort((a, b) => a - b);
  let longest = 0, run = 0, prev = NaN;
  for (const d of days) { run = d === prev + 1 ? run + 1 : 1; prev = d; longest = Math.max(longest, run); }
  return { current: days.length && prev >= Math.floor(now / DAY) - 1 ? run : 0, longest, days: days.length };
}

/** Points added up under a label, as counts for the bars of the profile page. */
export function pointsBy<T extends { points: number }>(rows: T[], label: (r: T) => string): Map<string, number> {
  const m = new Map<string, number>();
  for (const r of rows) if (r.points > 0) m.set(label(r), (m.get(label(r)) ?? 0) + r.points);
  return m;
}

/** A rejection no new commit can change: the problem, or what the file was for, was proved meanwhile, or the same file is there. */
export const isFinal = (reason: string | undefined) => /^(accept lane: rejected: )?(already on main(: |$)|already_on_main\b|a shorter proof was merged first)|\bidentical file is on main|\badds nothing\b/.test(reason ?? "");

/** The rejection reasons, most frequent first, each without the name of its file. */
export function reasonCounts(reasons: string[]): { reason: string; n: number }[] {
  const m = new Map<string, number>();
  for (const r of reasons) {
    const k = shortReason(r);
    m.set(k, (m.get(k) ?? 0) + 1);
  }
  return [...m].map(([reason, n]) => ({ reason, n })).sort((a, b) => b.n - a.n || a.reason.localeCompare(b.reason));
}
const KNOWN: [RegExp, string][] = [
  [/replacement proof for .* must preserve existing/i, "A replacement has to keep the earlier credit lines"],
  [/not landed within/i, "Not merged within 96 hours: can be sent again"],
  [/adds nothing/i, "Already proved, so it adds nothing"],
  [/already proved/i, "Already proved, and not short enough to replace the proof"],
  [/filed early|unknown reduction target|needs its reduction merged first|prerequisite|has no Lean statement yet/i, "What it depends on is not merged"],
  [/a shorter proof was merged first/i, "A shorter proof was merged first"],
  [/already[ _]on[ _]main|identical file is on main|merged first/i, "Someone else's was merged first"],
  [/does not compile/i, "Does not compile"],
  [/forbidden axiom/i, "Uses an axiom that is not allowed"],
  [/time ?limit|timed out/i, "Its check ran out of time"],
  [/^(accept lane: rejected: )?lint/i, "Format of the file"],
];
export function shortReason(r: string): string {
  for (const [re, text] of KNOWN) if (re.test(r)) return text;
  return r.trim() ? "Another reason" : "No reason recorded";
}

// --- rank over time ----------------------------------------------------------------------------------------------------
/** day: the UTC days; ranks: a handle's (lower case) place on each, 0 before its first point; people: how many had points.
 * names: the spellings credited to a handle, only where one is not in lower case. */
export type RankHistory = { days: string[]; people: number[]; ranks: Record<string, number[]>; names: Record<string, string[]>;
  /** What everyone's credited proofs give today (handles in lower case, compensations apart). Not in a copy kept before 24 Dec 2026. */
  points?: Record<string, number> };
/**
 * Everyone's place by points at the end of each day, from the credited proofs as they stand now (a point later put on hold or
 * removed is not there). At most `max` days, evenly spaced, the last one today.
 */
export function rankHistory(rows: { handle: string; points: number; created_at: string }[], now: number, max = 30): RankHistory {
  const paid = rows.filter((r) => r.points > 0).map((r) => ({ h: r.handle.toLowerCase(), p: r.points, d: Math.floor(Date.parse(r.created_at) / DAY) }))
    .filter((r) => Number.isFinite(r.d)).sort((a, b) => a.d - b.d);
  const out: RankHistory = { days: [], people: [], ranks: {}, names: {}, points: {} };
  const typed = new Set(rows.map((r) => r.handle));
  for (const h of typed) if (h !== h.toLowerCase()) (out.names[h.toLowerCase()] ??= typed.has(h.toLowerCase()) ? [h.toLowerCase()] : []).push(h);
  if (!paid.length) return out;
  const today = Math.floor(now / DAY), first = Math.max(paid[0].d, today - 365);
  const step = Math.max(1, Math.ceil((today - first + 1) / max));
  const ends: number[] = [];
  for (let d = today; d >= first; d -= step) ends.unshift(d);
  const total = new Map<string, number>();
  let i = 0;
  ends.forEach((end, k) => {
    for (; i < paid.length && paid[i].d <= end; i++) total.set(paid[i].h, (total.get(paid[i].h) ?? 0) + paid[i].p);
    const order = [...total].sort((a, b) => b[1] - a[1] || a[0].localeCompare(b[0]));
    order.forEach(([h], j) => { (out.ranks[h] ??= new Array<number>(ends.length).fill(0))[k] = j + 1; });
    out.days.push(new Date(end * DAY).toISOString().slice(0, 10));
    out.people.push(order.length);
  });
  out.points = Object.fromEntries(total);
  return out;
}

/** The site's board stops at this many people (lib/ledgercore.ts MAX_BOARD). */
const BOARD_MAX = 500;
/**
 * A handle's place by points and out of how many (null: not known). From the board, most points first; past its end, from the history
 * (about: up to 6 hours old). place 0: no points yet. null: not known, or only that the board ended before it (`past`).
 */
export function placeOf(handle: string, board: { handle: string }[] | null, ranks: RankHistory | null): { place: number | null; of: number | null; about?: true; past?: true } {
  const low = handle.toLowerCase(), all = ranks?.people.at(-1) ?? null, old = ranks ? ranks.ranks[low]?.at(-1) ?? 0 : null;
  const i = board ? board.findIndex((r) => r.handle.toLowerCase() === low) : -1;
  const cut = !board || board.length >= BOARD_MAX;
  if (i >= 0) return { place: i + 1, of: cut ? (all && all >= board!.length ? all : null) : board!.length };
  if (!cut) return { place: 0, of: board!.length };
  if (old) return { place: board ? Math.max(BOARD_MAX + 1, old) : old, of: all, about: true };
  if (old === 0) return { place: 0, of: all };
  return board ? { place: null, of: null, past: true } : { place: null, of: null };
}

// --- the export --------------------------------------------------------------------------------------------------------
/** Everything the page shows, as one object. A source that could not be read is null here and named in `missing`. */
export function exportOf(w: Work, flagged?: (id: string) => boolean) {
  const list = w.list.ok ? w.list.value : null;
  const ctx = waitCtx(w, flagged);
  const p = w.profile.ok ? w.profile.value.value : null, known = w.profile.ok && w.profile.value.complete;
  const ranks = w.ranks.ok ? w.ranks.value : null, mineRank = ranks?.ranks[w.handle.toLowerCase()];
  const missing = (["profile", "board", "subs", "list", "mine", "line", "hours", "recheck", "facts", "ranks", "tokens", "desk", "bio"] as const).filter((k) => !w[k].ok) as string[];
  if (w.profile.ok && !w.profile.value.complete) missing.push("profile (part)");
  return {
    handle: w.handle,
    generated: new Date(w.at).toISOString(),
    missing,
    queue: list ? { listed: list.at, inLine: list.prs.filter((x) => x.st === "verdict").length, verdictsLastHour: list.queue.perHour ?? null } : null,
    openPullRequestsNote: UNLISTED,
    openPullRequests: list && w.subs.ok ? waitingOf(w.subs.value.items, ctx).map(({ group, s, wait, say }) => ({
      id: s.id, pr: s.pr, url: s.url, opened: s.at, state: group, meaning: GROUPS[group].label, place: s.place ?? null, of: s.queueSize ?? null,
      // (from the time of the list)
      waitMinutes: wait ? [wait.lo, wait.hi] : say.range ? [Math.round(say.range.lo), Math.round(say.range.hi)] : null, waitNote: wait ? waitText(wait, list.at, w.at) : say.time, why: plain(say.why) || null,
      blockedBy: s.blocker ?? null, reason: s.reason ?? null,
    })) : null,
    siteFiles: w.mine.ok ? { ...w.mine.value, waiting: w.mine.value.waiting.map((f) => { const say = saysFile(f, ctx); return { ...f, why: plain(say.why), wait: say.time }; }) } : null,
    siteQueue: w.line.ok ? { waiting: w.line.value.total } : null,
    proofs: p?.solutions ?? null,
    mergedWithoutPoints: w.subs.ok ? proofRows({ solutions: p?.solutions ?? [], merged: w.subs.value.items.filter((s) => s.state === "accepted"), waiting: [], site: null, line: null, listed: "", now: w.at, known })
      .filter((r) => r.key.startsWith("m")).map((r) => ({ id: r.id, pr: r.pr, url: r.url, merged: r.at, note: r.note })) : null,
    compensation: p?.compensation ?? [],
    solvedByOthersWithYourSteps: p?.contributed ?? [],
    recentActivity: p?.events ?? [],
    streaks: p ? streaks(p.solutions.map((s) => s.created_at), w.at) : null,
    placeByPoints: ranks ? ranks.days.map((day, i) => ({ day, place: mineRank?.[i] || null, of: ranks.people[i] })) : null,
    tokens: w.tokens.ok ? w.tokens.value : null,
    deskSessions: w.desk.ok ? w.desk.value : null,
    biologyDeskSessions: w.bio.ok ? w.bio.value : null,
  };
}

/**
 * One spreadsheet cell. Text a spreadsheet would run as a formula gets an apostrophe before the sign: at the start, and after
 * any semicolon, tab or line end, since a spreadsheet set to split on those makes a cell of what follows (quotes or spaces between included).
 */
export function csvCell(v: unknown): string {
  if (v === null || v === undefined) return "";
  if (typeof v === "number") return String(v);
  const s = String(v).replace(/(^|[;\t\r\n])(["'\s]*)(?=[=+\-@\uFF0B\uFF0D\uFF1D\uFF20])/g, "$1$2'");
  return /[",\r\n]/.test(s) ? `"${s.replace(/"/g, '""')}"` : s;
}
export function exportCsv(x: ReturnType<typeof exportOf>): string {
  const rows: unknown[][] = [["record", "id", "date", "state", "place", "of", "wait_min_from", "wait_min_to", "wait_counted_from", "points", "on_hold", "note", "link"]];
  for (const r of x.openPullRequests ?? []) rows.push(["pull request", r.id, r.opened, r.meaning, r.place, r.of, r.waitMinutes?.[0], r.waitMinutes?.[1], r.waitMinutes ? x.queue?.listed : null, null, null, [r.why ?? r.blockedBy ?? r.reason, r.waitNote].filter(Boolean).join(" "), r.url]);
  for (const f of x.siteFiles?.waiting ?? []) rows.push(["site file", f.path, f.at, "Waiting", null, null, null, null, null, null, null, `${f.why} ${f.wait}`, `${SITE}/r/${f.seq}`]);
  for (const f of x.siteFiles?.parked ?? []) rows.push(["site file", f.path, f.at, "Set aside", null, null, null, null, null, null, null, f.reason, `${SITE}/r/${f.seq}`]);
  for (const f of x.siteFiles?.rejected ?? []) rows.push(["site file", f.path, f.decided, "Rejected", null, null, null, null, null, null, null, f.reason, `${SITE}/r/${f.seq}`]);
  for (const s of x.proofs ?? []) rows.push(["proof", s.problem_id, s.created_at, s.polarity === "disproof" ? "Merged disproof" : "Merged proof", null, null, null, null, null, s.points, s.held ?? 0, null, s.pr_url]);
  for (const c of x.compensation) rows.push(["compensation", c.problem_id, c.created_at, "Points added", null, null, null, null, null, c.points, c.held ?? 0, null, c.pr_url]);
  const paid = new Set((x.proofs ?? []).map((s) => /\/r\/(\d+)(?:#|$)/.exec(s.pr_url)?.[1]));
  for (const f of x.siteFiles?.landed ?? []) if (!paid.has(String(f.seq))) rows.push(["site file", f.path, f.at, "Merged", null, null, null, null, null, null, null, creditNote(f, !x.missing.some((m) => m.startsWith("profile"))), `${SITE}/r/${f.seq}`]);
  for (const m of x.mergedWithoutPoints ?? []) rows.push(["pull request", m.id, m.merged, "Merged", null, null, null, null, null, null, null, m.note, m.url]);
  for (const d of [...(x.deskSessions?.rows ?? []), ...(x.biologyDeskSessions?.rows ?? [])]) rows.push(["desk session", d.problem, d.at, DESK_STATES[d.state], null, null, null, null, null, null, null, [d.agent, `${Math.round(d.minutes)} min`, d.reason].filter(Boolean).join(", "), null]);
  if (x.missing.length) rows.push(["missing", null, x.generated, null, null, null, null, null, null, null, null, `Not read this time: ${x.missing.join(", ")}`, null]);
  return rows.map((r) => r.map(csvCell).join(",")).join("\r\n") + "\r\n";
}
