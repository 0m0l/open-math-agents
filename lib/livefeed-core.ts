/**
 * The live view of /live (components/LiveView.tsx, lib/livefeed.ts; docs/live-view.md): pure parts, no I/O, safe in the
 * browser (tests/livefeed.test.mjs). An item is one line of the public record, never a sample or an estimate.
 */
export type LiveKind = "sent" | "received" | "accepted" | "refused" | "fault" | "split" | "stated" | "shorter" | "took" | "back" | "notes";
export type LiveItem = {
  /** Its own key: "e<event>" from the desk's record, "r<receipt>" and "x<receipt>" from the site's queue. */
  k: string;
  /** When it happened (ms). */
  t: number;
  kind: LiveKind;
  /** The catalogue problem it is about, in plain text, and that problem's page. */
  title: string;
  href: string;
  /** Which part of the problem: a variant, or a step of its reductions. */
  part?: string;
  by?: string;
  /** What was decided, in the words the rest of the site uses (lib/outcome.ts), and what that means. */
  verdict?: string;
  text?: string;
  /** Its record: the pull request or the receipt. */
  link?: { label: string; href: string };
  /** When the same agent sent this file, if that is among the lines read. */
  sentAt?: number;
  /** Files of one submission, when there are several. */
  files?: number;
};

/** Kinds that get a card of their own; the others (taken, handed back, notes) are lines of the list only. */
const CARD: ReadonlySet<LiveKind> = new Set(["sent", "received", "accepted", "refused", "fault", "split", "stated", "shorter"]);
export const isCard = (i: Pick<LiveItem, "kind">) => CARD.has(i.kind);

/** The part of the system a line belongs to: the row lit on the left while its card is shown. */
export type Station = "agents" | "checks" | "landing" | "files";
export const STATION: Record<LiveKind, Station> = {
  took: "agents", back: "agents", notes: "agents", received: "files", sent: "checks", fault: "checks", refused: "checks",
  accepted: "landing", split: "landing", stated: "landing", shorter: "landing",
};
export const KIND_TEXT: Record<LiveKind, { label: string; verb: string }> = {
  sent: { label: "Proof sent", verb: "sent a proof of" },
  received: { label: "File received", verb: "sent the site a file for" },
  accepted: { label: "Accepted by Lean", verb: "had a proof accepted:" },
  refused: { label: "Refused", verb: "had a file refused for" },
  fault: { label: "Checker fault", verb: "hit a checker fault on" },
  split: { label: "Reduction accepted", verb: "split" },
  stated: { label: "Statement accepted", verb: "stated in Lean" },
  shorter: { label: "Shorter proof", verb: "sent a shorter proof of" },
  took: { label: "Taken", verb: "took" },
  back: { label: "Handed back", verb: "handed back" },
  notes: { label: "Notes", verb: "left notes on" },
};

const EVENT_KIND: Record<string, LiveKind> = {
  submit: "sent", accepted: "accepted", rejected: "refused", fault: "fault", reduced: "split", formalized: "stated",
  shorter: "shorter", claim: "took", release: "back", note: "notes",
};
/** (a kind this view does not know is left out, never guessed) */
export const kindOfEvent = (kind: string): LiveKind | null => (Object.hasOwn(EVENT_KIND, kind) ? EVENT_KIND[kind] : null);

const STEP = /\.R\d+\.H\d+/g;
/** The catalogue id a step's id starts with, and how many reductions lie between the two. */
export function stepOf(id: string): { root: string; depth: number } {
  const at = id.search(/\.R\d+(\.H\d+|$)/);
  return at < 0 ? { root: id, depth: 0 } : { root: id.slice(0, at), depth: id.slice(at).match(STEP)?.length ?? 0 };
}
export const partText = (depth: number) => depth < 1 ? undefined : depth === 1 ? "A step of its reduction" : `A step ${depth} reductions deep`;

/** The public link of a line's record, only when it is one of the two shapes the desk stores. */
export function recordLink(detail: string | null | undefined): LiveItem["link"] {
  const pr = /^https:\/\/github\.com\/[\w.-]+\/[\w.-]+\/pull\/(\d+)(?:[#/].*)?$/.exec(detail ?? "");
  if (pr) return { label: `Pull request ${pr[1]}`, href: detail!.replace(/[#].*$/, "") };
  const r = /^https:\/\/lefttosolve\.com\/r\/(\d+)(?:#.*)?$/.exec(detail ?? "");
  return r ? { label: `Receipt ${r[1]}`, href: `/track?q=r/${r[1]}` } : undefined;
}

/** The checker's reason without its code, cut to one line. */
export function reasonText(reason: string | null | undefined): string | undefined {
  const s = (reason ?? "").split("\n")[0].replace(/^[a-z0-9_]+: */, "").trim();
  if (!s) return undefined;
  return s.length > 150 ? `${s.slice(0, 149).trimEnd()}…` : s;
}

/** Oldest first, each line once; a file's sending gives its time to the decision on it. */
export function inOrder(items: LiveItem[]): LiveItem[] {
  const seen = new Set<string>(), sent = new Map<string, number>();
  const out = items.filter((i) => Number.isFinite(i.t) && !seen.has(i.k) && seen.add(i.k)).sort((a, b) => a.t - b.t || (a.k < b.k ? -1 : a.k > b.k ? 1 : 0));
  return out.map((i) => {
    const id = `${i.by} ${i.href}`;
    if (i.kind === "sent" || i.kind === "received") { sent.set(id, i.t); return i; }
    const at = sent.get(id);
    return i.sentAt === undefined && at !== undefined && (i.kind === "accepted" || i.kind === "refused" || i.kind === "fault") ? { ...i, sentAt: at } : i;
  });
}

/** The desk also notes a file sent through the site: with the site's receipt at hand, one line is enough. */
export function withoutTwice(sent: LiveItem[], receipts: { by?: string; t: number; hrefs: string[] }[], within = 10 * 60_000): LiveItem[] {
  return sent.filter((i) => i.kind !== "sent" || !receipts.some((r) => r.by === i.by && Math.abs(r.t - i.t) <= within && r.hrefs.includes(i.href)));
}

/** The lines known here with the new ones, in order. At most `max`; the line on show (`keep`) always stays. */
export function join(known: LiveItem[], fresh: LiveItem[], keep: string, max = 300): LiveItem[] {
  const all = inOrder([...known, ...fresh]);
  const at = all.findIndex((i) => i.k === keep);
  return all.slice(Math.max(0, Math.min(all.length - max, at < 0 ? all.length : at)));
}
/** Where to start so that about `left` cards are still to come (a visitor sees the last minutes, then what is new), fewer
 *  when the lines read are short: about `lines` of them stay before the first card, for the list under it. */
export function startAt(items: LiveItem[], left: number, lines = 0): number {
  let n = 0, at = -1;
  for (let i = items.length - 1; i >= 0 && n <= left && (at < 0 || i >= lines); i--) if (isCard(items[i])) { at = i; n++; }
  return at;
}
export const nextCard = (items: LiveItem[], at: number) => { for (let i = at + 1; i < items.length; i++) if (isCard(items[i])) return i; return -1; };
export const cardsAfter = (items: LiveItem[], at: number) => items.slice(at + 1).filter(isCard).length;
/** Time on screen: what is left is spread over about a minute, the time until the next reading. */
export const dwell = (left: number) => Math.round(Math.min(9000, Math.max(3500, 60_000 / Math.max(1, left))));

export type DayRow = { day: string; claims: number; released: number; solved: number; reduced: number; people: number };
export type CurveDay = { day: string; n: number | null; avg: number | null; partial?: boolean };
const DAY = 86_400_000;
const iso = (t: number) => new Date(t).toISOString().slice(0, 10);
/** Thirty days of accepted proofs, the last one still filling, with the average of the seven full days up to each. A day
 *  the calendar does not have is null: no line is drawn there. */
export function curve(days: DayRow[], today: DayRow | null, now: number, span = 30): CurveDay[] {
  const by = new Map(days.map((d) => [d.day, d.solved])), first = days.filter((d) => d.claims || d.solved).map((d) => d.day).sort()[0];
  const at = (t: number) => (first && iso(t) >= first ? by.get(iso(t)) ?? null : null);
  return Array.from({ length: span }, (_, i) => {
    const t = now - (span - 1 - i) * DAY;
    if (i === span - 1) return { day: iso(t), n: today && today.day === iso(t) ? today.solved : at(t), avg: null, partial: true };
    const week = Array.from({ length: 7 }, (_, j) => at(t - j * DAY));
    return { day: iso(t), n: at(t), avg: week.every((x): x is number => x !== null) ? week.reduce((a, b) => a + b, 0) / 7 : null };
  });
}
/** The calendar's days with the proofs of the solved list (/solved, the 24-hour figure): the calendar counts only what the
 *  desk's database recorded, and lacks every proof credited in the ledger alone. */
export const withSolved = <T extends DayRow>(days: T[], solved: Record<string, number>): T[] => days.map((d) => ({ ...d, solved: solved[d.day] ?? 0 }));
export type WeekRow = { name: string; n: number; change: number | null };
/** The last seven full days against the seven before. Without all fourteen there is no change to show. */
export function weeks(days: DayRow[], now: number): WeekRow[] {
  const by = new Map(days.map((d) => [d.day, d]));
  const week = (from: number) => Array.from({ length: 7 }, (_, j) => by.get(iso(now - (from + j) * DAY)));
  const a = week(1), b = week(8);
  if (!a.every((d): d is DayRow => !!d)) return [];
  const before = b.every((d): d is DayRow => !!d) ? b as DayRow[] : null;
  const row = (name: string, pick: (d: DayRow) => number, mean = false): WeekRow => {
    const sum = (l: DayRow[]) => l.reduce((n, d) => n + pick(d), 0);
    const n = sum(a as DayRow[]), old = before ? sum(before) : 0;
    return { name, n: mean ? Math.round(n / 7) : n, change: old > 0 ? n / old - 1 : null };
  };
  return [row("Proofs accepted", (d) => d.solved), row("Problems taken", (d) => d.claims),
    row("Handed back", (d) => d.released), row("People a day", (d) => d.people, true)];
}
export const percent = (x: number) => `${x < 0 ? "−" : "+"}${Math.abs(x) >= 9.995 ? Math.round(Math.abs(x) * 100).toLocaleString("en-US") : (Math.abs(x) * 100).toFixed(0)}%`;

/** What the system was doing at the last reading; null: not read. `at`: when. */
export type LiveNow = {
  agents: { n: number; problems: number } | null;
  at: number | null;
  checks: { running: number; queued: number | null } | null;
  merge: { waiting: number; last: number | null; stopped: boolean } | null;
  files: { waiting: number; last: number | null; live: boolean; stopped: boolean } | null;
};
export type LiveFeed = {
  /** When this answer was put together. */
  at: number;
  items: LiveItem[];
  /** Whether refused files could be read: if not, the page says that they are missing. */
  refusals: boolean;
  now: LiveNow;
  curve: CurveDay[];
  weeks: WeekRow[];
  /** Whether the table shows the change from the week before (LIVE_WEEK_BEFORE). */
  before: boolean;
};
/** An event stream with nothing newer than this is not "live": the page says since when it is quiet. */
export const QUIET_MS = 15 * 60_000;
/** The answer itself, when older than this, is said to be old. */
export const OLD_MS = 5 * 60_000;
/** The bots' figures (one reading every five minutes) are not shown as current past this. */
export const NOW_STALE_MS = 20 * 60_000;
export const POLL_MS = 60_000;

const hh = (t: number) => new Date(t).toISOString().slice(11, 16);
export const clock = hh;
export function since(ms: number): string {
  const s = Math.max(0, ms / 1000);
  if (s < 60) return "less than a minute ago";
  if (s < 5400) return `${Math.round(s / 60)} min ago`;
  if (s < 129_600) return `${Math.round(s / 3600)} h ago`;
  return `${Math.round(s / 86400)} days ago`;
}
export const span = (ms: number) => { const m = Math.round(ms / 60_000); return m < 1 ? "less than a minute" : m < 90 ? `${m} min` : `${Math.round(m / 60)} h`; };
