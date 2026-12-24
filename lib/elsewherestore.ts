/**
 * "Solved elsewhere" reports in Workers KV. The desk reads one value, LIST_KEY ({ problem: { url, at } }, lib/db.ts
 * getElsewhereReports), once a minute per isolate. That value was also the only copy, rewritten whole at each report from
 * a read that can be a minute old: a report could erase the one before it (676 of 6,567 between 28 Nov and 22 Dec, 98% of
 * them within a minute of another). Now a report is written under a key of its own, which no other report touches, and
 * only the cron (worker/entry.ts, every minute) writes the list: it adds the rows the list lacks, and deletes a row a day
 * after it first read it back there. Until then the isolate that took the report lays it over the list (lib/db.ts).
 * A report is a problem and a link: a problem reported again with another link keeps both, and each is decided on its own.
 * Nothing drops a report from the list: taking a decision back (removing its line from the file) makes the report count again.
 */
import { createHash } from "node:crypto";

export type Report = { url: string; at: string };
/** What the list holds for a problem: its first report, then the later ones with another link. */
export type ElsewhereReport = Report & { more?: Report[] };
export type ReportMap = Record<string, ElsewhereReport>;
/** data/elsewhere_cleared.json: reports a review found wrong. `urls`: the links it judged (without it: every report made
 * up to that day, as the entries of 28 Nov were meant). */
export type Cleared = { date?: string; urls?: string[] };
export type ReportKV = {
  get(k: string, o: { type: "json"; cacheTtl?: number }): Promise<unknown>;
  put(k: string, v: string, o?: { metadata?: unknown }): Promise<void>;
  delete(k: string): Promise<void>;
  list(o: { prefix: string; cursor?: string }): Promise<{ keys: { name: string; metadata?: unknown }[]; list_complete: boolean; cursor?: string }>;
};

export const LIST_KEY = "solved_elsewhere_reports";
/** One key per report, "solved_elsewhere/<problem>/<hash of the link>", the report in its metadata: a listing returns it
 * without a read per key. */
export const ROW = "solved_elsewhere/";
/** A row stays a day after the cron first read its report back in the list (`seen`, seconds, in its metadata): a read of KV
 * can return a value a minute old or more, and a list written from such a read is put right from the rows. */
const KEEP_S = 86_400;
/** The same for a problem in data/settled_elsewhere/: long enough for an old read of KV, and its report matters only if the
 * problem leaves those files. */
const KEEP_SETTLED_S = 900;
/** Rows marked or deleted per run, so that a run stays short; the next one goes on. */
const MAX_TIDY = 50;
const MAX_PAGES = 50;
/** Workers KV refuses more than 1,024 bytes of metadata (the note keeps the full link). */
const META_BYTES = 1000;
/** Links kept for one problem while one of them is undecided, in the list or waiting in their rows: the list is one value
 * read by every desk request, and a run reads MAX_PAGES of rows. Past it a report is refused (saveReport); when several
 * arrive together, the cron keeps the oldest and deletes the rows of the others. */
export const MAX_LINKS = 20;

const link = (url: string) => url.replace(/^https?:\/\/(www\.)?/i, "").replace(/\/+$/, "");
export const linkHash = (url: string) => createHash("sha256").update(link(url)).digest("hex").slice(0, 16);
export const rowKey = (problem: string, url: string) => `${ROW}${problem}/${linkHash(url)}`;
export const reportsOf = ({ more = [], ...first }: ElsewhereReport): Report[] => [first, ...more];

const asReport = (v: unknown): Report | null => {
  const r = v as Partial<Report> | null | undefined;
  return r && typeof r.url === "string" && typeof r.at === "string" ? { url: r.url, at: r.at } : null;
};
const has = (list: ReportMap, problem: string, url: string) =>
  Object.hasOwn(list, problem) && reportsOf(list[problem]).some((x) => link(x.url) === link(url));
/** Adds a report to the list; false when it has this link already, or MAX_LINKS of them with one undecided. */
export function addReport(list: ReportMap, problem: string, r: Report, cleared?: Cleared): boolean {
  if (!Object.hasOwn(list, problem)) { list[problem] = { ...r }; return true; }
  const cur = list[problem];
  if (has(list, problem, r.url) || (reportsOf(cur).length >= MAX_LINKS && openReport(cur, cleared))) return false;
  list[problem] = { ...cur, more: [...(cur.more ?? []), r] };
  return true;
}

/** Stores a report under its own key, with no expiry, and returns it as stored, or null when the problem has MAX_LINKS other
 * links already (`listed`: what the list holds for it; the rest wait in rows). The list is the cron's to write. */
export async function saveReport(store: ReportKV, problem: string, report: Report, listed?: ElsewhereReport, cleared?: Cleared): Promise<Report | null> {
  const r = { url: report.url, at: report.at };
  while (r.url && new TextEncoder().encode(JSON.stringify(r)).length > META_BYTES) r.url = r.url.slice(0, Math.floor(r.url.length * 0.8));
  const known: ReportMap = listed ? { [problem]: listed } : {};
  try {
    for (const { metadata } of (await store.list({ prefix: `${ROW}${problem}/` })).keys) {
      const row = asReport(metadata);
      if (row) addReport(known, problem, row, cleared);
    }
  } catch { /* no listing: the report is kept, and the cron applies the limit */ }
  if (!has(known, problem, r.url) && !addReport(known, problem, r, cleared)) return null;
  await store.put(rowKey(problem, r.url), "1", { metadata: r });
  return r;
}

/** Adds to the list the stored rows it lacks, and those of `lost` (data/elsewhere_reports_lost.json), then tidies the rows it
 * read back there: a row goes a day later, 15 minutes for a problem in data/settled_elsewhere/ (`settled`; the list keeps
 * its report, which counts again if the problem leaves those files), at once past MAX_LINKS. Writes nothing when nothing is missing
 * or the list cannot be read. Returns how many it added. Never creates the list: it has existed since 28 Nov, and an empty
 * answer for it must not replace thousands of reports by the last few (a new store: put {} once). */
export async function mergeReports(store: ReportKV, lost: (Report & { problem: string })[] = [], cleared: Record<string, Cleared> = {},
  now = Date.now(), settled: ReadonlySet<string> = new Set()): Promise<number> {
  const found: [string, Report][] = lost.map(({ problem, ...r }) => [problem, r]);
  const rows: { name: string; problem: string; r: Report; seen?: number }[] = [];
  for (let cursor: string | undefined, page = 1; ; page++) {
    const p = await store.list({ prefix: ROW, ...(cursor ? { cursor } : {}) });
    for (const { name, metadata } of p.keys) {
      const r = asReport(metadata), end = name.lastIndexOf("/");
      if (!r || end <= ROW.length) continue;
      const problem = name.slice(ROW.length, end), seen = (metadata as { seen?: unknown }).seen;
      rows.push({ name, problem, r, ...(typeof seen === "number" ? { seen } : {}) });
      found.push([problem, r]);
    }
    if (p.list_complete || !p.cursor) break;
    if (page === MAX_PAGES) { console.error({ event: "elsewhere_reports_truncated", pages: page, rows: rows.length }); break; }
    cursor = p.cursor;
  }
  if (!found.length) return 0;
  const list = (await store.get(LIST_KEY, { type: "json" })) as ReportMap | null;
  if (!list) throw new Error(`${LIST_KEY} is empty`);
  // Only what this read of the list holds, never what is about to be added: that write can still fail.
  const listed = new Set(rows.filter((x) => has(list, x.problem, x.r.url)));
  found.sort(([p, a], [q, b]) => (a.at < b.at ? -1 : a.at > b.at ? 1 : p < q ? -1 : p > q ? 1 : 0));
  const added = found.filter(([problem, r]) => addReport(list, problem, r, Object.hasOwn(cleared, problem) ? cleared[problem] : undefined)).length;
  if (added) await store.put(LIST_KEY, JSON.stringify(list));
  // Still not in the list: past MAX_LINKS, even when this read is an old one (it holds fewer links, not more).
  const extra = new Set(rows.filter((x) => !has(list, x.problem, x.r.url)));
  const s = Math.floor(now / 1000), mark = (x: { name: string; r: Report }, seen?: number) =>
    store.put(x.name, "1", { metadata: { ...x.r, ...(seen ? { seen } : {}) } });
  const done = (x: { problem: string; seen?: number }) => x.seen !== undefined && s - x.seen >= (settled.has(x.problem) ? KEEP_SETTLED_S : KEEP_S);
  await Promise.all([
    ...[...extra, ...[...listed].filter(done)].map((x) => () => store.delete(x.name)),
    ...rows.filter((x) => x.seen !== undefined && !listed.has(x) && !extra.has(x)).map((x) => () => mark(x)),   // gone from the list: its day starts again
    ...[...listed].filter((x) => x.seen === undefined).map((x) => () => mark(x, s)),
  ].slice(0, MAX_TIDY).map((run) => run()));
  return added;
}

/** The first report of a problem that no review cleared, or null. */
export function openReport(report: ElsewhereReport, cleared: Cleared | undefined): Report | null {
  if (!cleared) return reportsOf(report)[0];
  const done = (r: Report) => cleared.urls ? cleared.urls.some((u) => link(u) === link(r.url)) : r.at.slice(0, 10) <= (cleared.date ?? "9999");
  return reportsOf(report).find((r) => !done(r)) ?? null;
}
/** The reports still waiting for a decision, by problem. */
export function openReports(reports: ReportMap, cleared: Record<string, Cleared>): Record<string, Report> {
  const out: Record<string, Report> = {};
  for (const id in reports) {       // every desk request: only the few problems with a cleared report cost more than a look
    const r = Object.hasOwn(cleared, id) ? openReport(reports[id], cleared[id]) : reports[id];
    if (r) out[id] = r;
  }
  return out;
}
