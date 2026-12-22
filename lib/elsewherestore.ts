/**
 * "Solved elsewhere" reports in Workers KV. The desk reads one value, LIST_KEY ({ problem: { url, at, by } }, lib/db.ts
 * getElsewhereReports), once a minute per isolate. That value was also the only copy, rewritten whole at each report from
 * a read that can be a minute old: a report could erase the one before it (676 of 6,567 between 28 Nov and 22 Dec, 98% of
 * them within a minute of another). Now each report is first written under a key of its own, which no other report
 * touches, and the cron (worker/entry.ts, every minute) puts back into the list whatever is missing from it.
 * A report is a problem and a link: a problem reported again with another link keeps both, and each is decided on its own.
 * Nothing here deletes a report: taking a decision back (removing its line from the file) makes the report count again.
 */
import { createHash } from "node:crypto";

export type Report = { url: string; at: string; by?: string };
/** What the list holds for a problem: its first report, then the later ones with another link. */
export type ElsewhereReport = Report & { more?: Report[] };
export type ReportMap = Record<string, ElsewhereReport>;
/** data/elsewhere_cleared.json: reports a review found wrong. `urls`: the links it judged (without it: every report made
 * up to that day, as the entries of 28 Nov were meant). */
export type Cleared = { date?: string; urls?: string[] };
export type ReportKV = {
  get(k: string, o: { type: "json"; cacheTtl?: number }): Promise<unknown>;
  put(k: string, v: string, o?: { expirationTtl?: number; metadata?: unknown }): Promise<void>;
  list(o: { prefix: string; cursor?: string }): Promise<{ keys: { name: string; metadata?: unknown }[]; list_complete: boolean; cursor?: string }>;
};

export const LIST_KEY = "solved_elsewhere_reports";
/** One key per report, "solved_elsewhere/<problem>/<hash of the link>", the report in its metadata: a listing returns it
 * without a read per key. */
export const ROW = "solved_elsewhere/";
/** Rows expire long after the cron has copied them (it runs every minute), so the listing stays two or three pages. */
const ROW_TTL_S = 7 * 86_400;
/** Workers KV refuses more than 1,024 bytes of metadata (the note keeps the full link). */
const META_BYTES = 1000;
/** Links kept for one problem: the list is one value read by every desk request (the notes keep them all). */
export const MAX_LINKS = 20;

const link = (url: string) => url.replace(/^https?:\/\/(www\.)?/i, "").replace(/\/+$/, "");
export const linkHash = (url: string) => createHash("sha256").update(link(url)).digest("hex").slice(0, 16);
export const rowKey = (problem: string, url: string) => `${ROW}${problem}/${linkHash(url)}`;
export const reportsOf = ({ more = [], ...first }: ElsewhereReport): Report[] => [first, ...more];

const asReport = (v: unknown): Report | null => {
  const r = v as Partial<Report> | null | undefined;
  return r && typeof r.url === "string" && typeof r.at === "string" ? { url: r.url, at: r.at, ...(r.by ? { by: r.by } : {}) } : null;
};
/** Adds a report to the list; false when it has this link already (or MAX_LINKS of them). */
function add(list: ReportMap, problem: string, r: Report): boolean {
  const cur = list[problem];
  if (!cur) { list[problem] = r; return true; }
  const all = reportsOf(cur);
  if (all.length >= MAX_LINKS || all.some((x) => link(x.url) === link(r.url))) return false;
  list[problem] = { ...cur, more: [...(cur.more ?? []), r] };
  return true;
}

/** Stores a report. Returns the list as this isolate should now see it, or null when the list could not be read (the
 * report itself is stored: the cron adds it). Throws only when the report's own key could not be written. */
export async function saveReport(store: ReportKV, problem: string, report: Report): Promise<ReportMap | null> {
  const r = { ...report };
  while (new TextEncoder().encode(JSON.stringify(r)).length > META_BYTES) r.url = r.url.slice(0, Math.floor(r.url.length * 0.8));
  let list: ReportMap | null = null;
  try { list = (await store.get(LIST_KEY, { type: "json" })) as ReportMap | null; } catch { /* below */ }
  if (list && !add(list, problem, r)) return list;
  await store.put(rowKey(problem, r.url), "1", { expirationTtl: ROW_TTL_S, metadata: r });
  // Never rewrite the list from a failed or empty read: that would erase every other report.
  if (!list) return null;
  // At once in the list, as before; when this write is refused (one per second per key) the cron does it.
  try { await store.put(LIST_KEY, JSON.stringify(list)); } catch { /* the row is stored */ }
  return list;
}

/** Adds to the list the stored rows it lacks, and those of `lost` (data/elsewhere_reports_lost.json). Writes nothing when
 * nothing is missing or the list cannot be read. Returns how many it added. Never creates the list: it has existed since
 * 28 Nov, and an empty answer for it must not replace thousands of reports by the last few (a new store: put {} once). */
export async function mergeReports(store: ReportKV, lost: (Report & { problem: string })[] = []): Promise<number> {
  const found: [string, Report][] = lost.map(({ problem, ...r }) => [problem, r]);
  for (let cursor: string | undefined, page = 0; page < 50; page++) {
    const p = await store.list({ prefix: ROW, ...(cursor ? { cursor } : {}) });
    for (const k of p.keys) {
      const r = asReport(k.metadata);
      if (r) found.push([k.name.slice(ROW.length, k.name.lastIndexOf("/")), r]);
    }
    if (p.list_complete || !p.cursor) break;
    cursor = p.cursor;
  }
  if (!found.length) return 0;
  const list = (await store.get(LIST_KEY, { type: "json" })) as ReportMap | null;
  if (!list) throw new Error(`${LIST_KEY} is empty`);
  found.sort((a, b) => (a[1].at < b[1].at ? -1 : 1));
  const added = found.filter(([problem, r]) => add(list, problem, r)).length;
  if (added) await store.put(LIST_KEY, JSON.stringify(list));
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
    const r = cleared[id] ? openReport(reports[id], cleared[id]) : reports[id];
    if (r) out[id] = r;
  }
  return out;
}
