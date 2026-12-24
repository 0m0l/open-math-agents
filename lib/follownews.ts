import "server-only";
import { env } from "cloudflare:workers";
import { getProblem, resolveId, settledEntry } from "@/lib/catalog";
import { getSolvedWhere, getStepsNearOrNull, type Step } from "@/lib/db";
import { ask, followList } from "@/lib/follow";
import { domainProblem } from "@/lib/followdomain";
import { ACCEPTED_LIST, followed, pathsOf, type Followed, type FollowKind, type ReceiptRow, type ResultRow, type Sources } from "@/lib/followcore";
import { HANDLE_RE, ID_RE } from "@/lib/params";
import { parseStep } from "@/lib/steps";
import { getPrList } from "@/lib/submissions";
import { texPlain } from "@/lib/texplain";

/** What a page or a form names, as it is kept: a problem or step of the site (its physics, biology, computer science and chemistry pages too), or a GitHub name. null: neither. */
export function followTarget(kind: unknown, id: unknown): { kind: FollowKind; shown: string; target: string } | null {
  if (typeof id !== "string") return null;
  if (kind === "person") return HANDLE_RE.test(id) ? { kind, shown: id, target: id.toLowerCase() } : null;
  if (kind !== "problem" || !ID_RE.test(id)) return null;
  const at = resolveId(id) ?? id;
  let root: string | undefined = at;
  for (let i = 0; i < 12 && root && !getProblem(root) && !settledEntry(root); i++) root = parseStep(root)?.parent; // (a step: X.R1.H2 is a step of X)
  if (!root && domainProblem(at)) return { kind, shown: at, target: at };
  return root && (getProblem(root) || settledEntry(root)) ? { kind, shown: at, target: at } : null;
}

type Db = { prepare(sql: string): { bind(...a: unknown[]): { all<T>(): Promise<{ results: T[] }> } } };
/** ?1: the paths, as JSON. The latest 5 receipts of each (index sub_receipts_path), and where each file stands (primary key). */
export const RECEIPTS_SQL = `SELECT r.path, r.seq, r.handle, r.received_at AS at, q.state, q.updated_at AS decided
FROM json_each(?1) j CROSS JOIN sub_receipts r ON r.seq IN (SELECT x.seq FROM sub_receipts x WHERE x.path = j.value ORDER BY x.seq DESC LIMIT 5)
LEFT JOIN sub_queue q ON q.seq = r.seq`;
async function readReceipts(ids: string[]): Promise<ReceiptRow[]> {
  const db = (env as unknown as { SUBMISSIONS?: Db }).SUBMISSIONS;
  if (!db) throw new Error("no SUBMISSIONS binding");
  return (await db.prepare(RECEIPTS_SQL).bind(JSON.stringify(ids.flatMap(pathsOf))).all<ReceiptRow>()).results;
}

/** The steps under these problems, or null when the list could not be read. The whole list comes back when no copy is at hand as
 *  text: then it is gone through once. */
async function readSteps(ids: string[]): Promise<Step[] | null> {
  const want = new Set(ids), out = new Map<string, Step>(), seen = new Set<unknown>();
  for (const id of ids) {
    const rows = await getStepsNearOrNull(id);
    if (!rows) return null;
    if (seen.has(rows)) continue;
    seen.add(rows);
    for (const s of rows) if (want.has(s.parent)) out.set(s.id, s);
  }
  return [...out.values()];
}

async function part<T>(label: string, read: () => Promise<T | null>, ms = 8000): Promise<T | null> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    return await Promise.race([read(), new Promise<never>((_, no) => { timer = setTimeout(() => no(new Error("timeout")), ms); })]);
  } catch (e) {
    console.error("follow: part missing", label, e instanceof Error ? e.message : "error");
    return null;
  } finally {
    clearTimeout(timer);
  }
}

/** An id is shown as it is: only a title may hold TeX. */
export function followTitle(id: string): string {
  const title = getProblem(id)?.title ?? settledEntry(id)?.title ?? domainProblem(id)?.title;
  return title ? texPlain(title) : id;
}

export type FollowingPage = { since: string | null; rows: Followed[]; missing: string[] };
/** What the page shows; null when the list itself cannot be read. Seen is recorded only when nothing was missing. */
export async function readFollowing(session: string): Promise<FollowingPage | null> {
  const list = await followList(session);
  if (!list) return null;
  if (!list.items.length) return { since: list.since, rows: [], missing: [] };
  const ids = list.items.flatMap((f) => (f.kind === "problem" ? [f.target] : [])), set = new Set(ids);
  const people = new Set(list.items.flatMap((f) => (f.kind === "person" ? [f.target] : [])));
  const none = Promise.resolve([]);
  const [solved, prs, steps, receipts] = await Promise.all([
    part("solved", () => getSolvedWhere((id, handle) => set.has(id) || people.has(handle.toLowerCase()))),
    ids.length ? part("pull requests", async () => (await getPrList())?.prs ?? null) : none,
    ids.length ? part("steps", () => readSteps(ids)) : none,
    ids.length ? part("receipts", () => readReceipts(ids)) : none,
  ]);
  // (a problem of the catalogue has its proofs in the lists above)
  const results = ids.flatMap((id): ResultRow[] => getProblem(id) ? [] : domainProblem(id)?.results.map((r) => ({ id, by: r.by[0] ?? null, pr: r.pr, day: r.date, outcome: r.outcome })) ?? []);
  const src: Sources = { solved, prs, steps, receipts, results };
  const missing = [!solved && ACCEPTED_LIST, !prs && "open pull requests", !steps && "reductions", !receipts && "files sent through the site"].filter((x): x is string => !!x);
  if (!missing.length) await ask("follow_visit", { session });
  return { since: list.since, rows: followed(list.items, list.since, src, followTitle), missing };
}
