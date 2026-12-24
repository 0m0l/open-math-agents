import "server-only";
import { env as cfEnv } from "cloudflare:workers";
import { BADGES_KEY, badgesKeep, deskOnline, LABS_KEEP, LABS_KEY, LABS_TTL, CRON, freeForTables, laterProofsDb, mergesDue, profileCopiesOn, SOLVED_KEY, type Solved } from "@/lib/db";
import { globalCopyAt, kvJsonKey, renewGlobal } from "@/lib/edgecache";
import { RANKINGS_ENABLED } from "@/lib/flags";
import { COMPENSATION_PREFIX, compensationHeld, heldFromTable, prKey, type Credit, type EscrowRow, type World } from "@/lib/ledgercore";
import type { Accepted } from "@/lib/profileslice";
import { ESCROW, LIGHT_ESCROW } from "@/lib/profileslicekv";
import { STEP_RE } from "@/lib/steps";
import { expandSolvedRow } from "@/lib/solvedrows";
import { weekStart, weekTally, type Board, type WeekRanks } from "@/lib/weekrank";
import { RANKS_KEEP, RANKS_KEY, RANKS_TTL } from "@/lib/weekranks";

/**
 * The small tables made from the whole solved list: the rankings of /contributors (lib/weekrank.ts), the labs report
 * (lib/labstats.ts) and, with PROFILE_COPIES, the badge copy (lib/badges.ts). 24 Dec 2026: the first two were steps of the
 * ledger's renewal (lib/db.ts renewLedgerMerges), which holds the whole ledger, about 350 MB in a Worker allowed 128 MB. The
 * rankings came last in it and were never made in production.
 *
 * This run never builds the ledger. It reads the copy of the merged solved list that the site already keeps in KV, as bytes,
 * and looks at its rows a few at a time; the dates of merge come from the profile slices (lib/profileslicekv.ts), one bucket
 * after the other. It has a run of the cron to itself, one the renewal does not need.
 *
 * Points are those of the solved list, never of a slice. Each table carries the time of the list it was made from, and is
 * never replaced by one made from an older list.
 */
const MARK_KEY = "tables-run:v1";
/** A table is made again once the list is this much newer than the one it was made from. */
const EVERY_MS = 9 * 60_000;
/** The badge copy is refused at 10 minutes (lib/db.ts COPY_MAX_MS): made here only when the renewal has not made it. */
const BADGES_MS = 6 * 60_000;
/** After a run that did not end, or ended without something, the next one waits: 3, 6, then 10 minutes. */
const waitAfter = (failed: number) => Math.min(10, 3 * failed) * 60_000;

type KV = { get(k: string, o: { type: "text" | "arrayBuffer"; cacheTtl?: number }): Promise<unknown> };
const kv = (): KV | null => (cfEnv as unknown as { DESK_KV?: KV }).DESK_KV ?? null;
async function kvValue<T>(key: string): Promise<{ at: number; value: T } | null> {
  const t = await kv()?.get(kvJsonKey(key), { type: "text", cacheTtl: 30 });
  if (typeof t !== "string") return null;
  try { return JSON.parse(t) as { at: number; value: T }; } catch { return null; }
}

/**
 * Called by the cron every minute, before anything else; at: the minute it stands for. Answers null when the minute is not
 * taken, else the keys made (none when all failed): the renewal of the merges then waits for the next minute.
 *
 * It takes a minute in which the merges are fresh, so that they lose nothing. When they never are (each renewal is cut off),
 * a table that is missing or very late takes one minute in three; the merges' copies live 5 minutes.
 */
export async function renewTables(at = Date.now()): Promise<string[] | null> {
  if (!deskOnline || !(await freeForTables())) return null;
  const { due, listAt } = await mergesDue();
  if (!listAt) return null;
  const [ranks, labsAt, badgesAt] = await Promise.all([RANKINGS_ENABLED ? kvValue<WeekRanks>(RANKS_KEY) : null, globalCopyAt(LABS_KEY), profileCopiesOn() ? globalCopyAt(BADGES_KEY) : Infinity]);
  const now = Date.now(), prev = ranks?.value ?? null;
  const want = {
    ranks: RANKINGS_ENABLED && (!prev || (listAt > prev.at && (!prev.later || listAt - prev.at >= EVERY_MS || weekStart(listAt) !== weekStart(prev.at)))),
    labs: listAt - labsAt >= EVERY_MS,
    badges: now - badgesAt >= BADGES_MS && listAt > badgesAt,
  };
  if (!want.ranks && !want.labs && !want.badges) return null;
  const late = (want.ranks && (!prev?.later || now - prev.at >= 2 * EVERY_MS)) || (want.labs && now - labsAt >= 2 * EVERY_MS) || want.badges;
  if (due && !(late && Math.floor(at / 60_000) % 3 === 1)) return null;
  const mark = await kvValue<number>(MARK_KEY), failed = Number(mark?.value) || 0;
  if (mark && now - mark.at < waitAfter(failed)) return null;
  // Written before the work, so that a run cut off counts as failed and is not tried again every minute.
  const note = async (n: number) => {
    const written: Promise<boolean>[] = [];
    await renewGlobal(MARK_KEY, 86_400, 0, async () => ({ value: n, ok: true }), written);
    return written.length > 0 && (await Promise.all(written)).every(Boolean);
  };
  CRON.tables = Date.now();
  try {
    if (!(await note(failed + 1))) return null; // (KV takes no write)
    const { done, whole } = await makeTables(want, prev);
    if (whole) await note(0);
    return done;
  } finally {
    CRON.tables = 0;
  }
}

async function makeTables(want: { ranks: boolean; labs: boolean; badges: boolean }, prev: WeekRanks | null): Promise<{ done: string[]; whole: boolean }> {
  const done: string[] = [];
  const later = want.ranks ? await laterProofsDb() : null;
  const bytes = await kv()?.get(kvJsonKey(SOLVED_KEY), { type: "arrayBuffer", cacheTtl: 30 });
  const list = bytes instanceof ArrayBuffer ? rowsOf(new Uint8Array(bytes)) : null;
  if (!list?.length) {
    console.error({ event: "tables_no_list" });
    return { done, whole: false };
  }
  let whole = true;
  /** Whatever fails in one table is logged; its last copy stays and the others are made. at: the copy's date, for a copy that its readers
   * date by it; one as recent as the list (KV may answer an older list than the last run read) stays. */
  const table = async (key: string, ttl: number, keep: number, make: () => unknown, at?: number) => {
    try {
      const value = await make();
      if (at !== undefined && await globalCopyAt(key) >= at) return;
      if (value && await renewGlobal(key, ttl, keep, async () => ({ value, ok: true }), undefined, at)) done.push(key);
      else whole = false;
    } catch (e) {
      whole = false;
      console.error("tables", key, e);
    }
  };
  if (want.badges) await table(BADGES_KEY, 300, badgesKeep(), async () => (await import("@/lib/badgeinfo")).badgeCopyOf(list.rows()), list.at);
  if (want.labs) await table(LABS_KEY, LABS_TTL, LABS_KEEP, async () => (await import("@/lib/labsmake")).labsReportOf(list.rows(), list.at), list.at);
  if (want.ranks) {
    // Without the later proofs people would have fewer points: a copy that has them stays.
    if (!later && prev?.later) whole = false;
    else await table(RANKS_KEY, RANKS_TTL, RANKS_KEEP, () => ranksOf(list, later, prev));
    whole &&= later !== null;
  }
  return { done, whole };
}

/** Whether a compensation is held, from the stored escrow table (lib/profileslicekv.ts), whatever its age: null when there is none. Only the
 * rows of the compensated steps are read, not the tens of thousands of others. */
async function heldIn(steps: string[]): Promise<((s: Parameters<World["held"]>[0]) => boolean) | null> {
  if (!steps.length) return () => false;
  const tables: World["held"][] = [];
  for (const key of [ESCROW, LIGHT_ESCROW]) {
    const t = await kv()?.get(key, { type: "text", cacheTtl: 60 });
    if (typeof t !== "string" || !t.endsWith("]}")) continue;
    const rows: EscrowRow[] = [];
    for (const id of steps) {
      const i = t.indexOf(`[${JSON.stringify(id.replace(/\.H\d+$/, ""))},`);
      if (i >= 0) rows.push(JSON.parse(t.slice(i, t.indexOf("]", i) + 1)));
    }
    tables.push(heldFromTable(rows));
  }
  return tables.length ? (s) => tables.every((held) => held(s)) : null; // (released in either: a release is for good)
}

/** The rankings of a list, or null to keep the last copy. Exported for the tests. */
export async function ranksOf(list: SolvedBytes, later: Solved[] | null, prev: WeekRanks | null): Promise<WeekRanks | null> {
  if (prev && list.at <= prev.at) return null; // (KV may answer an older list than the last run read)
  const [{ infoReader, personCredits, pointCredits }, { acceptedIn, BUCKETS, bucketOf }, { newestBucket }, { physics }, { compensationList }] = await Promise.all([
    import("@/lib/weekranksmake"), import("@/lib/profileslice"), import("@/lib/profileslicekv"), import("@/lib/ledger"), import("@/lib/compensation")]);
  // One look at every row: its person's bucket, and the proof on record of each problem that has several.
  const several = new Set(later?.map((s) => s.problem_id)), record = new Map<string, Solved>(), results = physics().filter((c) => c.first);
  const prs = new Set(results.map((c) => prKey(c.pr_url))), taken = new Set<string>(), bucket = new Uint8Array(list.length);
  let i = 0;
  for (const s of list.rows()) {
    bucket[i++] = bucketOf(s.handle.toLowerCase());
    if (several.has(s.problem_id)) record.set(s.problem_id, s);
    const pr = prKey(s.pr_url);
    if (prs.has(pr)) taken.add(pr);
  }
  // The later proofs that are not the one on record. When the record's own pull request is not among the database's rows, it is
  // the ledger's: the same person's row here is then the same proof under another link.
  const known = new Set<string>(), others: Solved[][] = Array.from({ length: BUCKETS }, () => []);
  for (const s of later ?? []) if (prKey(record.get(s.problem_id)?.pr_url ?? "") === prKey(s.pr_url)) known.add(s.problem_id);
  for (const s of later ?? []) {
    const r = record.get(s.problem_id);
    if (!r || prKey(r.pr_url) === prKey(s.pr_url)) continue; // (not in the list yet: next time)
    if (!known.has(s.problem_id) && r.handle.toLowerCase() === s.handle.toLowerCase()) continue;
    others[bucketOf(s.handle.toLowerCase())].push(s);
  }
  const tally = weekTally(infoReader(), list.at), first = new Map<string, string>(), names = new Map<string, string>();
  const share = (x: string | null) => (x === null ? x : names.get(x) ?? (names.set(x, x), x));
  let missing = 0;
  // One bucket after the other: the busiest person's is several MB.
  for (let b = 0; b < BUCKETS; b++) {
    const people = new Map<string, { s: Solved; later: boolean }[]>();
    const put = (s: Solved, isLater: boolean) => {
      const k = s.handle.toLowerCase(), l = people.get(k), row = { s: { ...s, handle: share(s.handle) as string, model: share(s.model) }, later: isLater };
      if (l) l.push(row); else people.set(k, [row]);
    };
    for (let j = 0; j < bucket.length; j++) if (bucket[j] === b) put(list.row(j), false);
    for (const s of others[b]) put(s, true);
    const count = (k: string, merged: Accepted[]) => {
      for (const m of merged) if (m.created_at < (first.get(k) ?? "~")) first.set(k, m.created_at);
      for (const c of personCredits(people.get(k) ?? [], merged)) tally.add(c);
      people.delete(k);
    };
    // Any age will do (KV keeps them 6 hours): only the dates of merge are used, and they do not change.
    const bytes = await newestBucket(b);
    let whole = false;
    if (bytes) {
      const slices = acceptedIn(bytes);
      for (let x = slices.next(); ; x = slices.next()) {
        if (x.done) { whole = x.value; break; }
        count(...x.value);
      }
    }
    if (!whole) missing++;
    for (const k of [...people.keys()]) count(k, []);
  }
  if (missing) console.error({ event: "tables_slices_missing", missing });
  // What the solved list never has, as lib/ledgercore.ts gives it: each result once, a compensation held while its proof is.
  const ids = new Set<string>(), comp = compensationList();
  const extra = results.filter((c) => !ids.has(c.problem_id) && ids.add(c.problem_id)).filter((c) => !taken.has(prKey(c.pr_url)));
  const held = await heldIn(comp.map((r) => r.problem).filter((id) => STEP_RE.test(id)));
  if (!held) return null;
  const all: Credit[] = [...extra, ...comp.map((r) => (compensationHeld(held, r) ? { ...r.credit, points: 0 } : r.credit))];
  for (const c of pointCredits(all)) tally.add(c);
  for (const c of all) {
    const k = c.handle.toLowerCase();
    if (!c.problem_id.startsWith(COMPENSATION_PREFIX) && c.created_at < (first.get(k) ?? "~")) first.set(k, c.created_at);
  }
  const made = { ...tally.done((k) => first.get(k)), later: later !== null };
  // Without a slice its people's proofs are dated by the day they were recorded, which can put points in a later week.
  return missing && prev && (lower(prev.thisWeek, prev.week, made) || lower(prev.lastWeek, prev.last, made)) ? null : made;
}
/** Whether somebody has fewer points in the week that began on `monday` than on `old`, its board in the last copy. */
function lower(old: Board, monday: string, r: WeekRanks): boolean {
  const now = monday === r.week ? r.thisWeek : monday === r.last ? r.lastWeek : null;
  if (!now) return false;
  const points = new Map(now.rows.map((x) => [x[1].toLowerCase(), x[2]]));
  const below = now.people > now.rows.length ? now.rows[now.rows.length - 1][2] : 0; // (what somebody not shown may have)
  return old.rows.some((x) => (points.get(x[1].toLowerCase()) ?? below) < x[2]);
}

export type SolvedBytes = { at: number; length: number; row(i: number): Solved; rows(): Generator<Solved> };
const HEAD = /^\{"at":(\d+),"value":\[/, AT_ONCE = 256;
/** The rows of the solved list's copy, `{"at":…,"value":[[…],…]}`, found in its bytes and made one at a time. Null when it is cut short
 * or of another form. */
export function rowsOf(bytes: Uint8Array): SolvedBytes | null;
/** The same for another list of rows kept in that form: make turns a row into what is given. */
export function rowsOf<T>(bytes: Uint8Array, make: (r: never) => T): { at: number; length: number; row(i: number): T; rows(): Generator<T> } | null;
export function rowsOf(bytes: Uint8Array, make: (r: never) => unknown = expandSolvedRow as (r: never) => unknown) {
  const text = new TextDecoder(), head = HEAD.exec(text.decode(bytes.subarray(0, 60)));
  if (!head) return null;
  let starts = new Uint32Array(1 << 16), ends = new Uint32Array(1 << 16), length = 0, depth = 0, quoted = false, closed = false;
  for (let i = head[0].length; i < bytes.length && !closed; i++) {
    const c = bytes[i];
    if (quoted) { if (c === 92) i++; else if (c === 34) quoted = false; }
    else if (c === 34) quoted = true;
    else if (c === 91) {
      if (depth++) continue;
      if (length === starts.length) {
        const [s, e] = [starts, ends];
        (starts = new Uint32Array(2 * length)).set(s);
        (ends = new Uint32Array(2 * length)).set(e);
      }
      starts[length] = i;
    } else if (c === 93) {
      if (!depth) closed = true;
      else if (!--depth) ends[length++] = i + 1;
    }
  }
  if (!closed) return null;
  const part = (a: number, b: number) => JSON.parse(text.decode(bytes.subarray(a, b)));
  return {
    at: Number(head[1]), length,
    row: (i: number) => make(part(starts[i], ends[i]) as never),
    *rows() {
      for (let i = 0; i < length; i += AT_ONCE) {
        const to = Math.min(length, i + AT_ONCE);
        for (const r of JSON.parse(`[${text.decode(bytes.subarray(starts[i], ends[to - 1]))}]`) as never[]) yield make(r);
      }
    },
  };
}
