import "server-only";
import { env } from "cloudflare:workers";
import { sha256Hex, type AuthConfig, type StoredIdentity } from "@/lib/authcore";
import { cachedJSON, edgeCache, inBackground, joinFlight, jsonCacheRequest, type Flight } from "@/lib/edgecache";
import { deskAside, getLeaderboardRead, getProfileRead, getSolvedWhole, type Leader2, type Profile } from "@/lib/db";
import { pwTake } from "@/lib/passwordauth";
import { githubNameLimits } from "@/lib/passwordcore";
import { getPrList, submissionsOf, type PrList, type Submission } from "@/lib/submissions";
import { othersOf } from "@/lib/otherprs";
import type { OtherPr } from "@/lib/otherprs-core";
import { readSnapshot } from "@/lib/pending-snapshot";
import { PENDING_KEY, pendingKv } from "@/lib/pendingprs";
import { REPO } from "@/lib/site";
import { publicTokens } from "@/lib/tokenenv";
import { pathOf, recheckOf, roundFiles, type Facts, type Recheck, type RoundFiles } from "@/lib/waitcore";
import { boardNames, deskSide, factPaths, fillHours, githubFresh, NO_DESK, rankHistory, SITE_BUCKET, spellings, wholeByLedger, wholeProfile, type DeskSide, type RankHistory, type SiteHour, type SiteLine, type SiteMine } from "@/lib/workcore";

/**
 * What a signed-in person's own page reads (app/account/work, app/account/export; rules in lib/workcore.ts). Off unless
 * the Worker has ACCOUNT_WORK = "1" and sign-in itself is on (lib/auth.ts).
 *
 * Per visit, for one handle: the profile and the open pull request list (the reads of /a/<handle>, shared caches), the
 * leaderboard (shared), and one D1 query of the files this handle sent through the site (index sub_submissions_handle,
 * then sub_queue_submission: about 7 rows read per file ever sent, 71,462 rows and 0.39 s for the largest sender, 10,738 files), and their
 * desk sessions: one call of the desk's database (supabase/migrations/042_account_work.sql, 0.35 s for the largest name) and one
 * D1 query of the biology desk, and one of what their open pull requests wait for (FACTS_SQL, by primary key and index). Shared by
 * everyone and cached: the site queue's shape and its last 24 hours (10 minutes), the re-checks still to run (10 minutes; four small
 * files of main from GitHub's raw host, no API call), everyone's rank per day (6 hours).
 * The four reads that are one person's own are kept for 2 minutes in the data centre's cache (ownFor), so turning a page or
 * taking the file does not repeat them. GitHub is asked once a day per person at most while it answers, for the name
 * only, and never more than 5 times an hour (confirmName).
 *
 * Each part is read on its own and says when it is missing: one source down never takes the page with it. The page itself is
 * sent before any of this has answered (app/account/work/page.tsx), and the slow parts never hold back the others (readWorkSoon).
 */
export { workEnabled } from "@/lib/workflag";

/** late: not an answer yet, only the first view of the page (readWorkSoon); the whole one follows on the same page. */
export type Part<T> = { ok: true; value: T } | { ok: false; late?: true };
const PART_MS = 8_000;
export async function part<T>(label: string, read: () => Promise<T>, ms = PART_MS): Promise<Part<T>> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    const p = read();
    // (a read past its time finishes after the page, so the next visit finds it in the cache)
    inBackground(p.catch(() => undefined), `work ${label}`);
    const value = await Promise.race([p, new Promise<never>((_, no) => { timer = setTimeout(() => no(new Error("timeout")), ms); })]);
    return { ok: true, value };
  } catch (e) {
    console.error("work: part missing", label, e instanceof Error ? e.message : "error");
    return { ok: false };
  } finally {
    clearTimeout(timer);
  }
}

// --- whose name -----------------------------------------------------------------------------------------------------------
type Kv = { get(k: string, o: { type: "text"; cacheTtl?: number }): Promise<string | null>; put(k: string, v: string, o: { expirationTtl: number }): Promise<void> };
type OwnIdentity = StoredIdentity & { verified_at?: string | null; github_id?: string | null };
/** "yes": the name is still that account's. "changed": GitHub gives it another name, or has no such account. "unknown": GitHub did not say. */
export type NameAnswer = "yes" | "changed" | "unknown";
const DAY_S = 86_400;
/**
 * Whether the linked GitHub account still has the name it had. A login of the last 24 hours says so. After that the Worker asks GitHub
 * itself, by the account's permanent number, with nothing for the person to do: GET /user/<number> with the login application's
 * own id and secret (GitHub: public data only, 5,000 an hour of its own, none of the repository's budget). The answer is
 * kept 24 hours (a change one hour, no answer two minutes), under the number, in DESK_KV and in the data centre's cache (KV may
 * go on saying "nothing" for a minute after a write). It changes nothing about the login in the database: updated_at stays the
 * time of the person's own login, which is what linking and unlinking go by.
 *
 * Many visits at once: those of one isolate share one question; over all of them, at most 5 an hour are asked about one
 * account (counted in the database, before the question); and after a 403 or 429 nobody's name is asked for 5 minutes. A visit
 * that may not ask has no answer, so it shows nothing.
 */
export async function confirmName(ids: readonly OwnIdentity[], handle: string, cfg: AuthConfig, now = Date.now()): Promise<NameAnswer> {
  if (githubFresh(ids, now)) return "yes";
  const id = ids.find((i) => i.provider === "github")?.github_id ?? "", app = cfg.providers.find((p) => p.id === "github");
  if (!/^[1-9]\d{0,19}$/.test(id) || !app) return "unknown";
  const judge = (login: Login): NameAnswer => (login === undefined ? "unknown" : login?.toLowerCase() === handle.toLowerCase() ? "yes" : "changed");
  for (const read of [nearName, kvName]) {
    const kept = await read(id).catch(() => null); // (unreadable: as if there were none)
    const said = kept && judge(kept.login);
    if (said && now - kept.at < 1000 * (said === "yes" ? DAY_S : said === "changed" ? 3600 : 120)) return said;
  }
  return judge(await askName(id, app, cfg.secret, now));
}

/** undefined: no answer. null: no such account. */
type Login = string | null | undefined;
type Kept = { login?: string | null; at: number };
const nameKv = () => (env as unknown as { DESK_KV?: Kv }).DESK_KV;
const nameKey = (id: string) => `account-name:v1:${id}`;
const nameRequest = async (id: string) => jsonCacheRequest(`account-name:v1:${await sha256Hex(id)}`);

/** The answer kept for this number, in the data centre's cache and in KV. */
const nearName = async (id: string) => ((await (await edgeCache()?.match(await nameRequest(id)))?.json()) ?? null) as Kept | null;
const kvName = async (id: string) => JSON.parse((await nameKv()?.get(nameKey(id), { type: "text", cacheTtl: 60 })) ?? "null") as Kept | null;
async function keepName(id: string, kept: Kept): Promise<void> {
  const text = JSON.stringify(kept);
  await Promise.all([
    nameKv()?.put(nameKey(id), text, { expirationTtl: DAY_S }).catch(() => undefined),
    // (an hour: past it, KV has long had the answer)
    nameRequest(id).then((r) => edgeCache()?.put(r, new Response(text, { headers: { "Content-Type": "application/json", "Cache-Control": "public, max-age=3600" } }))).catch(() => undefined),
  ]);
}

/** After a 403 or 429 nobody's name is asked for this long: at once in this isolate, within about a minute in the others (KV). */
const PAUSE_S = 300, PAUSE_KEY = "account-name-pause:v1";
export const namePause = { until: 0 };
async function namePaused(now: number): Promise<boolean> {
  if (namePause.until <= now) {
    const until = Number(await nameKv()?.get(PAUSE_KEY, { type: "text", cacheTtl: 60 }).catch(() => null));
    if (until > now && until <= now + PAUSE_S * 1000) namePause.until = until;
  }
  return namePause.until > now;
}

const ASKING = new Map<string, Flight>();
async function askName(id: string, app: { clientId: string; clientSecret: string }, secret: string, now: number): Promise<Login> {
  const running = joinFlight(ASKING, id, () => askName(id, app, secret, now));
  if (running) return running;
  const flight: Flight = { p: askGitHub(id, app, secret, now), at: Date.now() };
  ASKING.set(id, flight);
  try {
    return (await flight.p) as Login;
  } finally {
    if (ASKING.get(id) === flight) ASKING.delete(id);
  }
}

async function askGitHub(id: string, app: { clientId: string; clientSecret: string }, secret: string, now: number): Promise<Login> {
  // Refused here, nothing is kept: an answer that another visit is getting must not be written over. A count that cannot be
  // taken is a refusal too.
  if ((await namePaused(now)) || (await pwTake(githubNameLimits(secret, id)))) return undefined;
  let login: Login;
  try {
    const r = await fetch(`https://api.github.com/user/${id}`, {
      headers: { Authorization: `Basic ${btoa(`${app.clientId}:${app.clientSecret}`)}`, Accept: "application/vnd.github+json", "User-Agent": "lefttosolve.com" },
      redirect: "manual", signal: AbortSignal.timeout(5_000),
    });
    if (r.status === 404) login = null;
    else if (r.ok) {
      const u = (await r.json()) as { id?: unknown; login?: unknown } | null;
      if (String(u?.id) === id && typeof u?.login === "string" && u.login) login = u.login;
    } else {
      console.error("work: GitHub did not confirm a name", r.status);
      if (r.status === 403 || r.status === 429) {
        namePause.until = now + PAUSE_S * 1000;
        await nameKv()?.put(PAUSE_KEY, String(namePause.until), { expirationTtl: PAUSE_S }).catch(() => undefined);
      }
    }
  } catch {
    console.error("work: GitHub did not confirm a name");
  }
  await keepName(id, { login, at: now });
  return login;
}

// --- one person's own reads ---------------------------------------------------------------------------------------------
const OWN_S = 120;
/**
 * One person's read, kept 2 minutes in this data centre's cache only (not in KV; not in memory, where a large sender's list
 * would push the site's shared values out). The key is a hash of the account's own random id, which no page or answer ever
 * gives, so nobody can ask for it; a failed read is never kept.
 */
async function ownFor<T>(what: string, account: string, about: string, read: () => Promise<T>): Promise<T> {
  const cache = edgeCache(), req = jsonCacheRequest(`work-own:v1:${await sha256Hex(JSON.stringify([what, account, about]))}`);
  const kept = await cache?.match(req).then((r) => r?.json() as Promise<{ at: number; value: T }> | undefined).catch(() => undefined);
  if (kept && Date.now() - kept.at < OWN_S * 1000) return kept.value;
  const value = await read();
  if (cache) inBackground(cache.put(req, new Response(JSON.stringify({ at: Date.now(), value }), { headers: { "Content-Type": "application/json", "Cache-Control": `public, max-age=${OWN_S}` } })).catch(() => undefined), "work own put");
  return value;
}

type Db = { prepare(sql: string): { bind(...a: unknown[]): { all<T>(): Promise<{ results: T[] }> } } };
const bound = () => env as unknown as { SUBMISSIONS?: Db; BIO_DESK_DB?: Db };
const db = (): Db => {
  const d = bound().SUBMISSIONS;
  if (!d) throw new Error("no SUBMISSIONS binding");
  return d;
};

/** The most files listed: the ones waiting first, then the latest. The largest sender of 23 Dec 2026 had 10,738. */
export const MINE_ROWS = 20_000;
/** One statement: this handle's files are walked once. k: "n" how many per state and credit (seq is the count), "f" each file. */
export const MINE_SQL = `WITH mine AS MATERIALIZED (
  SELECT q.seq, q.state, q.credit, q.reason, q.landed_at, q.updated_at, s.received_at FROM sub_submissions s
  CROSS JOIN sub_queue q ON q.submission = s.id WHERE s.handle = ?1 COLLATE NOCASE)
SELECT 'n' AS k, COUNT(*) AS seq, state, credit, NULL AS reason, NULL AS received, NULL AS decided, NULL AS path FROM mine GROUP BY state, credit
UNION ALL SELECT 'f', w.seq, w.state, w.credit, CASE WHEN w.state IN ('landed', 'accepted') THEN NULL ELSE substr(w.reason, 1, 300) END, w.received_at,
  CASE WHEN w.state IN ('landed', 'accepted') THEN w.landed_at WHEN w.state = 'rejected' THEN w.updated_at END, r.path
  FROM (SELECT * FROM mine ORDER BY state NOT IN ('queued', 'claimed'), seq DESC LIMIT ${MINE_ROWS}) w LEFT JOIN sub_receipts r ON r.seq = w.seq`;
type Row = { k: string; seq: number; state: string; credit: string | null; reason: string | null; received: string | null; decided: string | null; path: string | null };

const CREDITS = ["owed", "held", "withheld", "refused"] as const;
export function siteMine(rows: Row[]): SiteMine {
  const out: SiteMine = { counts: { waiting: 0, landed: 0, rejected: 0, parked: 0, owed: 0, held: 0, withheld: 0, refused: 0 }, waiting: [], parked: [], rejected: [], landed: [], cut: false, landedMinutes: [] };
  const kind = (s: string) => (s === "queued" || s === "claimed" ? "waiting" : s === "landed" || s === "accepted" ? "landed" : s === "rejected" ? "rejected" : "parked");
  const took: [string, number][] = [];
  let total = 0, listed = 0;
  for (const r of rows) {
    const key = kind(r.state);
    if (r.k === "n") {
      total += r.seq;
      out.counts[key] += r.seq;
      const c = CREDITS.find((x) => x === r.credit);
      if (c && key === "landed") out.counts[c] += r.seq;
      continue;
    }
    listed++;
    const f = { seq: r.seq, path: r.path ?? "", at: r.received ?? "", reason: r.reason };
    if (key === "landed") {
      out.landed.push({ ...f, at: r.decided ?? f.at, credit: r.credit ?? "" });
      const m = (Date.parse(r.decided ?? "") - Date.parse(f.at)) / 60_000;
      if (m >= 0) took.push([r.decided!, m]);
    } else if (key === "rejected") out.rejected.push({ ...f, decided: r.decided ?? "" });
    else out[key].push(r.state === "claimed" ? { ...f, busy: true } : f);
  }
  out.cut = listed < total;
  out.waiting.sort((a, b) => a.seq - b.seq);
  out.landed.sort((a, b) => b.at.localeCompare(a.at) || b.seq - a.seq);
  out.rejected.sort((a, b) => b.decided.localeCompare(a.decided) || b.seq - a.seq);
  out.landedMinutes = took.sort((a, b) => b[0].localeCompare(a[0])).slice(0, 300).map((x) => x[1]); // (the latest 300)
  return out;
}
const readMine = async (handle: string) => siteMine((await db().prepare(MINE_SQL).bind(handle).all<Row>()).results);

/** The waiting files of the site per block of receipt numbers. */
export const LINE_SQL = `SELECT seq / ${SITE_BUCKET} AS b, COUNT(*) AS n FROM sub_queue WHERE state = ?1 GROUP BY 1 ORDER BY 1`;
const readLine = () => cachedJSON<SiteLine>("work-site-line:v1", 600, async () => {
  const { results } = await db().prepare(LINE_SQL).bind("queued").all<{ b: number; n: number }>();
  return { buckets: results.map((r): [number, number] => [r.b, r.n]), total: results.reduce((a, r) => a + r.n, 0) };
}, { staleFor: 1800, global: true });

export const HOURS_SQL = `SELECT 'l' AS k, substr(landed_at, 1, 13) AS hour, COUNT(*) AS n FROM sub_queue WHERE state IN ('landed', 'accepted') AND landed_at >= ?1 GROUP BY 2
UNION ALL SELECT 'r', substr(updated_at, 1, 13), COUNT(*) FROM sub_queue WHERE state = 'rejected' AND updated_at >= ?1 GROUP BY 2`;
const readHours = () => cachedJSON<SiteHour[]>("work-site-hours:v1", 600, async () => {
  const now = Date.now(), from = new Date((Math.floor(now / 3600_000) - 24) * 3600_000).toISOString();
  const { results } = await db().prepare(HOURS_SQL).bind(from).all<{ k: string; hour: string; n: number }>();
  const by = new Map<string, SiteHour>();
  for (const r of results) {
    const h = by.get(r.hour) ?? { hour: r.hour, landed: 0, rejected: 0 };
    h[r.k === "l" ? "landed" : "rejected"] += r.n;
    by.set(r.hour, h);
  }
  return fillHours([...by.values()], now);
}, { staleFor: 1800, global: true });

// --- what an open pull request waits for (lib/waitcore.ts) -----------------------------------------------------------------
/** After a refusal this isolate asks GitHub nothing for 5 minutes, however many people open their page. */
export const rawPause = { until: 0 };
const raw = async (name: string) => {
  const r = await fetch(`https://raw.githubusercontent.com/${REPO}/main/.github/${name}`, { signal: AbortSignal.timeout(5000) });
  if (!r.ok) throw new Error(`github raw ${r.status}`);
  return r.text();
};
/** The files that steer the re-checks, as they are on main: asked at most every 10 minutes for everyone; while GitHub refuses, the last copy answers for 6 hours. */
const readRound = () => cachedJSON<RoundFiles>("work-round-files:v1", 600, async () => {
  if (Date.now() < rawPause.until) throw new Error("GitHub refused a moment ago");
  try {
    const [round, first, large, heavy] = await Promise.all(["batch-check-round", "batch-check-first.tsv", "batch-check-large.tsv", "batch-check-heavy.tsv"].map(raw));
    return roundFiles(round, first, large, heavy);
  } catch (e) {
    rawPause.until = Date.now() + 5 * 60_000;
    throw e;
  }
}, { staleFor: 6 * 3600, global: true });

/** main_files keeps the rows of files that left main and of a load in progress: only this load is main (lib/submitstore.ts). */
const LIVE = "load_gen = (SELECT load_gen FROM main_sync WHERE k = 1)";
/** Of the paths of ?1 (JSON), those on main (lib/mainindex.ts main_files, by its primary key). */
export const ON_MAIN_SQL = `SELECT path FROM main_files WHERE path IN (SELECT value FROM json_each(?1)) AND ${LIVE}`;
/** ok: its check passed on its version now, or the merger already took that version (tools/pending_states.py passed_checks). */
type DeskItem = { pr?: number; ok?: boolean };
async function readRecheck(): Promise<Recheck> {
  // (outside the cached part: getPrList keeps its own copies)
  return cachedJSON<Recheck>("work-recheck:v1", 600, async () => {
    const kv = pendingKv();
    const [list, files, desk] = await Promise.all([getPrList(), readRound(), kv && readSnapshot<DeskItem, "items", { at: string; items: DeskItem[] }>(kv, PENDING_KEY, "items")]);
    if (!list || !desk) throw new Error("no list");
    const paths = [...new Set(list.prs.filter((p) => !p.st).map(pathOf))], onMain = new Set<string>();
    // (four questions at a time: one after the other, each waited for the way to the database and back)
    for (let i = 0; i < paths.length; i += 20_000) {
      const four = await Promise.all([0, 5000, 10_000, 15_000].filter((k) => i + k < paths.length).map((k) => db().prepare(ON_MAIN_SQL).bind(JSON.stringify(paths.slice(i + k, i + k + 5000))).all<{ path: string }>()));
      for (const { results } of four) for (const r of results) onMain.add(r.path);
    }
    return recheckOf(list, files, new Set(desk.items.flatMap((r) => (r.ok && r.pr ? [r.pr] : []))), onMain);
  }, { staleFor: 1800, global: true });
}

/** One person's: ?1 paths to find on main, ?2 paths to find waiting in the site's queue, ?3 the handle, ?4 how recent the copy of main must be to say that a path is not there. */
export const FACTS_SQL = `SELECT 'm' AS k, path, NULL AS seq, NULL AS at, NULL AS own FROM main_files WHERE path IN (SELECT value FROM json_each(?1)) AND ${LIVE}
UNION ALL SELECT 'r', r.path, r.seq, r.received_at, r.handle = ?3 COLLATE NOCASE FROM sub_receipts r CROSS JOIN sub_queue q ON q.seq = r.seq
  WHERE r.path IN (SELECT value FROM json_each(?2)) AND q.state IN ('queued', 'claimed')
UNION ALL SELECT 's', '', NULL, NULL, NULL FROM main_sync WHERE k = 1 AND pending IS NULL AND commit_sha <> '' AND observed_at > ?4`;
type FactRow = { k: string; path: string; seq: number | null; at: string | null; own: number | null };
export function factsFrom(rows: FactRow[]): Facts {
  return {
    onMain: rows.filter((r) => r.k === "m").map((r) => r.path), sure: rows.some((r) => r.k === "s"),
    receipts: rows.filter((r) => r.k === "r").map((r) => ({ path: r.path, seq: r.seq!, at: r.at ?? "", own: !!r.own })).sort((a, b) => a.seq - b.seq),
  };
}
async function readFacts(handle: string, account: string): Promise<Facts> {
  const list = await getPrList(), low = handle.toLowerCase();
  const { main, site } = factPaths(list?.prs.filter((p) => p.by.toLowerCase() === low) ?? []);
  if (!main.length) return { onMain: [], sure: false, receipts: [] };
  return ownFor("facts", account, `${handle} ${list!.at}`, async () => factsFrom((await db().prepare(FACTS_SQL)
    .bind(JSON.stringify(main), JSON.stringify(site), handle, new Date(Date.now() - 30 * 60_000).toISOString()).all<FactRow>()).results));
}

// The shared list behind every profile page; its ranks per day are computed once for everyone. Never from a list read in part: kept 6 hours,
// it would show people below their place. The copy of before is shown instead (staleFor). v2: with everyone's points (a copy kept as v1 has none, and would leave them unknown for up to 6 hours).
const readRanks = () => cachedJSON<RankHistory>("work-ranks:v2", 6 * 3600, async () => {
  const all = await getSolvedWhole();
  if (!all) throw new Error("solved list read in part");
  return rankHistory(all, Date.now());
}, { staleFor: 24 * 3600, global: true });

export type TokenRow = { problem: string; model: string; input: number; output: number; at: number };
async function readTokens(handle: string): Promise<TokenRow[]> {
  const { results } = await db().prepare("SELECT problem, model, input, output, at FROM public_tokens_v1 WHERE handle = ?1 AND model != 'withdraw' ORDER BY at DESC LIMIT 1000")
    .bind(handle.toLowerCase()).all<TokenRow>();
  return results;
}

/** The sessions of the biology desk, which has a database of its own (lib/deskd1.ts): the same shape as oma_work_desk. ?1: the
 * spellings as JSON, ?2: 15 minutes ago, ?3: 60 days ago (milliseconds). */
const BIO_STATE = "CASE WHEN status <> 'active' THEN status WHEN beat_at > ?2 THEN 'open' ELSE 'silent' END";
export const BIO_SQL = `WITH mine AS MATERIALIZED (SELECT problem_id, agent, role, status, reason, points, created_at, beat_at, ended_at, ${BIO_STATE} AS state
  FROM oma_desk_leases WHERE handle IN (SELECT value FROM json_each(?1)))
SELECT json_object(
  'counts', json((SELECT json_group_object(state, n) FROM (SELECT state, COUNT(*) AS n FROM mine GROUP BY 1))),
  'hours', (SELECT ROUND(COALESCE(SUM(MAX(0, CASE WHEN status IN ('released', 'submitted') THEN COALESCE(ended_at, beat_at) ELSE beat_at END - created_at)), 0) / 3600000.0, 1) FROM mine),
  'first', (SELECT MIN(created_at) FROM mine),
  'days', json((SELECT json_group_array(json_array(day, n, sent)) FROM (SELECT date(created_at / 1000, 'unixepoch') AS day, COUNT(*) AS n, SUM(state = 'submitted') AS sent FROM mine WHERE created_at > ?3 GROUP BY 1 ORDER BY 1))),
  'rows', json((SELECT json_group_array(json_object('problem', problem_id, 'agent', agent, 'role', role, 'state', state, 'reason', substr(reason, 1, 300), 'points', points, 'at', created_at, 'beat', beat_at, 'ended', ended_at))
    FROM (SELECT * FROM mine ORDER BY created_at DESC LIMIT 200)))) AS j`;
async function readBio(names: string[]): Promise<DeskSide> {
  const d = bound().BIO_DESK_DB;
  if (!d) return NO_DESK; // (one desk for both: everything is in the other answer)
  const now = Date.now();
  const { results } = await d.prepare(BIO_SQL).bind(JSON.stringify(names), now - 15 * 60_000, now - 60 * 86_400_000).all<{ j: string }>();
  return deskSide(JSON.parse(results[0].j), "biology");
}
// (outside the desk's breaker, lib/db.ts deskAside: a slow answer here never pauses anyone's claims, and a paused desk is not asked)
const readDesk = async (names: string[]) => deskSide(await deskAside("work_desk", { names }, 4000), "mathematics");

/** complete: false when the desk or the ledger did not answer and `value` is only what the other one knows. */
export type Work = {
  handle: string;
  at: number;
  profile: Part<{ value: Profile | null; complete: boolean }>;
  board: Part<{ rows: Leader2[]; complete: boolean }>;
  subs: Part<{ items: Submission[]; ledger: boolean }>;
  list: Part<PrList>;
  mine: Part<SiteMine>;
  line: Part<SiteLine>;
  hours: Part<SiteHour[]>;
  recheck: Part<Recheck>;
  facts: Part<Facts>;
  ranks: Part<RankHistory>;
  tokens: Part<TokenRow[]>;
  desk: Part<DeskSide>;
  bio: Part<DeskSide>;
  /** Open pull requests whose title is no problem id ("Physics result: <id>", proposals, notes...), from the same stored list as /a/<handle>. */
  others: Part<OtherPr[]>;
};

/**
 * The copies that are the same for everyone (the queue list, the board, the ranks, the site queue, the re-checks), asked for
 * while the session is still being checked: they do not depend on who is there, and readWork finds them there or under way.
 */
export function warmWork(): void {
  for (const read of [getPrList, () => getLeaderboardRead(), readRanks, readLine, readHours, readRecheck]) inBackground(read().catch(() => undefined), "work warm");
}

/** What the page is for: nobody is shown a page without these, or without their having failed. */
const FIRST: ReadonlySet<string> = new Set(["profile", "board", "list", "mine", "subs"]);
/** How long after them the other parts may still arrive in the first view. */
const SOON_MS = 300;
/**
 * The same reads for a page that need not wait for the slowest: `soon` has the parts above and whatever else has come by
 * then, the others marked `late`; `whole()` waits for these too, asks nothing a second time and is what readWork gives.
 */
export function readWorkSoon(handle: string, account: string): { soon: Promise<Work>; whole: () => Promise<Work> } {
  const asked = new Map<string, Promise<Part<unknown>>>();
  let left = FIRST.size, main = () => {};
  const over = new Promise<void>((ok) => { main = ok; }).then(() => new Promise<void>((ok) => { setTimeout(ok, SOON_MS); }));
  const once: typeof part = <T>(label: string, read: () => Promise<T>, ms?: number) => {
    let p = asked.get(label) as Promise<Part<T>> | undefined;
    if (!p) {
      asked.set(label, p = part(label, read, ms));
      if (FIRST.has(label)) p.then(() => { if (--left === 0) main(); });
    }
    return p;
  };
  const soon: typeof part = async <T>(label: string, read: () => Promise<T>, ms?: number) => {
    const p = once(label, read, ms);
    if (!FIRST.has(label)) return Promise.race([p, over.then((): Part<T> => ({ ok: false, late: true }))]);
    const r = await p;
    return label === "profile" && r.ok ? { ok: true, value: { ...r.value } } : r; // (readWork marks it: each view has its own)
  };
  return { soon: readWork(handle, account, soon, once), whole: () => readWork(handle, account, once) };
}
export const isLate = (w: Work) => Object.values(w).some((p) => (p as { late?: true } | null)?.late === true);

/** account: the signed-in account's id, only to keep its own reads for 2 minutes. wait: how the spellings wait for the ranks:
 * the desk is asked once for both views, so never under fewer names because the ranks were late. */
export async function readWork(handle: string, account: string, read = part, wait = read): Promise<Work> {
  const part = read;
  // GitHub gives the name as its owner spells it; the desk keeps it as it was typed there. The credits are read under the
  // board's spelling with the most points; not on the board, under the one they were given to, else GitHub's, then in lower case.
  const boardP = part("board", async () => { const r = await getLeaderboardRead(); return { rows: r.value, complete: r.ok }; });
  const ranksP = part("ranks", readRanks);
  const low = handle.toLowerCase();
  // (the board stops at 500 people: the spellings of the others come from the credited proofs)
  const credited = (wait === read ? ranksP : wait("ranks", readRanks)).then((r) => (r.ok ? r.value.names[low] ?? [] : []));
  const namesP = Promise.all([boardP, credited]).then(([b, c]) => spellings(handle, [...(b.ok ? b.value.rows.map((r) => r.handle) : []), ...c]));
  // The pull requests wait for the profile below (the same slice of the ledger, already read) and for nothing else: the list is
  // the copy that this isolate has or is reading.
  const subsP = boardP.then(() => profileP).then((profile) => part("subs", async () => {
    const r = await submissionsOf(handle, profile.ok ? profile.value.value : null, "profile");
    return { items: r.items, ledger: r.ledgerAvailable };
  }));
  const profileP = part("profile", async () => {
    const b = await boardP;
    const name = (b.ok ? boardNames(handle, b.value.rows)[0]?.handle : null) ?? (await credited)[0] ?? handle;
    let r = await getProfileRead(name);
    if (!r.value?.solutions.length && name !== low) {
      const o = await getProfileRead(low);
      if (o.value && (o.value.solutions.length > 0 || o.value.claims > (r.value?.claims ?? 0))) r = o;
    }
    return { value: r.value, complete: r.ok };
  });
  const [profile, board, list, mine, line, hours, recheck, facts, tokens, desk, bio, others] = await Promise.all([
    profileP,
    boardP,
    part("list", async () => { const l = await getPrList(); if (!l) throw new Error("no list"); return l; }),
    part("mine", () => ownFor("mine", account, handle, () => readMine(handle))),
    part("line", readLine),
    part("hours", readHours),
    part("recheck", readRecheck),
    part("facts", () => readFacts(handle, account)),
    part("tokens", () => publicTokensReady(handle)),
    part("desk", async () => { const names = await namesP; return ownFor("desk", account, names.join(" "), () => readDesk(names)); }),
    part("bio", async () => { const names = await namesP; return ownFor("bio", account, names.join(" "), () => readBio(names)); }),
    part("others", async () => { const f = await othersOf(handle); if (!f) throw new Error("no list"); return f.rows; }),
  ]);
  const subs = await subsP;
  const ranks = await ranksP;
  if (profile.ok && !wholeProfile(profile.value.value, desk.ok ? desk.value : null))
    profile.value.complete = wholeByLedger(profile.value.complete, profile.value.value, handle, ranks.ok ? ranks.value : null);
  return { handle, at: Date.now(), profile, board, subs, list, mine, line, hours, recheck, facts, ranks, tokens, desk, bio, others };
}

/** The table is created by the first report (lib/tokenusage.ts): none yet is an empty list, not a missing part. */
async function publicTokensReady(handle: string): Promise<TokenRow[]> {
  publicTokens();
  try {
    return await readTokens(handle);
  } catch (e) {
    if (/no such table/i.test(String(e))) return [];
    throw e;
  }
}
