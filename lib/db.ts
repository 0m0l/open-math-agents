import "server-only";
import { createHash } from "node:crypto";
import { env as cfEnv } from "cloudflare:workers";
import * as cfWorkers from "cloudflare:workers";
import type { Mate, TeamNote } from "@/lib/collab";
import { cachedIfOk, cachedJSON, inBackground, joinFlight, jsonCacheRequest, kvJsonKey, sharedCopy, sharedText, type Flight, type SharedText } from "@/lib/edgecache";
import type { BadgeCopy } from "@/lib/badges";
import type { LabsReport } from "@/lib/labstats";
import { isLiveCopy, type LiveCopy } from "@/lib/livecopy";
import { holdsId, nearKey, nearObjects, nearRows, pickRows } from "@/lib/nearrows";
import { trimHypothesisTail } from "@/lib/auditstatic";
import { snapshotTouchesStep, expandStepRow, type StepRow } from "@/lib/steps";
import { firstSolution, compactSolvedList, expandSolvedList, expandSolvedSnapshot, type SolvedRow } from "@/lib/solvedrows";
import { bioLeaseId, d1Api, d1CreditBatch, D1Refused, isBioLease, type D1Like } from "@/lib/deskd1";
import { stageCredit, type CreditWrite, type CreditResult } from "@/lib/creditbatch";
import { biologyProblem } from "@/lib/biology";
import { LIST_KEY as ELSEWHERE_KEY, addReport, saveReport, type Cleared, type ElsewhereReport, type Report, type ReportKV } from "@/lib/elsewherestore";
import { globalCopyAt, renewGlobal } from "@/lib/edgecache";
import { idSet, NOREPEAT_DAYS, NOREPEAT_OFF_KEY, noRepeatOn, RELEASED_MAX, STALE, type NoRepeat } from "@/lib/norepeat";

/** Coordination desk client. Every call goes through one Postgres function, oma_api, which checks
 * OMA_DB_SECRET server-side (see supabase/migrations/002_api_gate.sql). The Supabase key only
 * opens PostgREST; without the secret it can do nothing.
 * Without env vars the desk is "offline": catalogue and search work, live counts read as zero. */
const URL_ = process.env.SUPABASE_URL;
const KEY = process.env.SUPABASE_PUBLISHABLE_KEY ?? process.env.SUPABASE_SERVICE_ROLE_KEY;
const SECRET = process.env.OMA_DB_SECRET;

const SUPABASE = Boolean(URL_ && KEY && SECRET);
/** The private biology preview has no Supabase: its desk runs on its own D1 database (binding DESK_DB, lib/deskd1.ts).
 * Production has no DESK_DB binding, so nothing changes there. */
function deskDb(): D1Like | null {
  if (SUPABASE) return null;
  try {
    return ((cfEnv as unknown as { DESK_DB?: D1Like }).DESK_DB) ?? null;
  } catch {
    return null;
  }
}
export const deskOnline = SUPABASE || Boolean(deskDb());

/**
 * Biology's own desk (launch, 9 Dec; docs/biology-desk-launch.md): with a BIO_DESK_DB binding (a D1 database of its own,
 * lts-bio-desk in production), every desk call about a biology problem or a biology lease goes there, never to Supabase,
 * and has its own circuit breaker and its own cached reads: the mathematics desk's load (tens of thousands of pull
 * requests, an overloaded Supabase, its breaker open) cannot slow biology down or fail it, and biology's agents put no
 * load on Supabase. A call is biology's when its lease is a biology lease (version 8, lib/deskd1.ts bioLeaseId) or its
 * problem is a biology problem (lib/biology.ts). Without the binding nothing changes: biology shares the main desk.
 */
export type DeskScope = "main" | "bio";
function bioDb(): D1Like | null {
  try {
    return ((cfEnv as unknown as { BIO_DESK_DB?: D1Like }).BIO_DESK_DB) ?? null;
  } catch {
    return null;
  }
}
export const bioDeskBound = Boolean(bioDb());
/** The desk a call goes to (always "main" without the biology binding). */
export function deskScopeOf(args: Record<string, unknown>, explicit?: DeskScope): DeskScope {
  if (!bioDeskBound) return "main";
  if (explicit) return explicit;
  if (typeof args.lease === "string" && isBioLease(args.lease)) return "bio";
  if (typeof args.problem === "string" && biologyProblem(args.problem)) return "bio";
  return "main";
}
/** Optional Postgres routes. Missing flags retain auto-detection for other deployments. */
export function postgresRouteOff(scope: DeskScope, feature: "SWARM" | "TELEMETRY"): boolean {
  if (scope !== "main" || !SUPABASE) return false;
  const settings = cfEnv as unknown as { OMA_SUPABASE_SWARM?: string; OMA_SUPABASE_TELEMETRY?: string };
  return (feature === "SWARM" ? settings?.OMA_SUPABASE_SWARM : settings?.OMA_SUPABASE_TELEMETRY) === "0";
}
/** Whether a desk is configured: biology's is the main one unless it has its own. */
export const deskOnlineFor = (scope: DeskScope) => (scope === "bio" && bioDeskBound) || deskOnline;

// Circuit breaker: after a timeout or a 5xx, this Worker instance stops calling the database for a while, so an
// overloaded database gets room to recover instead of a pile of waiting requests, and pages answer at once (cached or
// empty values). Two of them: failed reads (pages refresh with a 1 s budget, and have a last good value to fall back
// on) pause reads for 30 s or more but not the agents' writes; failed writes pause both, writes for 30 s or more.
// The state is also shared with every other instance of the data centre (a marker in its Cache API), so one failure
// pauses the whole data centre instead of costing each of its instances its own timed-out call.
// During a long outage the pauses grow (30 s, 1, 2, 4 min, then 5 min) and only one call per data centre probes the
// database when a pause ends; the others fail at once instead of each waiting for its own timeout (that waiting made
// 1 to 10% of requests take 8 s while the database was down).
type Breaker = { reads: number; writes: number; streak: number; recent: number[]; key: string };
const breaker = (key: string): Breaker => ({ reads: 0, writes: 0, streak: 0, recent: [], key });
// One per desk: a Supabase outage pauses the mathematics desk only, a D1 outage of the biology desk pauses biology only.
const BREAKERS: Record<DeskScope, Breaker> = { main: breaker("__desk_down"), bio: breaker("__desk_down_bio") };
// One slow call is not an outage: the breaker opens only after TRIP_FAILS failures within TRIP_WINDOW_MS in this
// instance (29 Nov: a single read over its 1 s budget paused every agent call of the data centre for 2 minutes, which
// agents and sponsors saw as the site going down and coming back several times an hour).
const TRIP_FAILS = 3;
const TRIP_WINDOW_MS = 30_000;
export const deskDown = (scope: DeskScope = "main") => {
  const b = BREAKERS[bioDeskBound ? scope : "main"];
  return Date.now() < Math.max(b.reads, b.writes);
};

/** Thrown when the database cannot answer (breaker open, timeout, 5xx): API routes answer 503 with Retry-After. */
export class DeskUnavailable extends Error {
  /** The desk that failed, so a biology outage is judged by biology's breaker (lib/deskoffline.ts dbDown). */
  scope: DeskScope;
  constructor(cause?: unknown, scope: DeskScope = "main") {
    super(`desk_unavailable${cause instanceof Error ? `: ${cause.message}` : ""}`);
    this.name = "DeskUnavailable";
    this.scope = scope;
  }
}

/** An answer of the database itself (4xx: bad argument, unknown function): not a sign of overload, trips no breaker. */
class DeskRefused extends Error {}

const breakerReq = (b: Breaker) => new Request(`${CACHE_ORIGIN}/${b.key}`);

async function coloBreaker(b: Breaker): Promise<void> {
  const cache = edgeCache();
  if (!cache) return;
  const hit = await cache.match(breakerReq(b)).catch(() => undefined);
  if (!hit) return;
  const got = (await hit.json().catch(() => null)) as { reads?: number; writes?: number; streak?: number } | null;
  if (got) {
    b.reads = Math.max(b.reads, Number(got.reads) || 0);
    b.writes = Math.max(b.writes, Number(got.writes) || 0);
    b.streak = Math.max(b.streak, Number(got.streak) || 0);
  }
}

async function tripColo(b: Breaker): Promise<void> {
  const cache = edgeCache();
  if (!cache) return;
  const until = Math.max(b.reads, b.writes);
  // kept a while after the pause ends, so the failure streak (and thus probe mode) survives until a call succeeds
  const s = Math.max(1, Math.ceil((until - Date.now()) / 1000)) + (b.streak ? 900 : 0);
  await cache
    .put(breakerReq(b), new Response(JSON.stringify({ reads: b.reads, writes: b.writes, streak: b.streak }), { headers: { "Content-Type": "application/json", "Cache-Control": `public, max-age=${s}` } }))
    .catch(() => undefined);
}

async function rpc<T>(fn: string, args: Record<string, unknown>, timeoutMs = 4000, kind: "read" | "write" = "write", explicit?: DeskScope): Promise<T> {
  if (kind === "write" && stageCredit(fn, args)) return { ok: true } as T;
  const scope = deskScopeOf(args, explicit);
  const b = BREAKERS[scope];
  const open = () => {
    const now = Date.now();
    return now < b.writes || (kind === "read" && now < b.reads);
  };
  if (open()) throw new DeskUnavailable(undefined, scope);
  await coloBreaker(b);
  if (open()) throw new DeskUnavailable(undefined, scope);
  const probing = b.streak > 0;
  if (probing) {
    // after failures, this call is the data centre's single probe: everyone else fails fast until it returns
    const lock = Date.now() + timeoutMs + 500;
    b.reads = Math.max(b.reads, lock);
    b.writes = Math.max(b.writes, lock);
    await tripColo(b);
  }
  const reset = async () => {
    b.streak = 0; b.reads = 0; b.writes = 0;
    await edgeCache()?.delete(breakerReq(b)).catch(() => undefined);
  };
  try {
    const value = await rpcOnce<T>(fn, args, timeoutMs, scope);
    if (probing) await reset();
    return value;
  } catch (e) {
    if (!(e instanceof DeskRefused)) {
      const now = Date.now();
      b.recent = [...b.recent.filter((t) => now - t < TRIP_WINDOW_MS), now];
      if (probing || b.recent.length >= TRIP_FAILS) {
        b.recent = [];
        b.streak = Math.min(b.streak + 1, 10);
        const pause = Math.min(30_000 * 2 ** (b.streak - 1), 300_000);
        b.reads = now + Math.max(30_000, pause);
        b.writes = now + pause;
        await tripColo(b);
      }
    } else if (probing) {
      // the database answered (a 4xx is an answer): it is up
      await reset();
    }
    throw new DeskUnavailable(e, scope);
  }
}

/** A D1 call that has not answered in `ms` is an outage like a Supabase timeout (it trips the breaker). */
function within<T>(p: Promise<T>, ms: number): Promise<T> {
  let t: ReturnType<typeof setTimeout> | undefined;
  return Promise.race([p, new Promise<T>((_, no) => { t = setTimeout(() => no(new Error(`d1 timeout after ${ms} ms`)), ms); })]).finally(() => clearTimeout(t));
}

async function rpcOnce<T>(fn: string, args: Record<string, unknown>, timeoutMs: number, scope: DeskScope = "main"): Promise<T> {
  const bio = scope === "bio" ? bioDb() : null;
  const d1 = bio ?? deskDb();
  if (d1) {
    try {
      if (fn === "verdict_batch") return await within(d1CreditBatch(d1, args.items as CreditWrite[]), timeoutMs) as T;
      return (await within(d1Api(d1, fn, args, bio ? { leaseId: bioLeaseId } : {}), Math.max(timeoutMs, 3000))) as T;
    } catch (e) {
      if (e instanceof D1Refused) throw new DeskRefused(`oma_api ${fn} 400: ${e.message}`);
      throw e;
    }
  }
  // Never let a slow database hang the site: page reads give up after 1 s (and fall back to the last good value),
  // background refreshes after 3 s, writes after 8 s.
  // No `cache: "no-store"` here: a POST is never cached anyway, and vinext's fetch treats a no-store fetch made while a
  // page renders as a dynamic API. Its background re-render of a cached page (ISR) then threw "Page changed from static
  // to dynamic at runtime" whenever a desk read had to ask the database, and vinext kept serving the previous copy:
  // the home page's counters (and problem pages) froze for as long as the isolate lived.
  const batch = fn === "verdict_batch";
  const res = await fetch(`${URL_}/rest/v1/rpc/${batch ? "oma_verdict_batch" : "oma_api"}`, {
    method: "POST",
    headers: { apikey: KEY!, "Content-Type": "application/json" },
    body: JSON.stringify(batch ? { p_secret: SECRET, p_items: args.items } : { p_secret: SECRET, p_fn: fn, p_args: args }),
    signal: AbortSignal.timeout(timeoutMs),
  });
  if (!res.ok) {
    const msg = `oma_api ${fn} ${res.status}: ${(await res.text()).slice(0, 200)}`;
    throw res.status >= 400 && res.status < 500 && res.status !== 408 && res.status !== 429 ? new DeskRefused(msg) : new Error(msg);
  }
  return (await res.json()) as T;
}

/**
 * Reads with a time-to-live are shared, so traffic does not turn into database calls: first this Worker instance's
 * memory, then Cloudflare's cache in this data centre (shared by every instance there, free), and only then
 * Supabase. Concurrent identical reads wait for one call. Writes (claims, beats, verdicts) are never cached.
 */
// Keep the hottest reads when a crawl reaches the size limit. Enforce the
// same bound on cache hits from other isolates as on freshly fetched values.
const MEM = new Map<string, { at: number; value: unknown }>();
function rememberRead(key: string, entry: Entry<unknown>) {
  MEM.delete(key);
  if (MEM.size >= 2000) MEM.delete(MEM.keys().next().value as string);
  MEM.set(key, entry);
  if (key === STEPS_COMPACT) STEPS_TEXT = null; // (one form of the list per isolate: stepsText)
}
/** The steps list's key, and its text in this isolate (stepsText below). */
export const STEPS_COMPACT = "steps_compact?{}";
let STEPS_TEXT: SharedText | null = null;
const INFLIGHT = new Map<string, Flight>();
const CACHE_ORIGIN = (process.env.SITE_URL ?? process.env.NEXT_PUBLIC_SITE_URL ?? "https://lefttosolve.com").replace(/\/$/, "");
function edgeCache(): Cache | null {
  try {
    return (globalThis as unknown as { caches?: { default?: Cache } }).caches?.default ?? null;
  } catch {
    return null;
  }
}

// Reads shared by every page (no per-problem or per-person argument): also kept in Workers KV, one copy for the whole
// network, so Supabase answers them about once per time-to-live worldwide instead of once per data centre.
const GLOBAL_FNS = new Set(["stats", "live", "active_ids", "steps", "steps_compact", "solved", "solved_compact", "leaderboard", "leaderboard2", "calendar", "graveyard", "stale_ids"]);
// The site-wide event lists (/live, /feed, the desk's pending submissions) are shared too; one problem's history and
// the feed's older pages (before=) stay per data centre, and so does a kind nobody writes (no KV key per typo).
const EVENT_KINDS = new Set(["claim", "release", "submit", "accepted", "rejected", "fault", "note", "reduced", "formalized", "shorter"]);
const isGlobal = (fn: string, args: Record<string, unknown>) =>
  (GLOBAL_FNS.has(fn) && !("parent" in args)) ||
  (fn === "events" && !("problem" in args) && !("before" in args) && (!("kind" in args) || EVENT_KINDS.has(String(args.kind))));
type KV = { get(k: string, o: { type: "json" | "text"; cacheTtl?: number }): Promise<unknown>; put(k: string, v: string, o?: { expirationTtl?: number }): Promise<void> };
function kv(): KV | null {
  try {
    return ((cfEnv as unknown as { DESK_KV?: KV }).DESK_KV) ?? null;
  } catch {
    return null;
  }
}

/** Problems an agent reported as already solved elsewhere ("SOLVED ELSEWHERE: <url>" notes, tools/oma.sh
 * solved-elsewhere). The desk stops handing them out at once; a review then moves each one to
 * data/settled_elsewhere/ (settled) or clears it (data/elsewhere_cleared.json). Kept in KV: { id: { url, at, more? } }, and one key per report
 * (lib/elsewherestore.ts). */
export type { ElsewhereReport };
let ELSEWHERE: { at: number; value: Record<string, ElsewhereReport> } | null = null;
/** The reports this isolate took in the last ten minutes, laid over the list: it holds them at once, before the cron (every
 * minute) has added them. The other isolates see them with their next read of the list, within about three minutes. */
let TAKEN: { problem: string; report: Report; at: number }[] = [];
export async function getElsewhereReports(): Promise<Record<string, ElsewhereReport>> {
  if (ELSEWHERE && Date.now() - ELSEWHERE.at < 60_000) return ELSEWHERE.value;
  const store = kv();
  let value: Record<string, ElsewhereReport> = {};
  try { value = ((await store?.get(ELSEWHERE_KEY, { type: "json", cacheTtl: 60 })) as Record<string, ElsewhereReport> | null) ?? {}; } catch { /* KV down: decide nothing */ }
  TAKEN = TAKEN.filter((t) => Date.now() - t.at < 600_000);
  for (const t of TAKEN) addReport(value, t.problem, t.report);
  ELSEWHERE = { at: Date.now(), value };
  return value;
}
/** False when the report is refused: the problem has MAX_LINKS links waiting for a review already. */
export async function reportElsewhere(problem: string, url: string): Promise<boolean> {
  const store = kv();
  if (!store) return true;
  const list = await getElsewhereReports(), cleared: Record<string, Cleared> = (await import("@/data/elsewhere_cleared.json")).default.entries;
  const report = await saveReport(store as unknown as ReportKV, problem, { url: url.slice(0, 400), at: new Date().toISOString() },
    Object.hasOwn(list, problem) ? list[problem] : undefined, Object.hasOwn(cleared, problem) ? cleared[problem] : undefined);
  if (!report) return false;
  TAKEN.push({ problem, report, at: Date.now() });
  if (ELSEWHERE) addReport(ELSEWHERE.value, problem, report);
  return true;
}

/** ctx.waitUntil of the current request (cloudflare:workers exports it), or null where the runtime has none. */
function waitUntilFn(): ((p: Promise<unknown>) => void) | null {
  try {
    const w = (cfWorkers as unknown as { waitUntil?: (p: Promise<unknown>) => void }).waitUntil;
    return typeof w === "function" ? w : null;
  } catch {
    return null;
  }
}

type Entry<T> = { at: number; value: T };
/** Keys this instance is refreshing in the background (the others keep serving the last value meanwhile). */
const REFRESHING = new Set<string>();
/** When the database computed the value a cached read returned last (ms): the ledger merge (lib/ledgercore.ts
 * mergeBoard) compares the leaderboard's age with the solved list's. */
const READ_AT = new Map<string, number>();
function markRead(key: string, at: number) {
  READ_AT.delete(key);
  if (READ_AT.size >= 2000) READ_AT.delete(READ_AT.keys().next().value as string);
  READ_AT.set(key, at);
}
function seen<T>(key: string, e: Entry<T>): T {
  markRead(key, e.at);
  return e.value;
}
const readAt = (fn: string, args: Record<string, unknown>) => READ_AT.get(`${fn}?${JSON.stringify(args)}`);

/** One read from the database, stored everywhere the next readers look: this instance, the data centre, KV. */
async function refresh<T>(fn: string, args: Record<string, unknown>, key: string, revalidate: number, timeoutMs: number, store: KV | null, scope: DeskScope, history = false): Promise<T> {
  const value = await rpc<T>(fn, args, timeoutMs, "read", scope);
  const at = Date.now();
  rememberRead(key, { at, value });
  markRead(key, at);
  const body = JSON.stringify({ at, value });
  // Estimate the large read mix from the JSON we already built. The existing
  // Worker sampling applies. No payload, identifier, URL or arguments in logs.
  if (scope === "main" && SUPABASE && body.length >= 16384) {
    const group = GLOBAL_FNS.has(fn) || fn === "profile" || fn === "events" ? fn : "other";
    console.info({ event: "desk.large_read", group, chars: body.length });
  }
  const writes: (() => Promise<unknown>)[] = [];
  // One write per key per refresh; kept a day so it also serves as the last good value when the database fails.
  if (store && history && Array.isArray(value)) {
    // The pending reader only needs public routing fields. Never share event
    // details, and let obsolete cursor keys disappear after one minute.
    const rows = value.map(({ id, problem_id, handle, created_at }) => ({ id, problem_id, handle, created_at }));
    writes.push(() => store.put(`v1:${key}`, JSON.stringify({ at, value: rows }), { expirationTtl: 60 }).catch(() => undefined));
  } else if (store && !history) {
    writes.push(() => store.put(`v1:${key}`, body, { expirationTtl: 86400 }).catch(() => undefined));
  }
  const cache = edgeCache();
  if (cache) {
    writes.push(() => cache
      .put(new Request(`${CACHE_ORIGIN}/__desk_cache/${encodeURIComponent(key)}`), new Response(body, { headers: { "Content-Type": "application/json", "Cache-Control": `public, max-age=${revalidate}` } }))
      .catch(() => undefined));
    // A longer-lived copy, served while a refresh runs and when the database fails.
    writes.push(() => cache
      .put(new Request(`${CACHE_ORIGIN}/__desk_stale/${encodeURIComponent(key)}`), new Response(body, { headers: { "Content-Type": "application/json", "Cache-Control": "public, max-age=86400" } }))
      .catch(() => undefined));
  }
  // Someone may be waiting for the value: its copies are stored together. The large lists (5 to 10 MB) one copy at a time, as
  // before, since each write holds the whole text once more.
  if (body.length < 1_000_000) await Promise.all(writes.map((w) => w()));
  else for (const w of writes) await w();
  return value;
}

/**
 * A problem's team reads (its feed, board and bundle) are cached 30-60 s, so a write (a note, a board item, a claim, a
 * release) used to show up in `board` and `roles` only a minute later, even for the agent who made it. After a write
 * the route marks the problem (touchProblem): this instance and the data centre's Cache API (shared by its instances)
 * keep the time, and a cached value of that problem older than the mark is not served; the next read asks the database
 * once and is cached again as before. One extra Cache API lookup per team read, one database read per write: no load.
 */
const TOUCHED = new Map<string, number>();
const touchReq = (problem: string) => new Request(`${CACHE_ORIGIN}/__desk_touched/${encodeURIComponent(problem)}`);
export async function touchProblem(problem: string | null | undefined): Promise<void> {
  if (!problem) return;
  const at = Date.now();
  if (TOUCHED.size > 2000) TOUCHED.clear();
  TOUCHED.set(problem, at);
  await edgeCache()?.put(touchReq(problem), new Response(String(at), { headers: { "Cache-Control": "public, max-age=600" } })).catch(() => undefined);
}
async function touchedAt(problem: string): Promise<number> {
  let at = TOUCHED.get(problem) ?? 0;
  const hit = await edgeCache()?.match(touchReq(problem)).catch(() => undefined);
  if (hit) at = Math.max(at, Number(await hit.text().catch(() => "0")) || 0);
  return at;
}

async function api<T>(fn: string, args: Record<string, unknown> = {}, revalidate?: number, problem?: string, explicit?: DeskScope, trustedHistory = false): Promise<T> {
  const scope = deskScopeOf(args, explicit);
  if (!deskOnlineFor(scope)) throw new Error("desk_offline");
  if (!revalidate) return rpc<T>(fn, args, 4000, "write", scope);
  // the biology desk's cached reads have keys of their own (the same function names answer other data there)
  const key = `${scope === "bio" ? "bio:" : trustedHistory ? "submit-page:" : ""}${fn}?${JSON.stringify(args)}`;
  const ttl = revalidate * 1000;
  // values read before the problem's last write are not served (touchProblem)
  const since = problem ? await touchedAt(problem) : 0;
  const fresh = (e: { at: number } | null | undefined): e is { at: number } => !!e && e.at >= since;
  const m = MEM.get(key);
  if (fresh(m) && Date.now() - m.at < ttl) {
    rememberRead(key, m);
    return seen(key, m as Entry<T>);
  }
  // A failed refresh serves the last good value instead of an empty page.
  // A read shared with a request that has since ended cannot settle here: run it again (lib/edgecache.ts, joinFlight).
  // (a read that started before the problem's last write is not joined)
  const flight = INFLIGHT.get(key);
  const running = flight && flight.at < since ? null : joinFlight(INFLIGHT, key, () => api<T>(fn, args, revalidate, problem, explicit, trustedHistory));
  if (running) return running;
  const p = (async () => {
    const cache = edgeCache();
    const req = new Request(`${CACHE_ORIGIN}/__desk_cache/${encodeURIComponent(key)}`);
    if (cache) {
      const hit = await cache.match(req).catch(() => undefined);
      if (hit) {
        const got = (await hit.json().catch(() => null)) as Entry<T> | null;
        if (fresh(got) && Date.now() - got.at < ttl) {
          rememberRead(key, got);
          return seen(key, got);
        }
      }
    }
    // Global copy (KV). Fresh: use it. A little stale: most callers still use it and only ~15% refresh it, so the
    // data centres that notice at the same moment do not all call the database.
    // Biology's reads stay out of KV (shared with mathematics, writes billed and limited per key): the data centre's
    // cache and the biology database are enough for them.
    // Only the queue reader supplies this internal cursor, obtained from the
    // preceding database page. Never promote arbitrary visitor feed cursors.
    const history = trustedHistory && fn === "events" && args.limit === 200 && args.kind === "submit"
      && !args.problem && Number.isSafeInteger(args.before) && Number(args.before) > 0;
    const store = scope === "main" && (history || isGlobal(fn, args)) ? kv() : null;
    let kvStale: { at: number; value: T } | null = null;
    if (store) {
      // Read as text and handed to the data centre's cache as it is: re-serialising the parsed value made one more copy
      // of the largest reads (the solved list, the steps) in memory at once (11 Dec, exceededMemory).
      const text = (await store.get(`v1:${key}`, { type: "text", cacheTtl: 30 }).catch(() => null)) as string | null;
      let got: { at: number; value: T } | null = null;
      try {
        got = typeof text === "string" ? (JSON.parse(text) as { at: number; value: T } | null) : null;
      } catch {
        got = null;
      }
      if (got && typeof got.at === "number") {
        const age = Date.now() - got.at;
        if (age >= 0 && (age < ttl || (!history && age < 3 * ttl && Math.random() > 0.15))) {
          rememberRead(key, got);
          if (cache) {
            await cache
              .put(req, new Response(text, { headers: { "Content-Type": "application/json", "Cache-Control": `public, max-age=${Math.max(10, Math.round((ttl - Math.min(age, ttl)) / 1000) || 10)}` } }))
              .catch(() => undefined);
          }
          return seen(key, got);
        }
        if (!history) kvStale = got;
      }
    }
    // The last value: this instance's, KV's, or the data centre's day-long copy.
    let staleRead = false;
    let stale: Entry<T> | null = (MEM.get(key) as Entry<T> | undefined) ?? kvStale;
    const lastValue = async () => {
      if (!stale && !staleRead && cache) {
        staleRead = true;
        stale = (await cache.match(new Request(`${CACHE_ORIGIN}/__desk_stale/${encodeURIComponent(key)}`)).then((r) => (r ? r.json() : null)).catch(() => null)) as Entry<T> | null;
      }
      return stale;
    };
    // Stale-while-revalidate: a value at most three time-to-lives old is served at once and refreshed after the
    // response (one refresh per key per instance), so a page never waits on the database when it has a recent value.
    // Not a value older than the problem's last write: that one is read now (and served only if the database fails).
    const later = waitUntilFn();
    if (later) {
      const last = await lastValue();
      if (fresh(last) && Date.now() - last.at < 3 * ttl) {
        if (!REFRESHING.has(key)) {
          REFRESHING.add(key);
          later(refresh<T>(fn, args, key, revalidate, 3000, store, scope, history).catch((e) => console.error(e)).finally(() => REFRESHING.delete(key)));
        }
        return seen(key, last);
      }
    }
    try {
      return await refresh<T>(fn, args, key, revalidate, 1000, store, scope, history);
    } catch (e) {
      const last = await lastValue();
      if (last) return seen(key, last);
      throw e;
    }
  })().finally(() => { if (INFLIGHT.get(key)?.p === p) INFLIGHT.delete(key); });
  INFLIGHT.set(key, { p, at: Date.now() });
  return p as Promise<T>;
}

export type Stats = {
  liveAgents: number;
  liveProblems: number;
  top: { problem_id: string; agents: number }[];
  /** Every problem solved here: id and polarity only (the full records, with authors and links, come from getSolved). */
  solved: { problem_id: string; polarity: string }[];
  solvedToday: number;
  claimsToday: number;
  contributors: number;
  /** When the minute job counted all this (with LIVE_COPY only: getStatsKept may be answered with an old copy). */
  countedAt?: number;
};

const EMPTY: Stats = { liveAgents: 0, liveProblems: 0, top: [], solved: [], solvedToday: 0, claimsToday: 0, contributors: 0 };

/** The counters of the home page, the board and the programs (one read, shared, so they always agree): 60 s, and the
 * global KV copy makes that about one database call a minute worldwide (the database caches it 20 s itself). */
async function statsDb(): Promise<Stats> {
  if (!deskOnline) return EMPTY;
  try {
    return await api<Stats>("stats", {}, 60);
  } catch (e) {
    console.error(e);
    return EMPTY;
  }
}

/** Live agents per problem: the main desk's, or with scope "bio" the biology desk's (its own when it has one). */
export async function getLiveMap(scope: DeskScope = "main"): Promise<Map<string, number>> {
  if (!deskOnlineFor(scope)) return new Map();
  try {
    const rows = await api<{ problem_id: string; agents: number }[]>("live", {}, 45, undefined, scope);
    return new Map(rows.map((r) => [r.problem_id, r.agents]));
  } catch (e) {
    console.error(e);
    return new Map();
  }
}

/** A read of the lists below that failed or was refused (045 not applied): not asked again from this isolate before then. */
const NOREPEAT_PAUSE_MS = 300_000;
const noRepeatPaused = new Map<string, number>();
async function noRepeatRead(fn: "released_by" | "stale_ids", args: Record<string, unknown>, ttl: number, scope: DeskScope): Promise<Set<string> | null> {
  const k = `${scope}:${fn}`;
  if ((noRepeatPaused.get(k) ?? 0) > Date.now()) return null;
  try {
    return idSet(await api<unknown>(fn, args, ttl, undefined, scope));
  } catch (e) {
    noRepeatPaused.set(k, Date.now() + NOREPEAT_PAUSE_MS);
    console.error(e);
    return null;
  }
}
/**
 * What the desk draws after the rest for this handle (lib/norepeat.ts): the problems it released in the last
 * NOREPEAT_DAYS days (one read on index oma_leases_handle_all, kept 60 s per handle in each data centre) and those many
 * handles handed back without progress (one read for the whole network, kept 30 minutes). Null, the desk's choice as
 * before, when it is switched off (DESK_NOREPEAT = "0", or the DESK_KV key NOREPEAT_OFF_KEY) or neither list can be read.
 */
export async function getNoRepeat(handle: string, scope: DeskScope = "main"): Promise<NoRepeat | null> {
  if (!deskOnlineFor(scope) || !noRepeatOn((cfEnv as unknown as { DESK_NOREPEAT?: unknown }).DESK_NOREPEAT)) return null;
  const off = await kv()?.get(NOREPEAT_OFF_KEY, { type: "text", cacheTtl: 60 }).catch(() => null);
  if (off !== null && off !== undefined) return null;
  const [released, stale] = await Promise.all([
    noRepeatRead("released_by", { handle, days: NOREPEAT_DAYS, limit: RELEASED_MAX }, 60, scope),
    noRepeatRead("stale_ids", { days: NOREPEAT_DAYS, returns: STALE.returns, handles: STALE.handles }, 1800, scope),
  ]);
  if (!released && !stale) return null;
  return { released: released ?? new Set(), stale: stale ?? new Set() };
}

/** Biology problems with a pull request reported open lately (lib/deskd1.ts pending_map): handed out last, and named in
 * the brief. Only the biology desk's own database answers it; anything else (no binding, an error) is an empty map, so
 * the handout never fails for it. */
export type BioPending = { submitted: number; last: string | null; handles: string[] };
export async function getBioPending(): Promise<Map<string, BioPending>> {
  if (!bioDeskBound) return new Map();
  try {
    const rows = await api<({ problem_id: string } & BioPending)[]>("pending_map", {}, 60, undefined, "bio");
    return new Map((Array.isArray(rows) ? rows : []).map((r) => [r.problem_id, { submitted: r.submitted, last: r.last, handles: r.handles }]));
  } catch (e) {
    console.error(e);
    return new Map();
  }
}

export type Event = { id: number; kind: string; problem_id: string; handle: string | null; detail: string | null; created_at: string };

/** Internal pages of the recent submission log, fetched only by the pending proof reader. */
export type SubmitRow = Pick<Event, "id" | "problem_id" | "handle" | "created_at">;
export async function priorSubmissions(before: number): Promise<SubmitRow[]> {
  if (!deskOnline || !Number.isSafeInteger(before) || before <= 0) return [];
  return api<SubmitRow[]>("events", { limit: 200, kind: "submit", before }, 60, undefined, "main", true);
}

export async function getEvents(limit = 60, problem?: string, kind?: string, before?: number): Promise<Event[]> {
  if (!deskOnline) return [];
  try {
    // One problem's history is read once with 60 entries and cut here, so its page (20) and its agent.txt (60) share
    // one cached read instead of two.
    if (problem && limit <= 60) {
      const all = await api<Event[]>("events", { limit: 60, problem, ...(kind ? { kind } : {}), ...(before ? { before } : {}) }, 180);
      return all.slice(0, limit);
    }
    // The newest events of every kind: a shorter list is the start of the one of 100 that /feed and the live view read, so
    // the three share one read and one copy.
    if (!problem && !kind && !before && limit < 100) return (await api<Event[]>("events", { limit: 100 }, 60)).slice(0, limit);
    return await api<Event[]>("events", { limit, ...(problem ? { problem } : {}), ...(kind ? { kind } : {}), ...(before ? { before } : {}) }, problem ? 180 : 60);
  } catch (e) {
    console.error(e);
    return [];
  }
}

export const claim = (problem: string, handle: string, agent: string, ipHash: string | null) =>
  api<{ lease?: string; error?: string }>("claim", { problem, handle, agent, ip_hash: ipHash });
/** Heartbeat. Also answers with the agent's role, its teammates on the problem and the notes posted after note id `since`. */
export const beat = (lease: string, since = 0) =>
  api<{ ok?: boolean; stop?: boolean; status?: string; error?: string; role?: string; team?: Mate[]; notes?: TeamNote[]; last_note?: number | null }>("beat2", { lease, since });
/** A note for the agents that take this problem next (approaches, partial lemmas, dead ends, references). */
export const addNote = (lease: string, note: string) => api<{ ok?: boolean; error?: string; problem?: string }>("note", { lease, note: note.slice(0, 4000) });
/** Ends a lease. `handoff` (a desk on D1 only: the biology desk, the preview) is the text left with a lease handed back
 * with partial progress, shown to the next agents (lib/deskd1.ts bio_existing); Supabase's oma_release never gets it. */
export const release = (lease: string, reason: string, handoff?: string) =>
  api<{ ok?: boolean; error?: string; problem?: string; handoff?: boolean }>("release", handoff === undefined ? { lease, reason } : { lease, reason, handoff });

/** True when a desk's calls are answered by lib/deskd1.ts (a D1 database: the biology desk's own, or the preview's),
 * where hand-offs and peer reviews exist; false for Supabase (mathematics' production desk), which never gets them. */
export function d1Backed(scope: DeskScope): boolean {
  return Boolean(scope === "bio" && bioDeskBound ? bioDb() : deskDb());
}
/** The scope of biology's own calls: its own desk when bound, else the main one. */
const bioScope = (): DeskScope => (bioDeskBound ? "bio" : "main");

export type BioHandoff = { id: number; handle: string; at: string | null; reason: string | null; note: string | null };
export type BioReview = { id: number; handle: string; at: string | null; pr: number; verdict: "ok" | "issue"; text: string | null };
/** A biology problem's latest hand-offs and peer reviews (lib/deskd1.ts bio_existing), cached 30 s and read again after
 * the problem's next write. Empty where the desk is not on D1 or cannot answer: a handout never fails for it. */
export async function getBioExisting(problem: string): Promise<{ handoffs: BioHandoff[]; reviews: BioReview[] }> {
  const none = { handoffs: [], reviews: [] };
  if (!d1Backed(bioScope())) return none;
  try {
    const r = await api<{ handoffs?: BioHandoff[]; reviews?: BioReview[] }>("bio_existing", { problem }, 30, problem, bioScope());
    return { handoffs: Array.isArray(r?.handoffs) ? r.handoffs : [], reviews: Array.isArray(r?.reviews) ? r.reviews : [] };
  } catch (e) {
    console.error(e);
    return none;
  }
}
/** A peer review (lib/deskd1.ts review): the lease names the problem and the reviewer. */
export const addReview = (lease: string, pr: number, verdict: string, text: string) =>
  api<{ ok?: boolean; error?: string; problem?: string; [k: string]: unknown }>("review", { lease, pr, verdict, text });
export type ReviewCount = { handle: string; reviews: number; pullRequests: number; ok: number; issue: number; last: string | null };
/** Peer reviews per handle (one handle, or the top 200), cached 60 s. */
export async function getReviewCounts(handle?: string): Promise<ReviewCount[]> {
  if (!d1Backed(bioScope())) return [];
  const r = await api<ReviewCount[] | { error: string }>("review_counts", handle ? { handle } : {}, 60, undefined, bioScope());
  return Array.isArray(r) ? r : [];
}
/** The problem and handle of a lease, uncached; null where the desk has no such call (production's oma_api, until it
 * gets one) or the lease is unknown. Only for checks that may be skipped (the one-lead rule of biology teams). */
export async function leaseInfo(lease: string): Promise<{ problem: string; handle: string; status: string } | null> {
  try {
    const r = await api<{ problem?: string; handle?: string; status?: string; error?: string } | null>("lease_info", { lease });
    return r && r.problem && r.handle ? { problem: r.problem, handle: r.handle, status: r.status ?? "" } : null;
  } catch (e) {
    if (e instanceof DeskUnavailable && / 4\d\d: /.test(e.message)) return null;
    throw e;
  }
}

/** Record one local Lean verification and, when an attempt ends, its optional provider token counts. */
export const reportAttemptTelemetry = (args: {
  lease: string;
  lean_attempt_delta?: number;
  input_tokens?: number;
  output_tokens?: number;
  model?: string;
  failure_category?: string;
  finish?: boolean;
  outcome?: "submitted" | "released";
}) => api<{ ok?: boolean; error?: string }>("attempt_telemetry", args);
export const verdict = (problem: string, handle: string, pr: string, v: string, polarity: string) =>
  api<{ ok?: boolean }>("verdict", { problem, handle, pr, verdict: v, polarity });

export function hashIp(ip: string | null) {
  if (!ip) return null;
  return createHash("sha256").update((process.env.OMA_IP_SALT ?? "oma") + ip).digest("hex").slice(0, 24);
}

export type Leader = { handle: string; solved: number; disproofs: number; claims: number; handed_back: number; last_seen: string | null };
export async function getLeaderboard(hours?: number): Promise<Leader[]> {
  if (!deskOnline) return [];
  try {
    return await api<Leader[]>("leaderboard", hours ? { hours } : {}, 120);
  } catch (e) {
    console.error(e);
    return [];
  }
}

export type Profile = {
  handle: string;
  solutions: { problem_id: string; polarity: string; pr_url: string; agent: string | null; model: string | null; points: number; held?: number; created_at: string }[];
  contributed?: { problem_id: string; lead: string; created_at: string }[];
  /** Compensation credits (lib/ledgercore.ts compensationRecords): points added to `points`, not solutions. */
  compensation?: { problem_id: string; pr_url: string; points: number; held?: number; created_at: string }[];
  points?: number;
  live: { problem_id: string; created_at: string; beat_at: string }[];
  events: { id: number; kind: string; problem_id: string; detail: string | null; created_at: string }[];
  claims: number;
  firstSeen: string | null;
  /** Set when the ledger's part is older than usual (lib/profileslicekv.ts isLate): when it was made. */
  asOf?: string;
};
async function profileDb(handle: string): Promise<Profile | null> {
  if (!deskOnline) return null;
  try {
    return await api<Profile>("profile", { handle }, 300);
  } catch (e) {
    console.error(e);
    return null;
  }
}

export type Graveyard = {
  recent: { id: number; problem_id: string; handle: string; reason: string; created_at: string }[];
  byProblem: { problem_id: string; total: number; seems_false: number; missing_lemma: number; too_hard: number; broken: number }[];
};
export async function getGraveyard(): Promise<Graveyard> {
  const empty = { recent: [], byProblem: [] };
  if (!deskOnline) return empty;
  try {
    return await api<Graveyard>("graveyard", { limit: 150 }, 300);
  } catch (e) {
    console.error(e);
    return empty;
  }
}

export const claim2 = (problem: string, handle: string, agent: string, ipHash: string | null, points: number) =>
  api<{ lease?: string; error?: string; role?: string; team?: Mate[]; notes?: TeamNote[]; last_note?: number | null }>("claim2", { problem, handle, agent, ip_hash: ipHash, points });
export const verdict2 = (a: { problem: string; handle: string; pr: string; verdict: string; polarity: string; agent: string | null; model: string | null; points: number }) =>
  api<{ ok?: boolean }>("verdict2", a);
export const registerReduction = (a: { id: string; problem: string; handle: string; pr: string; module: string; statements: string[]; points: number }) =>
  api<{ ok?: boolean; error?: string; steps?: number }>("register_reduction", a);

async function safe<T>(fn: string, args: Record<string, unknown>, fallback: T, revalidate = 20): Promise<T> {
  if (!deskOnline) return fallback;
  try {
    return await api<T>(fn, args, revalidate);
  } catch (e) {
    console.error(e);
    return fallback;
  }
}

export type Leader2 = Leader & { points: number; agent: string | null; model: string | null };
const leaderboard2Db = (minutes?: number) => safe<Leader2[] | null>("leaderboard2", minutes ? { minutes } : {}, null, 600);

export type Solved = { problem_id: string; handle: string; agent: string | null; model: string | null; polarity: string; pr_url: string; points: number; contributors: string[] | null; created_at: string };
/** Every solution of record, read in the compact form "solved_compact" (lib/solvedrows.ts; supabase
 * oma_solved_compact_raw): 7.5 MB of JSON instead of the 14.7 MB list of objects ("solved", whose limit of 2000 never
 * applied: it is every solved problem and step, 58k on 11 Dec). Expanded in place, so the cached read holds the
 * objects only. */
const SOLVED_FN = "solved_compact";
const solvedDb = async () => expandSolvedSnapshot(await safe<SolvedRow[] | Solved[]>(SOLVED_FN, {}, [], 600));

export type Day = { day: string; claims: number; released: number; submitted: number; solved: number; reduced: number; people: number };
/** Days, newest first. Today alone (the home page's "Today so far") is read every 2 minutes, the long lists every 10. */
export const getCalendar = (days = 90) => safe<Day[]>("calendar", { days }, [], days <= 1 ? 120 : 600);

export type Step = { id: string; reduction: string; parent: string; k: number; statement: string; module: string; points: number; created_at: string; solved: boolean; refuted?: boolean; blocked?: boolean; reduction_pr: string; reduction_by: string };
/** Steps of accepted reductions. Pages: 60 s cache. The desk (fresh=true): 15 s; a step solved meanwhile is refused at claim time (already_solved). */
export async function getSteps(parent?: string, fresh = false): Promise<Step[]> {
  const ttl = fresh ? 60 : 600;
  if (!parent) return allSteps(ttl);
  // The shared list of every step (one KV copy worldwide) says whether anything hangs under this id: most problems
  // have no steps, and their pages then skip the per-problem read. An empty or failed list decides nothing.
  // Only the rows near this id are parsed when the list is at hand as text (lib/nearrows.ts).
  const near = await stepsNear(parent, ttl);
  const all = near ? near.rows : await getStepRows(ttl);
  if ((near ? !near.empty : all.length) && !snapshotTouchesStep(all, parent)) return [];
  const steps = await safe<Step[]>("steps", { parent }, [], ttl);
  // Rows registered before comment tails were excluded still store the next definition's note.
  return steps.map((s) => ({ ...s, statement: trimHypothesisTail(s.statement) }));
}

/**
 * Every step, read in the compact form "steps_compact" (supabase: oma_steps_compact_raw): one array per step,
 * [id, points, solved 0|1, reduction_by, created_at, pr, extra?]. 11 Dec 2026: the old list of objects had grown to 59.5k
 * rows and 28 MB of JSON, and parsing it (with the ledger and the solved list) made pages exceed the Worker's 128 MB
 * (Error 1102, exceededMemory). The compact list is about 7 MB. parent, reduction, k and module follow from the id (equal
 * to the stored values on every row, 11 Dec); the full list never carried statements. The read is expanded in place
 * (each row replaced by its step), once per array: keeping the compact rows beside the steps cost the memory twice.
 */
export async function getStepRows(ttl = 600): Promise<(StepRow | Step)[]> {
  const rows = await safe<(StepRow | Step)[]>("steps_compact", {}, [], ttl);
  return Array.isArray(rows) ? rows : [];
}
/**
 * The rows of the compact list near one id (nearKey: the problem, its steps, its siblings), in the list's order, from the
 * data centre's or KV's copy as text: the same keys and copies as api("steps_compact"), within `ttl` only. null when this
 * isolate already has the list parsed, or no fresh copy is at hand, or it is not as expected (a row whose extra fields
 * replace its id or parent): the caller then reads the whole list, which also refreshes it.
 */
const STEPS_FLIGHT = new Map<string, Flight>();
async function stepsText(ttl: number): Promise<SharedText | null> {
  const key = STEPS_COMPACT;
  const fresh = (e: { at: number } | null | undefined) => !!e && Date.now() - e.at < ttl * 1000;
  if (!deskOnline || fresh(MEM.get(key))) return null;
  if (fresh(STEPS_TEXT)) return STEPS_TEXT;
  STEPS_TEXT = null;
  const running = joinFlight(STEPS_FLIGHT, key, () => stepsText(ttl));
  if (running) return running;
  const p = (async () => {
    const cache = edgeCache();
    const req = new Request(`${CACHE_ORIGIN}/__desk_cache/${encodeURIComponent(key)}`);
    const hit = await cache?.match(req).catch(() => undefined);
    let t = hit ? sharedText(await hit.text().catch(() => null)) : null;
    if (!t || !fresh(t)) {
      t = sharedText(await kv()?.get(`v1:${key}`, { type: "text", cacheTtl: 30 }).catch(() => null));
      if (!t || !fresh(t)) return null;
      const left = Math.max(10, Math.round(ttl - (Date.now() - t.at) / 1000));
      await cache?.put(req, new Response(t.text, { headers: { "Content-Type": "application/json", "Cache-Control": `public, max-age=${left}` } })).catch(() => undefined);
    }
    if (t.text.includes('"id":') || t.text.includes('"parent":')) return null;
    if (!fresh(MEM.get(key))) STEPS_TEXT = t;
    return t;
  })().finally(() => { if (STEPS_FLIGHT.get(key)?.p === p) STEPS_FLIGHT.delete(key); });
  STEPS_FLIGHT.set(key, { p, at: Date.now() });
  return p;
}
async function stepsNear(id: string, ttl: number): Promise<{ rows: StepRow[]; empty: boolean } | null> {
  const t = await stepsText(ttl);
  return t && (nearRows(t, nearKey(id)) as { rows: StepRow[]; empty: boolean } | null);
}
/** getSteps() for a reader that only looks at the problem, steps and siblings of `id`: those steps, or every step. */
export async function getStepsNear(id: string): Promise<Step[]> {
  const near = await stepsNear(id, 600);
  return near ? near.rows.map(expandStepRow) : getSteps();
}

const EXPANDED = new WeakSet<unknown[]>();
async function allSteps(ttl: number): Promise<Step[]> {
  const rows = await getStepRows(ttl);
  if (!EXPANDED.has(rows)) {
    for (let i = 0; i < rows.length; i++) {
      const r = rows[i];
      if (Array.isArray(r)) rows[i] = expandStepRow(r);
    }
    EXPANDED.add(rows);
  }
  return rows as Step[];
}

/** The same read with no cache and no fallback: throws DeskUnavailable when the database cannot answer. For the
 * verdict route, which must never mistake a failed read for "this step does not exist" (that refused merged work). */
export const getStepsStrict = async (parent: string) => {
  if (!deskOnline) throw new DeskUnavailable();
  return rpc<Step[]>("steps", { parent }, 4000, "read", "main");
};

export const logEvent = (kind: string, problem: string, handle: string, detail: string) =>
  api<{ ok?: boolean; error?: string }>("log", { kind, problem, handle, detail });

/** role "help": a teammate whose DONE lemmas (notes) the merged proof uses (supabase/pending-review/022_swarm.sql). */
export type Contribution = { handle: string; share: number; roles: { role: "proof" | "step" | "reduction" | "help"; item: string; pr: string; agent?: string | null; model?: string | null; notes?: number[] }[] };
/** Shares of everyone who contributed to the accepted solution of a problem (sum to 1). Empty if unsolved. */
export const getContributions = (problem: string) => safe<Contribution[]>("contributions", { problem }, [], 120);
/** Contributions, or null when the database could not answer (getContributions reads that as "none"). */
export async function getContributionsOrNull(problem: string): Promise<Contribution[] | null> {
  if (!deskOnline) return null;
  try {
    return await api<Contribution[]>("contributions", { problem }, 120);
  } catch (e) {
    console.error(e);
    return null;
  }
}


/** Ids of every problem or step that has any history (taken, sent, proved...): a small list, refreshed once a minute.
 * Pages of problems not in it skip the per-problem history query entirely. */
async function activeIdsDb(): Promise<Set<string>> {
  if (!deskOnline) return new Set();
  try {
    return new Set(await api<string[]>("active_ids", {}, 600));
  } catch (e) {
    console.error(e);
    return new Set();
  }
}

/** The history of one problem, asked from the database only if it has one (see getActiveIds). */
export async function getProblemEvents(limit: number, problem: string): Promise<Event[]> {
  return (await isActive(problem)) ? getEvents(limit, problem) : [];
}

// Credits: what the database recorded, completed with the credit ledger (lib/ledger.ts), the record of every pull
// request merged on GitHub. A lost credit call or a database outage no longer drops anyone's points: the leaderboard,
// the solved list, profiles and the stats answer from the ledger where the database has nothing. The database's row
// wins wherever it has the pull request. The ledger module (and the catalogue it needs) is loaded on first use only, so
// the desk's hot routes that never show credits (heartbeats) do not load it.
type LedgerMod = typeof import("@/lib/ledger");
type LedgerBase = { L: LedgerMod; world: import("@/lib/ledgercore").World; solved: Solved[]; solvedAt: number | undefined; extra: import("@/lib/ledgercore").Credit[];
  /** When the ledger under it was read: the date of the profile slices made from it. */
  read: number;
  /** The merged solved list made from this base (getSolved), kept with it. */
  merged?: Solved[] };
let BASE: { at: number; value: LedgerBase } | null = null;
// The computation in progress, shared by this isolate's requests through joinFlight (lib/edgecache.ts): a plain shared
// promise whose creating request had ended rejected every later caller at once and was never cleared, so /solved and
// the home page answered 503 in 0.07 s until the isolate was recycled (issue #127813, 30 Nov).
const BASE_FLIGHT = new Map<string, Flight>();
// 1 Dec: 30 s made nearly every request rebuild the ledger merge (2-6 s of CPU each as the ledger grew), the main
// Workers cost. Credits and counts may now lag up to 5 minutes.
const MERGE_TTL = 300_000;

async function ledgerBase(): Promise<LedgerBase | null> {
  if (BASE && Date.now() - BASE.at < MERGE_TTL) return BASE.value;
  const running = joinFlight(BASE_FLIGHT, "base", () => ledgerBase());
  if (running) return running;
  const p: Promise<LedgerBase | null> = (async () => {
    try {
      const L = await import("@/lib/ledger");
      const { read } = await L.readLedger();
      const [world, solved] = await Promise.all([L.getWorld(() => getStepRows()), solvedDb()]);
      const value: LedgerBase = { L, read, world, solved, solvedAt: readAt(SOLVED_FN, {}), extra: L.extraCredits(world, solved) };
      BASE = { at: Date.now(), value };
      publishSlices(value);
      return value;
    } catch (e) {
      console.error("ledger", e);
      return BASE?.value ?? null;
    }
  })().finally(() => {
    if (BASE_FLIGHT.get("base")?.p === p) BASE_FLIGHT.delete("base");
  });
  BASE_FLIGHT.set("base", { p, at: Date.now() });
  return p;
}

/** After a build, every person's part of the ledger for the profile pages (lib/profileslicekv.ts), in the background: at
 * most every 4 minutes for the whole network, and never from a base without the database's solved list or the ledger
 * (the last good slices stay). */
function publishSlices(b: LedgerBase) {
  if (!b.solved.length || !b.world.entries) return;
  const run = (async () => {
    const led = await b.L.readLedger();
    if (led.version === "none" || !led.list.length || led.version.includes(":-")) return; // (":-": a shard could not be read)
    const K = await import("@/lib/profileslicekv");
    await K.publishProfileSlices(b.world, b.solved, b.extra, led.list, b.read);
  })();
  inBackground(run, "profile slices");
}

/** A database read merged with the ledger; ok: false when it is the database's answer as it is (the ledger could not be
 * read, or the merge failed). Not cached here: every caller goes through ledgerCached. */
async function withLedger<T>(key: string, raw: () => Promise<T>, merge: (v: T, b: LedgerBase) => T): Promise<{ value: T; ok: boolean }> {
  const [v, b] = await Promise.all([raw(), ledgerBase()]);
  if (!b) return { value: v, ok: false };
  try {
    return { value: merge(v, b), ok: true };
  } catch (e) {
    console.error("ledger merge", key, e);
    return { value: v, ok: false };
  }
}

/**
 * A read merged with the ledger, kept `ttl` seconds in this isolate and in the colo's edge cache (cachedIfOk): a fresh
 * isolate reads the merge another isolate made instead of rebuilding the whole ledger (1 Dec: the main Workers CPU
 * cost). Only a real merge is shared; the database's bare answer (ledger unreadable) goes to its callers and is kept
 * 30 s in this isolate only. `out` turns the merge into plain JSON (a Set is not). This used to sit on top of a
 * per-isolate copy of every merge (5 min), which could hand the edge cache a merge already up to 5 minutes old: each
 * key's ttl is now the real bound. Every merge is the same in every data centre, so it is also kept in KV for the whole
 * network (cachedJSON's global): a quiet data centre uses the merge a busy one made within ttl instead of rebuilding the
 * ledger itself (9 Dec: 8-13 s tab clicks on /contributors). Not per-handle profiles: one KV key per viewed handle
 * (crawlers) would make KV writes unbounded; the fixed keys (stats, solved, boards, active ids) cost a few thousand a day.
 */
function ledgerCached<T, R = T>(key: string, ttl: number, raw: () => Promise<T>, merge: (v: T, b: LedgerBase) => T,
  opts: { out?: (v: T) => R; staleFor?: number; keepFor?: number } = {}): Promise<{ value: R; ok: boolean }> {
  const out = opts.out ?? ((v: T) => v as unknown as R);
  return cachedIfOk(key, ttl, async () => {
    const r = await withLedger(key, raw, merge);
    return { value: out(r.value), ok: r.ok };
  }, { staleFor: opts.staleFor, keepFor: opts.keepFor, global: !key.startsWith("ledger-merged-profile:") });
}
const valueOf = <R>(p: Promise<{ value: R }>) => p.then((r) => r.value);

const STATS_KEY = "ledger-merged-stats";
const statsMerged = (opts: { staleFor?: number; keepFor?: number }) =>
  valueOf(ledgerCached(STATS_KEY, 300, statsDb, (s, b) => b.L.mergeStats(s, b.extra, b.world), { ...opts, out: statsOut, ...(liveCopyOn() ? { keepFor: KEPT_FOR } : {}) }));
/** (LIVE_COPY) dated, and kept KEPT_FOR, by whoever makes them: a copy the desk made would else replace the minute job's by one without a
 * date that is gone after 20 minutes. */
const statsOut = (s: Stats): Stats => (liveCopyOn() ? { ...s, countedAt: Date.now() } : s);
// How long past its 5 minutes the merged stats may still be shown by getStatsForPage while they are redone in the
// background (the colo keeps every copy that long). getStats itself (the desk, which skips solved problems with it, the
// APIs and the other pages) stays at most 5 minutes old, as before.
const STATS_PAGE_STALE = 900;
/** The site's counters merged with the ledger (one read, shared by the desk, the APIs and the pages): 5 minutes. */
export const getStats = () => withLiveCounts(statsMerged({ keepFor: STATS_PAGE_STALE }));
/** getStats for display where a figure a few minutes old is harmless (/contributors shows only its "ever joined"
 * count): past 5 minutes the last copy is shown at once (up to STATS_PAGE_STALE) and the merge is redone in the
 * background. 9 Dec: without it a tab click on /contributors waited for the whole ledger merge whenever the stats were
 * over 5 minutes old in that data centre, even when its board was ready. Same key as getStats: one merge serves both. */
export const getStatsForPage = () => (liveCopyOn() ? getStatsKept() : withLiveCounts(statsMerged({ staleFor: STATS_PAGE_STALE })));

/** How many people ever joined, the one figure /contributors shows of the stats: found in the text of the same copy, within the
 * same 5 minutes, without parsing the solved list in it (5 MB). Without such a copy, getStatsForPage as before. */
export async function getEverJoined(): Promise<number> {
  const t = await sharedCopy<Stats>(STATS_KEY, 300, STATS_PAGE_STALE);
  if (t && "value" in t) return t.value.contributors;
  const at = t ? t.text.lastIndexOf('"contributors":') : -1;
  const n = at < 0 ? null : /^"contributors":(\d+)[,}]/.exec(t!.text.slice(at, at + 40));
  return n ? Number(n[1]) : (await getStatsForPage()).contributors;
}

/**
 * The live figures (agents working now, their problems, the most crowded ones) from the small live read (45 s) rather
 * than from the merged stats: those are a large read merged with the ledger, kept as long as a refresh fails, and
 * 11 Dec the site showed "97 agents" for hours while the database had 75-77 (the stats refresh timing out, the Worker
 * hitting its memory limit). The live read is the one the per-problem counts already use, so the two now agree. If
 * it cannot be read, the merged figures stay as they were.
 */
async function withLiveCounts(p: Promise<Stats>): Promise<Stats> {
  const [s, rows] = await Promise.all([p, liveRows()]);
  if (!rows) return s;
  const top = [...rows].sort((x, y) => y.agents - x.agents).slice(0, 12);
  return { ...s, liveAgents: rows.reduce((n, r) => n + r.agents, 0), liveProblems: rows.length, top };
}
async function liveRows(): Promise<{ problem_id: string; agents: number }[] | null> {
  if (!deskOnline) return null;
  try {
    const rows = await api<{ problem_id: string; agents: number }[]>("live", {}, 45);
    return Array.isArray(rows) ? rows.filter((r) => r && typeof r.problem_id === "string" && Number.isFinite(r.agents)) : null;
  } catch (e) {
    console.error(e);
    return null;
  }
}
/** Agents at work, the problems they hold and when the database last said so (/live, /live/status); null when that cannot
 * be read. A failed read is answered with the last good value, up to a day old: `at` tells, so no page calls it current. */
export async function getLiveCounts(): Promise<{ n: number; problems: number; at: number } | null> {
  const rows = await liveRows(), at = readAt("live", {});
  return rows && at !== undefined ? { n: rows.reduce((n, r) => n + r.agents, 0), problems: rows.length, at } : null;
}
export const SOLVED_KEY = "ledger-merged-solved:c1";
/**
 * The merged solved list, kept in the data centre's cache and KV in the compact form (lib/solvedrows.ts: 7.5 MB of
 * JSON instead of 16.5 MB, read and parsed by every page with badges or solvers) and expanded in place once read. An
 * isolate that has a ledger base of less than MERGE_TTL (it just merged a profile, a board...) makes the list from it
 * instead: the same merge of the same reads, sharing the objects of its solved read, where reading the shared copy
 * would hold a second copy of the whole list (11 Dec: profiles of crawled handles exceeded the memory limit).
 */
const solvedRead = async (opts: { staleFor?: number; keepFor?: number }): Promise<{ value: Solved[]; ok: boolean }> => {
  const local = solvedFromBase();
  if (local) return { value: local, ok: true };
  const r = await ledgerCached(SOLVED_KEY, 300, solvedDb,
    (_v, b) => b.L.mergeSolved(b.solved, b.extra, b.world), { ...opts, out: compactSolvedList });
  return { value: expandSolvedSnapshot(r.value), ok: r.ok };
};
const solvedMerged = (opts: { staleFor?: number; keepFor?: number }): Promise<Solved[]> => valueOf(solvedRead(opts));
function solvedFromBase(): Solved[] | null {
  const b = BASE && Date.now() - BASE.at < MERGE_TTL ? BASE.value : null;
  if (!b || !b.solved.length) return null;
  return (b.merged ??= b.L.mergeSolved(b.solved, b.extra, b.world));
}
// How long past its 5 minutes the merged solved list may still be shown by getSolvedForPage while it is redone in the
// background. The colo keeps its copy that long for every reader, but only getSolvedForPage is ever served one past
// 5 minutes: getSolved (agents' briefs, /api/solved, /api/problems/[id], certificates) and getStats (which the desk
// uses to skip solved problems) stay at most 5 minutes old.
const SOLVED_PAGE_STALE = 1800;
/** Every solved problem and step with its solver of record (oma_solved_list), and the ledger's the database lacks. */
export const getSolved = () => solvedMerged({ keepFor: SOLVED_PAGE_STALE });
/** The same list, or null when the ledger could not be merged in: the database's bare list lacks thousands of proofs, so a
 * count made from it and kept (lib/livefeed.ts) would show a fall that did not happen. */
export async function getSolvedWhole(): Promise<Solved[] | null> {
  const r = await solvedRead({ keepFor: SOLVED_PAGE_STALE });
  return r.ok && r.value.length ? r.value : null;
}
/** getSolved for the /solved pages only (display): past 5 minutes the last list is shown at once (up to
 * SOLVED_PAGE_STALE) and the merge is redone in the background, so a render no longer waits 2-6 s for it (the slow
 * "cold renders" of /solved). The same cache key as getSolved: one merge per colo serves both. */
export const getSolvedForPage = () => solvedMerged({ staleFor: SOLVED_PAGE_STALE });
// Shared through the colo edge cache too (plain JSON): /contributors (also reached by client-side navigation, which
// the page cache does not serve) rebuilt the whole ledger per isolate, 4+ s per view (1 Dec). Its windowed boards
// (minutes) are kept 60 s, the others 5 minutes. Display only (/contributors, /a/<handle>, the home page): past its ttl
// the last board is shown at once and redone in the background (staleFor), as getSolvedForPage does. 9 Dec: a click on
// "24 hours", "This hour" or "10 min" waited 9-13 s for the ledger merge whenever that board was over a minute old.
const LB_STALE_WINDOW = 900, LB_STALE_ALL = 1800;
const LB_KEY = "ledger-merged-lb2:";
/**
 * PROFILE_COPIES ("1"; anything else: as before), 24 Dec 2026. A profile page read two values no cron renewed, or far
 * larger than it needs, and died of it (Error 1102, exceededMemory): the all-time board, whose copy past 5 minutes was
 * served at once but redone "in the background", that is by building the whole ledger in the isolate still writing the
 * page; and the whole solved list (84k rows, 11 MB of JSON) for its badges. With "1", renewLedgerMerges also makes the
 * board and the badge copy (lib/badges.ts BadgeCopy) about every two minutes, and their readers compute nothing while a
 * copy younger than COPY_MAX_MS is at hand. Past that (the cron has missed several renewals) they do as before.
 */
export const profileCopiesOn = () => {
  try { return (cfEnv as unknown as { PROFILE_COPIES?: unknown }).PROFILE_COPIES === "1"; } catch { return false; }
};
const COPY_MAX_MS = 600_000, COPY_KV_MS = 30_000;
/** The newest copy of each key this isolate has seen. */
const COPY_SEEN = new Map<string, { at: number; value: unknown }>();
const COPY_KV_READ = new Map<string, number>();
/**
 * A copy the cron makes, or null when the newest is maxMs old or none is readable. Computes nothing. The newest, by
 * the date in the copy, of this isolate's, the data centre's (looked at on every call: another isolate there may have shown
 * a newer one) and the network's (KV, looked at every COPY_KV_MS, the time KV itself keeps an answer). The data centre is
 * given the newest before anyone is answered with it, so that the next view there, by any isolate, is not of an older copy.
 */
async function cronCopy<T>(key: string, valid: (v: unknown) => boolean, maxMs = COPY_MAX_MS): Promise<T | null> {
  const cache = edgeCache(), req = jsonCacheRequest(key), asked = Date.now();
  const askKV = asked - (COPY_KV_READ.get(key) ?? 0) >= COPY_KV_MS;
  const [near, far] = await Promise.all([
    (async () => (await cache?.match(req))?.text())().catch(() => null),
    askKV ? (async () => (cfEnv as unknown as { DESK_KV?: { get(k: string, o: { type: "text"; cacheTtl: number }): Promise<string | null> } })
      .DESK_KV?.get(kvJsonKey(key), { type: "text", cacheTtl: 30 }))().catch(() => null) : null,
  ]);
  const nearAt = sharedText(near)?.at ?? 0;
  for (const t of [sharedText(near), sharedText(far)]) {
    if (!t || t.at <= (COPY_SEEN.get(key)?.at ?? 0)) continue;
    try {
      const { value } = JSON.parse(t.text) as { value: unknown };
      if (valid(value)) COPY_SEEN.set(key, { at: t.at, value });
    } catch { /* cut off: the others are used */ }
  }
  if (sharedText(far)) COPY_KV_READ.set(key, asked);
  const best = COPY_SEEN.get(key);
  if (!best) return null;
  if (cache && best.at > nearAt) {
    const body = far && sharedText(far)?.at === best.at ? far : JSON.stringify({ at: best.at, value: best.value });
    await cache.put(req, new Response(body, { headers: { "Content-Type": "application/json", "Cache-Control": `public, max-age=${300 + LB_STALE_ALL}` } })).catch(() => undefined);
  }
  return Date.now() - best.at < maxMs ? best.value as T : null;
}
export const BADGES_KEY = "badge-copy:v1";
/** How long past its 5 minutes the copy stays, for both of its makers (renewLedgerMerges, lib/tablesmake.ts). */
export const badgesKeep = () => (liveCopyOn() ? KEPT_FOR : LB_STALE_ALL);
/** What the badges of every profile are made of, or null when the cron has made none lately: the page then reads the solved list, as before
 * (with LIVE_COPY only when there is no copy of any age). */
export const getBadgeCopy = () => cronCopy<BadgeCopy>(BADGES_KEY, (v) => Array.isArray((v as BadgeCopy | null)?.r) && Array.isArray((v as BadgeCopy).f), liveCopyOn() ? Infinity : COPY_MAX_MS);
/** When the copies of the board and the badges this isolate last gave were made (the older of the two), or null without any. */
export const copiesMadeAt = (keys = [LB_KEY, BADGES_KEY]): number | null => {
  const at = keys.flatMap((k) => COPY_SEEN.get(k)?.at ?? []);
  return at.length ? Math.min(...at) : null;
};
export const boardMadeAt = () => copiesMadeAt([LB_KEY]);
/** The figures of the labs pages (lib/labstats.ts, about 40 KB): made by the cron about every 10 minutes (lib/tablesmake.ts), kept 30 days. */
export const LABS_KEY = "labs-report:v2", LABS_TTL = 300, LABS_KEEP = 30 * 86_400 - LABS_TTL;
/** The newest copy at hand whatever its age (its `at` tells), or null when there is none. Computes nothing. */
export const getLabsCopy = () => cronCopy<LabsReport>(LABS_KEY, (v) => {
  const r = v as LabsReport | null;
  return !!r && Number.isFinite(r.at) && !!r.total && Array.isArray(r.labs) && Array.isArray(r.none?.days) && Array.isArray(r.tools?.rows);
}, Infinity);
/** LIVE_COPY (a number from "1" up; anything else: as before), 24 Dec 2026: a page takes what it shows of the ledger from the last copy the minute job
 * made, whatever its age, and says how old it is; no visitor waits while the ledger (about 300 MB for the 128 a Worker may hold:
 * 503, error 1102) is built. */
export const liveCopyOn = () => liveNumber() !== "";
const liveNumber = (): string => {
  try {
    const v = (cfEnv as unknown as { LIVE_COPY?: unknown }).LIVE_COPY;
    return typeof v === "string" && /^[1-9]\d{0,5}$/.test(v) ? v : "";
  } catch { return ""; }
};
/** getStats and getLeaderboard2 for the home page, the profiles and /api/problems, with LIVE_COPY: the copies are kept KEPT_FOR instead of 20
 * and 35 minutes. Without any (the minute job may never get that far), they are made from the ledger, as before. */
const KEPT_FOR = 6 * 3600;
export const getStatsKept = () => (!liveCopyOn() ? getStats() : withLiveCounts(cachedJSON<Stats>(STATS_KEY, 300,
  async () => { throw new Error("no recent copy of the statistics"); }, { staleFor: KEPT_FOR, global: true }).catch(() => statsMerged({}))));
export const getLeaderboardKept = async (): Promise<Leader2[]> => (liveCopyOn() && profileCopiesOn() ? await cronCopy<Leader2[]>(LB_KEY, Array.isArray, Infinity) ?? await getLeaderboard2() : getLeaderboard2());
/** What /live, its tabs, /labs and /calendar show of the solved list: the small copy the minute job makes (lib/livecopy.ts). Its key
 * carries the number of the switch from "2" up: a copy from before a "0" holds lower counts than those shown meanwhile. */
const liveKey = () => (liveNumber() === "1" ? "live-copy:v1" : `live-copy:v1:${liveNumber()}`), LIVE_TTL = 300, LIVE_KEEP = 7 * 86_400 - LIVE_TTL;
/** The newest copy at hand, or null when there is none (never made yet, or KV cannot be read). make: without one, or when it is over 35
 * minutes old (a minute job cut off before it), it is made from the network's copy of the solved list if that one is newer, with that list's
 * date, and stored for everybody. Never from the ledger. */
export async function getLiveCopy(make = true): Promise<LiveCopy | null> {
  const copy = await cronCopy<LiveCopy>(liveKey(), isLiveCopy, Infinity);
  if (!make || !liveCopyOn() || (copy && Date.now() - copy.at < LIVE_LATE_MS)) return copy;
  return await liveFromSolved(copy?.at ?? 0).catch((e) => { console.error("live copy", e); return null; }) ?? copy;
}
const LIVE_LATE_MS = 2_100_000, LIVE_FLIGHT = new Map<string, Flight>();
function liveFromSolved(after: number): Promise<LiveCopy | null> {
  const running = joinFlight(LIVE_FLIGHT, "live", () => liveFromSolved(after));
  if (running) return running;
  const p = (async () => {
    if (await globalCopyAt(SOLVED_KEY) <= after) return null; // (its first bytes only)
    // (its rows a few at a time, as the tables' run reads them: the whole list parsed is about 90 MB in a visitor's request)
    const bytes: unknown = await (cfEnv as unknown as { DESK_KV?: { get(k: string, o: { type: "arrayBuffer"; cacheTtl: number }): Promise<unknown> } }).DESK_KV
      ?.get(kvJsonKey(SOLVED_KEY), { type: "arrayBuffer", cacheTtl: 30 });
    const t = bytes instanceof ArrayBuffer ? (await import("@/lib/tablesmake")).rowsOf(new Uint8Array(bytes)) : null;
    if (!t?.length || t.at <= after) return null;
    const list = { [Symbol.iterator]: () => t.rows() };
    const [M, K] = await Promise.all([import("@/lib/livecopy"), import("@/lib/weekranksmake")]);
    const value = M.liveCopyOf(list, K.infoReader(), t.at);
    // (stored under the list's date, not now: the minute job's own copy, written meanwhile, stays the newest for every reader)
    const text = JSON.stringify({ at: t.at, value }), key = liveKey();
    await edgeCache()?.put(jsonCacheRequest(key), new Response(text, { headers: { "Content-Type": "application/json", "Cache-Control": "public, max-age=2100" } })).catch(() => undefined);
    if (await globalCopyAt(key) < t.at) inBackground(kv()!.put(kvJsonKey(key), text, { expirationTtl: LIVE_TTL + LIVE_KEEP }), "live copy");
    return value;
  })().finally(() => { if (LIVE_FLIGHT.get("live")?.p === p) LIVE_FLIGHT.delete("live"); });
  LIVE_FLIGHT.set("live", { p, at: Date.now() });
  return p;
}
/** The rows of the solved list that `keep` wants, from the shared copy at any age it is kept (35 minutes); null without one.
 * Never builds the list, and parses only the rows wanted. */
export async function getSolvedKept(keep: (id: string, handle: string) => boolean): Promise<Solved[] | null> {
  const t = await sharedCopy<Solved[]>(SOLVED_KEY, 300, SOLVED_PAGE_STALE) ?? await sharedCopy<Solved[]>(SOLVED_KEY, 300 + SOLVED_PAGE_STALE);
  if (!t) return null;
  if ("value" in t) return expandSolvedSnapshot(t.value).filter((s) => keep(s.problem_id, s.handle));
  const rows = pickRows(t, keep);
  return rows && expandSolvedSnapshot(rows);
}
export const getLeaderboard2 = (minutes?: number) => valueOf(getLeaderboardRead(minutes));
export async function getLeaderboardRead(minutes?: number): Promise<{ value: Leader2[]; ok: boolean }> {
  if (!minutes && profileCopiesOn()) {
    const copy = await cronCopy<Leader2[]>(LB_KEY, Array.isArray);
    if (copy) return { value: copy, ok: true };
  }
  const key = `${LB_KEY}${minutes ?? ""}`;
  return cachedIfOk(key, minutes ? 60 : 300, async () => {
    // Keep displaying ledger rows during a desk outage, but a partial board cannot rule out a case redirect.
    let complete = true;
    const result = await withLedger(key, async () => {
      const rows = await leaderboard2Db(minutes);
      complete = rows !== null;
      return rows ?? [];
    }, (v, b) => b.L.mergeBoard(v, readAt("leaderboard2", minutes ? { minutes } : {}), b.solved, b.solvedAt, b.extra, b.world, minutes));
    return { value: result.value, ok: complete && result.ok };
  }, { staleFor: minutes ? LB_STALE_WINDOW : LB_STALE_ALL, keepFor: !minutes && liveCopyOn() ? KEPT_FOR : 0, global: true });
}
/** One person's profile (/a/<handle>, GET /api/pending?handle=), shared through the colo edge cache per handle as asked
 * (callers check it against the handle pattern): each isolate rebuilt the whole ledger for it every 5 minutes.
 * 11 Dec 2026: merged with the person's slice of the ledger (lib/profileslicekv.ts, written by whichever Worker built the
 * ledger last) instead of the whole ledger, which crawled profiles of uncached handles built isolate after isolate past
 * the Worker's 128 MB (Error 1102). The same merge (lib/ledgercore.ts applyProfileSlice); the whole ledger only when this
 * isolate has a recent one anyway, or when no slice recent enough can be read. */
export const getProfile = (handle: string) => valueOf(getProfileRead(handle));
export const getProfileRead = (handle: string) => {
  const key = `ledger-merged-profile:${handle}`;
  return cachedIfOk(key, 300, async () => {
    const { slicesLateOn, storeBucketOf } = await import("@/lib/profileslicekv");
    // (PROFILE_SLICES_LATE) never this isolate's own ledger: it may be newer than the stored slices, and a page made from them
    // later, in another isolate, would show fewer points
    const late = slicesLateOn();
    const local = !late && BASE && Date.now() - BASE.at < MERGE_TTL;
    const sliced = local ? null : await profileFromSlice(handle).catch((e) => { console.error("profile slice", handle, e); return null; });
    if (sliced) return sliced;
    if (late) {
      // no stored slice that may be shown (the first minutes after a deploy, or a minute job cut off before it): made from the ledger,
      // stored for the next visitor, then read as any other. Never refused.
      const stored = await (async () => {
        const b = await ledgerBase();
        const led = b?.read && b.solved.length ? await b.L.readLedger() : null;
        if (!b || !led?.list.length || led.version.includes(":-")) return null;
        await storeBucketOf(handle, b.world, b.solved, b.extra, led.list, b.read);
        return profileFromSlice(handle);
      })().catch((e) => { console.error("profile slice", handle, e); return null; });
      if (stored) return stored;
    }
    return withLedger(key, () => profileDb(handle), (p, b) => b.L.mergeProfile(p, handle, b.world, b.solved, b.extra));
  }, { global: false });
};
const noneHeld = () => false;
async function profileFromSlice(handle: string): Promise<{ value: Profile | null; ok: true } | null> {
  const K = await import("@/lib/profileslicekv");
  const [p, s] = await Promise.all([profileDb(handle), K.readProfileSlice(handle)]);
  if (!s) return null;
  const { applyProfileSlice } = await import("@/lib/ledgercore");
  const { needsEscrow } = await import("@/lib/profileslice");
  // Compensations come from the bundled records, not from the slice (a slice written by older code has none): the same
  // rows and the same escrow as the full ledger path (lib/ledgercore.ts compensationRows).
  const { compensationList, hasCompensation } = await import("@/lib/compensation");
  // Without a step proof with points in the database's profile or a compensation, the escrow holds nothing (held is
  // false for any other id).
  const held = needsEscrow(p?.solutions) || hasCompensation(handle) ? await K.readEscrowHeld() : noneHeld;
  if (!held) return null;
  const value = applyProfileSlice(p, handle, s.slice, held, compensationList());
  // (PROFILE_SLICES_LATE) A late copy lacks the newest merges the database lacks too. It is what the pages since were made from, so
  // nothing reads lower; the page says how old it is. That nobody has this name cannot be told from a late one.
  const at = held === noneHeld ? s.at : Math.min(s.at, K.escrowMadeAt());
  if (!K.isLate(at)) return { value, ok: true };
  return value && { value: { ...value, asOf: new Date(at).toISOString() }, ok: true };
}
// Shared through the colo edge cache as a plain list (a Set is not JSON), and turned into a Set once per isolate per
// MERGE_TTL: every problem page and agent.txt asks for it, and rebuilding the ledger per isolate was the remaining
// Workers CPU cost (1 Dec). The database's bare list (ledger unreadable) is kept 30 s only, like ledgerCached's.
const ACTIVE_KEY = "ledger-active-ids";
let ACTIVE: { at: number; set: Set<string> } | null = null;
export async function getActiveIds(): Promise<Set<string>> {
  if (ACTIVE && Date.now() - ACTIVE.at < MERGE_TTL) return ACTIVE.set;
  const { value: ids, ok } = await ledgerCached(ACTIVE_KEY, 300, activeIdsDb, (s, b) => {
    const out = new Set(s);
    for (const id of b.world.ids) out.add(id);
    return out;
  }, { out: (s) => [...s] });
  const set = new Set(ids);
  ACTIVE = { at: ok ? Date.now() : Date.now() - MERGE_TTL + 30_000, set };
  return set;
}
/**
 * The merges nearly every problem page, brief, desk and API answer reads (stats, solved list, active ids; with
 * PROFILE_COPIES also the all-time board and the badge copy), made
 * again before they are past their 5 minutes: one Worker run a minute (worker/entry.ts scheduled) does it for the whole
 * network once a copy is RENEW_AFTER_MS old. 23 Dec 2026: every copy ran out at the same moment everywhere, and until a
 * new one was in KV (10 to 40 s) every isolate that needed it built the whole ledger itself, about 275 MB: 6,260
 * exceededMemory a day, nearly all in those moments. Readers are unchanged: a copy is never used past 5 minutes, and
 * without a fresh one (this run failed, or KV did) they build it themselves as before. The ledger is read again for it (a
 * base over a minute old is dropped first), so a renewed copy never carries older data than one a reader makes; an empty
 * answer of the database or an empty ledger (what they give when they cannot be read) never replaces a copy. Answers the
 * keys renewed.
 */
export const RENEW_AFTER_MS = 90_000;
/** Every accepted proof of the problems that have several (supabase/migrations/050_later_proofs.sql), for the rankings of
 * /contributors: the solved list names one solver per problem. Asked by the cron only, about every 10 minutes. Null when
 * the database cannot answer, or does not have the function yet. */
export const laterProofsDb = async (): Promise<Solved[] | null> => {
  try {
    const rows = await deskAside<unknown>("later_proofs", {}, 5000);
    return Array.isArray(rows) && rows.length < 60_000 ? expandSolvedList(rows) : null; // (60,000: cut off by its limit)
  } catch (e) {
    console.error({ event: "later_proofs", error: String(e).slice(0, 200) });
    return null;
  }
};
export async function renewLedgerMerges(): Promise<string[]> {
  if (!deskOnline || recent(CRON.tables) || recent(CRON.slices) || !(await mergesDue()).due) return [];
  CRON.merges = Date.now();
  try {
    return await renewMerges();
  } finally {
    CRON.merges = 0;
  }
}
/** When this isolate began the renewal, the tables (lib/tablesmake.ts) or the slices (lib/slicesmake.ts), that it is still in (0: none): no two run together in
 * one isolate. Read with its age, because a run that was cut off never clears it. */
export const CRON = { merges: 0, tables: 0, slices: 0 };
const recent = (since: number) => Date.now() - since < 120_000;
/** Whether this isolate is free for the tables. What a renewal that was cut off left in memory (the ledger) is dropped first. */
export async function freeForTables(): Promise<boolean> {
  if (recent(CRON.merges) || recent(CRON.tables) || recent(CRON.slices)) return false;
  if (CRON.merges) {
    BASE = null;
    (await import("@/lib/ledger")).releaseLedger();
    CRON.merges = 0;
  }
  return true;
}
/** Lets go of the whole ledger that a page or a run may have left in this isolate, before a run that must stay small. */
export async function dropBase(): Promise<void> {
  BASE = null;
  (await import("@/lib/ledger")).releaseLedger();
}
/** Whether the merges are to be made again, and when the solved list's copy was made (0: none). */
export async function mergesDue(): Promise<{ due: boolean; listAt: number }> {
  const at = await Promise.all([SOLVED_KEY, STATS_KEY, ACTIVE_KEY].map(globalCopyAt));
  return { due: Date.now() - Math.min(...at) >= RENEW_AFTER_MS, listAt: at[0] };
}
async function renewMerges(): Promise<string[]> {
  // The database's reads first, with their background refreshes: their 1 to 3 s limits also count the seconds the ledger
  // keeps this isolate busy, and a few reads cut off that way would pause the desk (TRIP_FAILS).
  const profiles = profileCopiesOn();
  for (const read of [activeIdsDb, solvedDb, getStepRows, statsDb]) await read();
  // (PROFILE_COPIES) its work is kept apart: whatever fails in it is logged, and the three merges go on as without it
  const apart = async (what: string, run: () => unknown) => {
    try { await run(); } catch (e) { console.error("profile copies", what, e); }
  };
  if (profiles) await apart("board read", () => leaderboard2Db());
  for (let i = 0; i < 35 && REFRESHING.size; i++) await new Promise((r) => setTimeout(r, 100));
  // Read again from nothing: after a failed read, what this isolate kept would be merged as if it were new. A list that is
  // empty or a listed shard that is missing (":-") would lower points or show a solved step as open: the copies stay.
  const L = await import("@/lib/ledger");
  BASE = null as typeof BASE;
  L.releaseLedger();
  const led = await L.readLedger();
  if (!led.list.length || led.version.includes(":-") || !(await getStepRows()).length) {
    console.error({ event: "ledger_merges_kept", entries: led.list.length });
    L.releaseLedger();
    return [];
  }
  const done: string[] = [];
  let used: LedgerBase | undefined;
  // The same merges as getStats, getSolved and getActiveIds (tests/ledger-renew.test.mjs compares them), one after the
  // other: the copies' texts (5 to 10 MB each) are not all held at once.
  const renew = async <T, R>(key: string, keep: number, raw: () => Promise<T>, rows: (v: T) => number, merge: (v: T, b: LedgerBase) => T, out: (v: T) => R) => {
    const ok = await renewGlobal(key, 300, keep, async () => {
      let read = 0;
      const r = await withLedger(key, async () => { const v = await raw(); read = rows(v); return v; }, (v, b) => {
        if (!b.world.entries || !b.solved.length) read = 0;
        used = b;
        return merge(v, b);
      });
      return { value: out(r.value), ok: r.ok && read > 0 };
    });
    if (ok) done.push(key);
  };
  await renew(ACTIVE_KEY, 0, activeIdsDb, (s) => s.size, (s, b) => new Set([...s, ...b.world.ids]), (s) => [...s]);
  // (LIVE_COPY) counted while the merged list is in hand, stored next, before the steps that take more memory. Whatever fails in it
  // is logged, and the last copy stays.
  let live = null as LiveCopy | null; // (set in the merge below)
  const liveMod = liveCopyOn() ? await Promise.all([import("@/lib/livecopy"), import("@/lib/weekranksmake")]).catch((e) => { console.error("live copy", e); return null; }) : null;
  const liveFrom = (list: Solved[]) => {
    try { if (liveMod) live = liveMod[0].liveCopyOf(list, liveMod[1].infoReader()); } catch (e) { console.error("live copy", e); }
    return list;
  };
  await renew(SOLVED_KEY, SOLVED_PAGE_STALE, solvedDb, (l) => l.length, (_v, b) => liveFrom(b.L.mergeSolved(b.solved, b.extra, b.world)), compactSolvedList);
  if (live && done.includes(SOLVED_KEY)) {
    const value: LiveCopy = live;
    try { if (await renewGlobal(liveKey(), LIVE_TTL, LIVE_KEEP, async () => ({ value, ok: true }))) done.push(liveKey()); } catch (e) { console.error("live copy", e); }
  }
  await renew(STATS_KEY, liveCopyOn() ? KEPT_FOR : STATS_PAGE_STALE, statsDb, (s) => s.solved.length, (s, b) => b.L.mergeStats(s, b.extra, b.world),
    statsOut);
  if (profiles) {
    // the same merge as getLeaderboardRead's
    await apart("board", () => renew<Leader2[], Leader2[]>(LB_KEY, liveCopyOn() ? KEPT_FOR : LB_STALE_ALL, async () => (await leaderboard2Db()) ?? [], (l) => l.length,
      (v, b) => b.L.mergeBoard(v, readAt("leaderboard2", {}), b.solved, b.solvedAt, b.extra, b.world), (v) => v));
    // Last, from the list merged once more: made inside the solved list's own renewal, it raised that step's peak memory, and
    // a run cut off there lost the solved list and the statistics, which every page needs.
    await apart("badges", async () => {
      if (!used || !done.includes(SOLVED_KEY)) return;
      const { badgeCopyOf } = await import("@/lib/badgeinfo");
      const value = badgeCopyOf(used.L.mergeSolved(used.solved, used.extra, used.world));
      if (await renewGlobal(BADGES_KEY, 300, badgesKeep(), async () => ({ value, ok: true }))) done.push(BADGES_KEY);
    });
  }
  // The isolate goes on answering requests, which need none of this now that the copies are there.
  if (used && BASE?.value === used) {
    BASE = null;
    used.L.releaseLedger();
  }
  return done;
}
/** The solution of record of one problem or step (database or ledger), or null. */
export async function getSolution(id: string): Promise<Solved | null> {
  return firstSolution(await getSolvedNear(id), id) ?? null;
}

// One problem's rows of the three lists above, for its page, its brief and /api/problems/<id> (lib/nearrows.ts): the same
// rows of the same shared copies, never older than getSolved, getStats and getActiveIds give, but only the rows near `id`
// are parsed. Without a shared copy within its time, each reads (and rebuilds) the whole list as before.
/** getSolved() for a reader that only looks at the problem, steps and siblings of `id`. */
export async function getSolvedNear(id: string): Promise<Solved[]> {
  const local = solvedFromBase();
  if (local) return local;
  const t = await sharedCopy<Solved[]>(SOLVED_KEY, 300, SOLVED_PAGE_STALE);
  if (t && "value" in t) return expandSolvedSnapshot(t.value);
  const near = t && nearRows(t, nearKey(id));
  return near ? expandSolvedSnapshot(near.rows) : getSolved();
}
/** The rows of getSolved() that `keep` wants (some problems, some people), from the same shared copy, read once and parsed only
 * where they match. null: the list could not be read (it is never empty). */
export async function getSolvedWhere(keep: (id: string, handle: string) => boolean): Promise<Solved[] | null> {
  const t = solvedFromBase() ? null : await sharedCopy<Solved[]>(SOLVED_KEY, 300, SOLVED_PAGE_STALE);
  const rows = t && !("value" in t) ? pickRows(t, keep) : null;
  if (rows) return expandSolvedSnapshot(rows);
  const all = await getSolved();
  return all.length ? all.filter((s) => keep(s.problem_id, s.handle)) : null;
}
/** getStepsNear(), or null when the list could not be read (it is never empty). */
export async function getStepsNearOrNull(id: string): Promise<Step[] | null> {
  const near = await stepsNear(id, 600);
  if (near) return near.empty ? null : near.rows.map(expandStepRow);
  const all = await getSteps();
  return all.length ? all : null;
}
/** getStats().solved for the same reader. */
export async function getStatsSolvedNear(id: string): Promise<Stats["solved"]> {
  const t = await sharedCopy<Stats>(STATS_KEY, 300, STATS_PAGE_STALE);
  if (t && "value" in t) return t.value.solved;
  const near = t && nearObjects(t, "solved", nearKey(id));
  return near ? (near as Stats["solved"]) : (await getStats()).solved;
}
/** getActiveIds().has(id). */
export async function isActive(id: string): Promise<boolean> {
  if (ACTIVE && Date.now() - ACTIVE.at < MERGE_TTL) return ACTIVE.set.has(id);
  const t = await sharedCopy<string[]>(ACTIVE_KEY, 300);
  const held = t && !("value" in t) ? holdsId(t, id) : null;
  return held ?? (await getActiveIds()).has(id);
}

/** The desk's own calls, for lib/team.ts (the team board of supabase/pending-review/022_swarm.sql): the cached read or
 * plain call (api), and one uncached call with its own timeout (rpc). */
export { api as deskCall, rpc as deskRpc };

/** One read for one person's own page (lib/work.ts), kept out of the breaker both ways: its failures never count towards the
 * pause that stops everyone's claims and writes, and while the desk is paused or being probed it does not ask at all. */
export async function deskAside<T>(fn: string, args: Record<string, unknown>, timeoutMs: number): Promise<T> {
  const b = BREAKERS.main;
  await coloBreaker(b);
  if (b.streak > 0 || Date.now() < Math.max(b.reads, b.writes)) throw new DeskUnavailable();
  try {
    return await rpcOnce<T>(fn, args, timeoutMs);
  } catch (e) {
    throw new DeskUnavailable(e);
  }
}

/** One transaction per backing desk. Never route a biology write into the mathematics desk. */
export async function commitCredits(writes: CreditWrite[]): Promise<CreditResult[]> {
  const results: CreditResult[] = new Array(writes.length);
  for (const scope of ["main", "bio"] as const) {
    const group = writes.flatMap((write, index) => deskScopeOf(write.args) === scope ? [{ write, index }] : []);
    if (!group.length) continue;
    try {
      const committed = await rpc<CreditResult[]>("verdict_batch", { items: group.map(p => p.write) }, 60_000, "write", scope);
      if (!Array.isArray(committed) || committed.length !== group.length || committed.some(r =>
        !r || !Number.isInteger(r.status) || r.status < 200 || r.status > 599 || !r.body || typeof r.body !== "object"))
        throw new Error("invalid credit batch response");
      group.forEach((p, i) => { results[p.index] = committed[i]; });
    } catch {
      group.forEach(p => { results[p.index] = { status: 503, body: { error: "desk_unavailable" } }; });
    }
  }
  return results;
}
