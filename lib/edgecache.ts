/**
 * Caches a computed JSON value for `ttl` seconds: in this isolate's memory, then in the data centre's Cache API
 * (shared by every isolate there; not billed, unlike Workers Cache). Identical concurrent computations run once.
 * For public, read-only values only.
 */
import * as cfWorkers from "cloudflare:workers";
const INFLIGHT = new Map<string, Flight>();

/**
 * Identical concurrent computations are shared between requests, but on Workers a promise belongs to the request that
 * created it: once that request has ended (answered, or cancelled because its visitor left), another request awaiting
 * it is rejected with "This promise was created by a request that has since ended, so it can never settle", and the
 * entry was never removed (its finally never ran), so every later request of that isolate failed the same way: 503 on
 * /api/problems, empty live data on pages. A joiner whose computation died that way runs its own; an entry older
 * than FLIGHT_MAX_MS is not joined at all.
 */
export type Flight = { p: Promise<unknown>; at: number };
const FLIGHT_MAX_MS = 15_000;
export const crossRequest = (e: unknown) => e instanceof Error && /request that has since ended|different request context/i.test(e.message);
export function joinFlight<T>(flights: Map<string, Flight>, key: string, again: () => Promise<T>): Promise<T> | null {
  const f = flights.get(key);
  if (!f) return null;
  if (Date.now() - f.at > FLIGHT_MAX_MS) {
    flights.delete(key);
    return null;
  }
  return (f.p as Promise<T>).catch((e) => {
    if (!crossRequest(e)) throw e;
    if (flights.get(key) === f) flights.delete(key);
    return again();
  });
}
const ORIGIN = (process.env.SITE_URL ?? process.env.NEXT_PUBLIC_SITE_URL ?? "https://lefttosolve.com").replace(/\/$/, "");

/** The data centre's Cache API (caches.default), or null where the runtime has none. */
export function edgeCache(): Cache | null {
  try {
    return (globalThis as unknown as { caches?: { default?: Cache } }).caches?.default ?? null;
  } catch {
    return null;
  }
}

/** The data centre's cache key of a JSON value (never served to visitors: only these modules read it). */
export const jsonCacheRequest = (key: string) => new Request(`${ORIGIN}/__json_cache/${encodeURIComponent(key)}`);

/** ctx.waitUntil of the current request (cloudflare:workers exports it), or null where the runtime has none. */
function waitUntilFn(): ((p: Promise<unknown>) => void) | null {
  try {
    const w = (cfWorkers as unknown as { waitUntil?: (p: Promise<unknown>) => void }).waitUntil;
    return typeof w === "function" ? w : null;
  } catch {
    return null;
  }
}

/** Runs p after the response where the runtime allows it (waitUntil), else lets it run on; its failure is logged only. */
export function inBackground(p: Promise<unknown>, label: string) {
  const safe = p.catch((e) => console.error(label, e));
  const later = waitUntilFn();
  if (!later) return;
  try {
    later(safe);
  } catch {
    // no request context to wait in: it runs on as it is
  }
}

/** chars: this isolate's measure of a copy's size, the length of its JSON, counted twice when the JSON has a character
 * outside Latin-1 (V8 then keeps such a string at two bytes a character). */
type Entry<T> = { at: number; value: T; chars?: number };
const ageOf = (e: { at: number }) => Date.now() - e.at;
const charsOf = (json: string) => (/[^\u0000-\u00ff]/.test(json) ? 2 * json.length : json.length);

/**
 * This isolate's copies, in two pools, each least recently used first and bounded by count and by size (chars): values
 * of LARGE_CHARS or more (the merged solved list, ~13.6M; the stats, ~2.2M; the boards) and the others (one per
 * problem, query or handle). The whole cache used to be cleared once it passed 500 keys, so the per-problem keys kept
 * pushing the large shared values out, and every isolate fetched and parsed them again (or recomputed them). Only the
 * least recently used copy of a full pool goes now, and small values never evict a large one. A copy's age still
 * decides whether it is used (ttl), as before; a value larger than its whole pool is kept alone. The large pool holds
 * the solved list and the stats together even when both count double (27.2M + 4.4M).
 */
type Pool = { map: Map<string, Entry<unknown>>; chars: number; maxKeys: number; maxChars: number };
const LARGE_CHARS = 256 * 1024;
const LARGE: Pool = { map: new Map(), chars: 0, maxKeys: 8, maxChars: 48_000_000 };
const SMALL: Pool = { map: new Map(), chars: 0, maxKeys: 500, maxChars: 8_000_000 };

/** This isolate's copy of key (whatever its age), now the most recently used. */
function recall<T>(key: string): Entry<T> | undefined {
  for (const pool of [LARGE, SMALL]) {
    const e = pool.map.get(key);
    if (!e) continue;
    pool.map.delete(key);
    pool.map.set(key, e);
    return e as Entry<T>;
  }
  return undefined;
}

function drop(key: string) {
  for (const pool of [LARGE, SMALL]) {
    const old = pool.map.get(key);
    if (!old) continue;
    pool.map.delete(key);
    pool.chars -= old.chars ?? 0;
  }
}

function remember(key: string, e: Entry<unknown>) {
  drop(textKey(key)); // (one form of a key per isolate: the parsed value replaces the text of sharedCopy)
  drop(key);
  const pool = (e.chars ?? 0) >= LARGE_CHARS ? LARGE : SMALL;
  pool.map.set(key, e);
  pool.chars += e.chars ?? 0;
  while (pool.map.size > 1 && (pool.map.size > pool.maxKeys || pool.chars > pool.maxChars)) {
    const [k, oldest] = pool.map.entries().next().value as [string, Entry<unknown>];
    pool.map.delete(k);
    pool.chars -= oldest.chars ?? 0;
  }
}

/** The data centre's copy of a key (stored by any isolate there), or null. */
async function fromColo<T>(req: Request): Promise<Entry<T> | null> {
  const cache = edgeCache();
  if (!cache) return null;
  const hit = await cache.match(req).catch(() => undefined);
  if (!hit) return null;
  const text = await hit.text().catch(() => null);
  if (text === null) return null;
  try {
    const e = JSON.parse(text) as Entry<T> | null;
    if (e && typeof e === "object") e.chars = charsOf(text);
    return e;
  } catch {
    return null;
  }
}

/**
 * The global tier (opts.global): Workers KV, one copy for the whole network, between the data centre's cache and the
 * computation. The data centre's cache is per data centre, so every data centre recomputed each value itself once per
 * ttl: for the reads merged with the ledger (lib/db.ts ledgerCached) that is a rebuild of the whole ledger, 2-6 s of
 * CPU inside the request of whoever came first (9 Dec: the "24 hours" / "10 min" tabs of /contributors took 8-13 s in
 * quiet data centres while busy ones had the same board ready). A copy any data centre computed within ttl is now used
 * as is; its `at` (when it was computed) decides freshness exactly as in the data centre's cache, so no value is used
 * older than it would be otherwise. KV is eventually consistent (about a minute): at worst a data centre does not see a
 * newer copy yet and computes the value itself, as before. Writes go after the response (waitUntil), one per key per
 * computation; values over KV_MAX_CHARS are never written.
 */
type KVText = { get(k: string, o: { type: "text"; cacheTtl?: number }): Promise<string | null>; put(k: string, v: string, o?: { expirationTtl?: number }): Promise<void> };
const KV_MAX_CHARS = 20_000_000;
export const kvJsonKey = (key: string) => `json1:${key}`;

function globalKV(): KVText | null {
  try {
    const env = (cfWorkers as unknown as { env?: { DESK_KV?: KVText } }).env;
    return env?.DESK_KV ?? null;
  } catch {
    return null;
  }
}

/** The network's copy of a key (stored by any data centre), or null (also on any error). */
async function fromKV<T>(key: string): Promise<{ e: Entry<T>; text: string } | null> {
  const store = globalKV();
  if (!store) return null;
  try {
    const text = await store.get(kvJsonKey(key), { type: "text", cacheTtl: 30 });
    if (typeof text !== "string") return null;
    const e = JSON.parse(text) as Entry<T> | null;
    if (!e || typeof e !== "object" || typeof e.at !== "number") return null;
    e.chars = charsOf(text);
    return { e, text };
  } catch {
    return null;
  }
}

/** Stores a copy read from KV in the data centre's cache too (after the response), so the data centre's other
 * isolates find it there. Kept ttl + keep seconds, as computeAndStore does. */
function shareWithColo(req: Request, body: string, ttl: number, keep: number) {
  const cache = edgeCache();
  if (!cache) return;
  inBackground(cache.put(req, new Response(body, { headers: { "Content-Type": "application/json", "Cache-Control": `public, max-age=${ttl + keep}` } })), "cachedJSON colo put");
}

/** The newest of the data centre's copy and (global keys) the network's: the network's is read only when the data
 * centre has none within ttl. A copy from KV within ttl is also stored in the data centre's cache. */
async function fromShared<T>(key: string, req: Request, ttl: number, keep: number, global: boolean): Promise<Entry<T> | null> {
  const got = await fromColo<T>(req);
  if (!global || (got && ageOf(got) < ttl * 1000)) return got;
  const kv = await fromKV<T>(key);
  if (!kv || (got && got.at >= kv.e.at)) return got;
  if (ageOf(kv.e) < ttl * 1000) shareWithColo(req, kv.text, ttl, keep);
  return kv.e;
}

/** Computes the value and stores it in this isolate and in the data centre's cache (kept ttl + keep seconds there, so
 * that readers with staleFor can still use it once it is past ttl; its `at` decides freshness, not the cache's age);
 * a global key also in KV (after the response). */
async function computeAndStore<T>(key: string, req: Request, ttl: number, keep: number, compute: () => Promise<T>, global = false, writes?: Promise<boolean>[], madeAt?: number): Promise<T> {
  const value = await compute();
  const at = madeAt ?? Date.now();
  const cache = edgeCache();
  let body: string | null = null;
  let failed: unknown = null;
  try {
    body = JSON.stringify({ at, value });
  } catch (e) {
    failed = e;
  }
  remember(key, { at, value, chars: body === null ? 0 : charsOf(body) });
  const store = global && body !== null && body.length <= KV_MAX_CHARS ? globalKV() : null;
  if (store && body !== null) {
    const text = body;
    // KV's shortest expiration is 60 s; `at` still decides freshness.
    const put = (async () => store.put(kvJsonKey(key), text, { expirationTtl: Math.max(60, ttl + keep) }))();
    writes?.push(put.then(() => true, () => false));
    inBackground(put, "cachedJSON kv put");
  }
  if (cache) {
    if (body === null) throw failed;
    await cache
      .put(req, new Response(body, { headers: { "Content-Type": "application/json", "Cache-Control": `public, max-age=${ttl + keep}` } }))
      .catch(() => undefined);
  }
  return value;
}

/** When the network's copy of a global key was made (ms), or 0 without one (or on any error). Only the start of the copy is
 * read, never the whole text: the largest is about 10 MB. */
export async function globalCopyAt(key: string): Promise<number> {
  try {
    const env = (cfWorkers as unknown as { env?: { DESK_KV?: { get(k: string, o: { type: "stream"; cacheTtl?: number }): Promise<ReadableStream<Uint8Array> | null> } } }).env;
    const body = await env?.DESK_KV?.get(kvJsonKey(key), { type: "stream", cacheTtl: 30 });
    return body ? await copyMadeAt(body) : 0;
  } catch {
    return 0;
  }
}
/** When a copy was made, from its first bytes; the rest is not read. 0 when it is not one, or on any error. like: how a copy of another
 * form begins (lib/profileslicekv.ts). */
export async function copyMadeAt(body: ReadableStream<Uint8Array>, like = HEAD): Promise<number> {
  try {
    const reader = body.getReader();
    const decoder = new TextDecoder();
    let head = "";
    while (head.length < 40) {
      const { done, value } = await reader.read();
      if (done) break;
      head += decoder.decode(value.subarray(0, 64), { stream: true });
    }
    await reader.cancel().catch(() => undefined);
    return Number(like.exec(head)?.[1] ?? 0);
  } catch {
    return 0;
  }
}

/**
 * Computes a global key again before its copy is past ttl and shares it like any computation, whatever copies there are
 * (lib/db.ts renewLedgerMerges, from the cron). ok false (a fallback) is not shared, as in cachedIfOk: the copies stay as
 * they are. keep: the key's keepFor or staleFor. Answers whether the value was shared. writes, when given, receives the KV
 * write (true once it is stored, false when it failed), for a caller that must not go on before it. madeAt: the copy's date, when what it
 * is made from is older than this moment.
 */
export async function renewGlobal<T>(key: string, ttl: number, keep: number, compute: () => Promise<{ value: T; ok: boolean }>, writes?: Promise<boolean>[], madeAt?: number): Promise<boolean> {
  const { value, ok } = await compute();
  if (!ok) return false;
  await computeAndStore(key, jsonCacheRequest(key), ttl, keep, async () => value, true, writes, madeAt);
  drop(key);   // the copy is in the shared caches; this isolate does not keep it in memory
  return true;
}

/** A copy another isolate of the data centre stored within ttl is used as is; only without one is the value computed. */
async function fromColoOrCompute<T>(key: string, req: Request, ttl: number, keep: number, compute: () => Promise<T>, global = false): Promise<T> {
  const got = await fromShared<T>(key, req, ttl, keep, global);
  if (got && ageOf(got) < ttl * 1000) {
    remember(key, got);
    return got.value;
  }
  return computeAndStore(key, req, ttl, keep, compute, global);
}

/**
 * Computations of a key running in this isolate (a background refresh, or one a caller waits for), one per key, so a
 * stale-while-revalidate refresh and a reader that may not be served a stale value never compute the same key twice.
 * Bounded: an entry is only cleared by its promise's finally, which never runs if the waitUntil it lives in is cut off
 * (wall or CPU limit, or a request that has since ended), so an entry older than REFRESH_MAX_MS counts as gone and is
 * replaced; and at most REFRESH_MAX_KEYS keys are tracked at once (past that, a caller computes while it waits, as
 * without staleFor).
 */
const REFRESHING = new Map<string, Flight>();
const REFRESH_MAX_MS = 60_000;
const REFRESH_MAX_KEYS = 64;

function liveRefresh(key: string): Flight | null {
  const f = REFRESHING.get(key);
  if (!f) return null;
  if (ageOf(f) < REFRESH_MAX_MS) return f;
  REFRESHING.delete(key);
  return null;
}

/** Registers a computation of key (null if REFRESH_MAX_KEYS keys are already being computed). */
function track<T>(key: string, run: () => Promise<T>): Flight | null {
  if (REFRESHING.size >= REFRESH_MAX_KEYS) for (const k of [...REFRESHING.keys()]) liveRefresh(k);
  if (REFRESHING.size >= REFRESH_MAX_KEYS) return null;
  const f: Flight = { p: Promise.resolve(), at: Date.now() };
  f.p = run().finally(() => { if (REFRESHING.get(key) === f) REFRESHING.delete(key); });
  REFRESHING.set(key, f);
  return f;
}

/** Starts a background recomputation (after the response, through waitUntil) unless one of this key is running. False
 * when it cannot (no waitUntil in this runtime or request, or too many keys tracked): the caller then waits for the
 * value (joining the computation if one was started). */
function refreshLater<T>(key: string, req: Request, ttl: number, keep: number, compute: () => Promise<T>, global = false): boolean {
  const later = waitUntilFn();
  if (!later) return false;
  if (liveRefresh(key)) return true;
  const f = track(key, () => fromColoOrCompute(key, req, ttl, keep, compute, global));
  if (!f) return false;
  try {
    later(f.p.catch((e) => console.error("cachedJSON refresh", key, e)));
  } catch {
    return false; // no request context to wait in: the caller waits for this computation (it joins REFRESHING)
  }
  return true;
}

/** Waits for the computation of key running in this isolate, or runs one (tracked, so a refresh does not repeat it).
 * Only keys kept past ttl (keepFor/staleFor) are tracked: no other key is ever refreshed in the background, and those
 * behave exactly as before. */
function computeOrJoin<T>(key: string, req: Request, ttl: number, keep: number, compute: () => Promise<T>, global = false): Promise<T> {
  if (keep <= 0) return computeAndStore(key, req, ttl, keep, compute, global);
  const r = liveRefresh(key);
  if (r) {
    return (r.p as Promise<T>).catch((e) => {
      if (crossRequest(e) && REFRESHING.get(key) === r) REFRESHING.delete(key);
      return computeAndStore(key, req, ttl, keep, compute, global);
    });
  }
  const f = track(key, () => computeAndStore(key, req, ttl, keep, compute, global));
  return f ? (f.p as Promise<T>) : computeAndStore(key, req, ttl, keep, compute, global);
}

/**
 * staleFor (seconds, default 0): stale-while-revalidate. Once the value is past ttl, the data centre's copy is read
 * first and used if it is within ttl (another isolate refreshed it). Only when it is not is the newest copy at hand
 * (this isolate's or the data centre's) returned at once if it is younger than ttl + staleFor, and recomputed in the
 * background (1 Dec: the ledger merge behind getSolved, 2-6 s of CPU, ran inside whichever /solved render came first
 * after the 5-minute ttl: the 4 s "cold renders"). Without staleFor a value past ttl is never returned.
 * keepFor (seconds, default staleFor): how long past ttl the data centre keeps its copy, for readers of the same key
 * that pass staleFor. A reader without staleFor whose key is being refreshed in the background waits for that refresh
 * instead of computing the value a second time.
 * global (default false): the value is the same in every data centre (no per-request or per-place input), and is also
 * kept in Workers KV for the whole network (see globalKV): a data centre without a copy within ttl uses the network's
 * before computing one. For values computed at a real cost only (one KV write per computation).
 */
export async function cachedJSON<T>(key: string, ttl: number, compute: () => Promise<T>,
  opts: { staleFor?: number; keepFor?: number; global?: boolean } = {}): Promise<T> {
  const staleFor = Math.max(0, opts.staleFor ?? 0);
  const global = opts.global === true;
  const keep = Math.max(staleFor, opts.keepFor ?? 0);
  const m = recall<T>(key);
  if (m && ageOf(m) < ttl * 1000) return m.value;
  // A reader with staleFor may be answered with a stale value: readers without it never join its flight.
  const flight = staleFor > 0 ? `${key}\u0000stale` : key;
  const running = joinFlight(INFLIGHT, flight, () => cachedJSON(key, ttl, compute, opts));
  if (running) return running;
  const req = jsonCacheRequest(key);
  const p = (async () => {
    const got = await fromShared<T>(key, req, ttl, keep, global);
    if (got && ageOf(got) < ttl * 1000) {
      remember(key, got);
      return got.value;
    }
    if (staleFor > 0) {
      const mine = recall<T>(key);
      const best = mine && (!got || mine.at >= got.at) ? mine : got;
      if (best && ageOf(best) < (ttl + staleFor) * 1000 && refreshLater(key, req, ttl, keep, compute, global)) {
        if (best !== mine) remember(key, best);
        return best.value;
      }
    }
    return computeOrJoin(key, req, ttl, keep, compute, global);
  })().finally(() => { if (INFLIGHT.get(flight)?.p === p) INFLIGHT.delete(flight); });
  INFLIGHT.set(flight, { p, at: Date.now() });
  return p as Promise<T>;
}

/** A shared copy as JSON text: JSON.stringify({ at, value }), and when it was made. uses, index: lib/nearrows.ts rowIndex. */
export type SharedText = { at: number; text: string; uses?: number; index?: { heads: Int32Array; rows: Int32Array } | null };
const HEAD = /^\{"at":(\d+),"value":/;

/** The text of a shared copy with the time it was made, or null when it is not one. */
export function sharedText(text: unknown): SharedText | null {
  if (typeof text !== "string" || !text.endsWith("}")) return null;
  const m = HEAD.exec(text.slice(0, 40));
  return m ? { at: Number(m[1]), text } : null;
}

/** The key of a text in the pools above, next to the parsed values and within the same bounds. */
const textKey = (key: string) => `${key}#text`;
const TEXT_FLIGHTS = new Map<string, Flight>();

/**
 * The shared copy of a cachedJSON key as it is stored, for a reader that needs a few rows of a large list
 * (lib/nearrows.ts): this isolate's parsed value when it has one ({ value }), else the text of the data centre's copy or
 * (global keys) the network's, not parsed. Only a copy within ttl, exactly as cachedJSON without staleFor; null when there
 * is none, and the reader then calls cachedJSON, which computes and shares it as before. keep: the key's keepFor, for the
 * copy handed from KV to the data centre. The text is kept in this isolate until it is past ttl, in the pool of its size
 * like a parsed value.
 */
export async function sharedCopy<T>(key: string, ttl: number, keep = 0): Promise<{ value: T } | SharedText | null> {
  const fresh = (e: { at: number } | null | undefined) => !!e && ageOf(e) < ttl * 1000;
  const parsed = recall<T>(key);
  if (parsed && fresh(parsed)) return { value: parsed.value };
  const mine = recall<SharedText>(textKey(key));
  if (mine && fresh(mine)) return mine.value;
  drop(textKey(key));
  const running = joinFlight(TEXT_FLIGHTS, key, () => sharedCopy<T>(key, ttl, keep));
  if (running) return running;
  const p = (async (): Promise<{ value: T } | SharedText | null> => {
    const req = jsonCacheRequest(key);
    const hit = await edgeCache()?.match(req).catch(() => undefined);
    let t = hit ? sharedText(await hit.text().catch(() => null)) : null;
    if (!fresh(t)) {
      t = sharedText(await globalKV()?.get(kvJsonKey(key), { type: "text", cacheTtl: 30 }).catch(() => null));
      if (!t || !fresh(t)) return null;
      shareWithColo(req, t.text, ttl, keep);
    }
    const now = recall<T>(key); // (parsed by another reader while this one waited)
    if (now && fresh(now)) return { value: now.value };
    drop(key); // (a parsed copy past its ttl: the fresh text replaces it)
    remember(textKey(key), { at: t!.at, value: t, chars: charsOf(t!.text) });
    return t;
  })().finally(() => { if (TEXT_FLIGHTS.get(key)?.p === p) TEXT_FLIGHTS.delete(key); });
  TEXT_FLIGHTS.set(key, { p, at: Date.now() });
  return p;
}

/** A computed value cachedIfOk may not share: carried through cachedJSON as a rejection, so nothing stores it. */
class Unshared extends Error {
  value: unknown;
  constructor(value: unknown) {
    super("unshared fallback");
    this.value = value;
  }
}
const UNSHARED = new Map<string, Entry<unknown>>();
const UNSHARED_MS = 30_000;

/**
 * cachedJSON for a value that is not always complete: compute answers { value, ok }, and only a value with ok is
 * stored (in this isolate and the data centre, for ttl seconds, with opts as cachedJSON's). A value with ok false (a
 * fallback, such as the database's answer without the ledger when the ledger could not be read) is returned to its
 * callers but never shared with the data centre; this isolate answers with it for UNSHARED_MS (30 s) only, so a lasting
 * failure is neither recomputed on every request nor served for the whole ttl.
 */
export async function cachedIfOk<T>(key: string, ttl: number, compute: () => Promise<{ value: T; ok: boolean }>,
  opts: { staleFor?: number; keepFor?: number; global?: boolean } = {}): Promise<{ value: T; ok: boolean }> {
  const f = UNSHARED.get(key) as Entry<T> | undefined;
  if (f && ageOf(f) < UNSHARED_MS) return { value: f.value, ok: false };
  try {
    const value = await cachedJSON(key, ttl, async () => {
      const r = await compute();
      if (!r.ok) throw new Unshared(r.value);
      UNSHARED.delete(key);
      return r.value;
    }, opts);
    return { value, ok: true };
  } catch (e) {
    if (!(e instanceof Unshared)) throw e;
    if (UNSHARED.size > 500) UNSHARED.clear();
    UNSHARED.set(key, { at: Date.now(), value: e.value });
    return { value: e.value as T, ok: false };
  }
}
