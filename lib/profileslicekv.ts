import "server-only";
import { env as cfEnv } from "cloudflare:workers";
import {
  closuresByContributor, heldFromTable, profileSliceOf, sliceContext,
  type Credit, type EscrowRow, type LedgerEntry, type ProfileSlice, type World,
} from "@/lib/ledgercore";
import { copyMadeAt, edgeCache, inBackground, jsonCacheRequest } from "@/lib/edgecache";
import { BUCKETS, bucketOf, decodeSlice, encodeSlice, mergedOrder, type MergedEntry, type SliceJSON } from "@/lib/profileslice";
import type { Solved } from "@/lib/db";

/**
 * Profile slices in Workers KV (lib/profileslice.ts says what they are). Written by a Worker that has just built the
 * ledger base (lib/db.ts ledgerBase, after its response), at most every PUBLISH_MS for the whole network (a meta key
 * says when the last writer started): BUCKETS keys of every person's slice, then the escrow table. Read by profile
 * pages: one bucket (KV keeps a copy in the data centre a minute), never the ledger itself. A bucket or table older
 * than MAX_AGE_MS (no Worker built the ledger for that long) is not used: the caller then builds the ledger as before,
 * which writes them again.
 *
 * PROFILE_SLICES_LATE (a number from "1" up; anything else: as above), 24 Dec 2026. A sweep cut off part way (the minute job at its memory
 * limit) can leave buckets older than MAX_AGE_MS, and a first opening of any profile in them built the whole ledger, twice what
 * the Worker may hold (the likely cause of that evening's Error 1102). With it on:
 *  - a sweep takes the oldest buckets first (the date is in each key's metadata), and one that was cut off is taken up again
 *    after AGAIN_MS instead of PUBLISH_MS, so no bucket waits for its turn in the ring;
 *  - a bucket or table written under the same number (its `s`) is used for as long as KV keeps it; past MAX_AGE_MS the page says how old
 *    it is. One written before the switch, by a Worker of the last version or under another number is refused past MAX_AGE_MS, as
 *    above: pages were then also made from newer ledgers. So a switch turned off and on again takes the next number;
 *  - points do not read lower than on an earlier page: a page takes the ledger's part from these copies only, never from a
 *    newer ledger an isolate happens to hold, and the data centre keeps the newest copy it has shown, so the date of what is
 *    shown only goes forward. That date is when the ledger was read, not when the copy was written. Without any copy, the one made from the whole ledger is stored before it is shown (storeBucketOf).
 */
type KV = {
  get(k: string, o?: { type: "text"; cacheTtl?: number }): Promise<string | null>;
  put(k: string, v: string, o?: { expirationTtl?: number; metadata?: { at: number } }): Promise<void>;
  list?(o: { prefix: string }): Promise<{ keys: { name: string; metadata?: unknown }[] }>;
};
function kv(): KV | null {
  try {
    return ((cfEnv as unknown as { DESK_KV?: KV }).DESK_KV) ?? null;
  } catch {
    return null;
  }
}

const META = "pslice:v1:meta";
export const ESCROW = "pslice:v1:escrow";
export const bucketKey = (i: number) => `pslice:v1:b${i}`;
export const PUBLISH_MS = 240_000;
export const MAX_AGE_MS = 20 * 60_000;
const KEEP_S = 6 * 3600;
const PUT_AT_ONCE = 4;
/** (PROFILE_SLICES_LATE) A sweep starts no write past SWEEP_MS, so that it never writes over the next one, which may start after
 * AGAIN_MS when buckets were left. AGAIN_MS is also more than the minute KV may take to show a write. */
const SWEEP_MS = 90_000;
export const AGAIN_MS = 100_000;
/** The switch's number, or "" when it is off. */
const lateNumber = (): string => {
  try {
    const v = (cfEnv as unknown as { PROFILE_SLICES_LATE?: unknown }).PROFILE_SLICES_LATE;
    return typeof v === "string" && /^[1-9]\d{0,5}$/.test(v) ? v : "";
  } catch { return ""; }
};
export const slicesLateOn = () => lateNumber() !== "";
const mark = () => (slicesLateOn() ? { s: lateNumber() } : {});
/** When each bucket was made (0: not there, or written before the dates were), or null when KV cannot tell. */
async function bucketDates(store: KV): Promise<number[] | null> {
  try {
    const listed = await store.list?.({ prefix: bucketKey(0).slice(0, -1) });
    if (!listed) return null;
    const at = new Map(listed.keys.map((k) => [k.name, Number((k.metadata as { at?: unknown } | null | undefined)?.at) || 0]));
    return Array.from({ length: BUCKETS }, (_, i) => at.get(bucketKey(i)) ?? 0);
  } catch {
    return null;
  }
}

let LAST_PUBLISH = 0;
/** What a slice takes from a ledger entry. */
export type SliceEntry = Pick<LedgerEntry, "pr" | "id" | "handle" | "merged_at">;

const escrowBody = (world: World, at: number) => JSON.stringify({ at, ...mark(), r: world.escrowTable() });
/** The text of each bucket (or only of bucket `only`), made when asked for, and the number of people in those asked for. */
function bucketsOf(world: World, dbSolved: Solved[], extra: Credit[], ledger: SliceEntry[], at: number, only?: number) {
  const ctx = sliceContext(world, dbSolved, extra);
  const closures = closuresByContributor(ctx);
  // Lower-cased handles by bucket, and each person's entries (in the ledger's order).
  const entries = new Map<string, SliceEntry[]>();
  for (const e of ledger) {
    const k = e.handle.toLowerCase();
    if (only !== undefined && bucketOf(k) !== only) continue;
    const list = entries.get(k);
    if (list) list.push(e);
    else entries.set(k, [e]);
  }
  const buckets: string[][] = Array.from({ length: BUCKETS }, () => []);
  for (const k of new Set([...world.byHandle.keys(), ...world.events.keys(), ...closures.keys(), ...entries.keys()])) buckets[bucketOf(k)].push(k);
  let people = 0;
  // Keep encoded arrays out of the asynchronous write frame. The compact wire format
  // already selects the three merged entry fields, so no intermediate copies are needed.
  const bodyFor = (i: number) => {
    const h: Record<string, SliceJSON> = Object.create(null);
    for (const k of buckets[i]) {
      const s = profileSliceOf(ctx, k, closures.get(k) ?? []);
      h[k] = encodeSlice(s, mergedOrder(entries.get(k) ?? []));
      entries.delete(k);
      people++;
    }
    return JSON.stringify({ at, ...mark(), n: BUCKETS, h });
  };
  return { bodyFor, people: () => people };
}

/** Writes every person's slice and the escrow table, unless this isolate or another Worker did within PUBLISH_MS.
 * read: when the ledger was read, the date the copies carry (a sweep may start later than that, after one made from a newer ledger). */
export async function publishProfileSlices(world: World, dbSolved: Solved[], extra: Credit[], ledger: SliceEntry[], read = Date.now()): Promise<number> {
  const store = kv();
  if (!store || !world.entries || !ledger.length) return 0;
  const now = Date.now();
  const on = slicesLateOn(), gap = on ? AGAIN_MS : PUBLISH_MS;
  if (now - LAST_PUBLISH < gap) return 0;
  LAST_PUBLISH = now;
  const meta = await store.get(META, { type: "text" }).catch(() => null);
  let last = 0, start = 0;
  try {
    const state = meta ? JSON.parse(meta) : null;
    last = Number(state?.at || 0);
    if (Number.isInteger(state?.next) && state.next >= 0 && state.next < BUCKETS) start = state.next;
  } catch {
    last = 0;
  }
  if (now - last < gap) return 0;
  const order = Array.from({ length: BUCKETS }, (_, n) => (start + n) % BUCKETS);
  if (on) {
    const made = await bucketDates(store);
    // (before PUBLISH_MS only to finish a sweep that was cut off)
    if (now - last < PUBLISH_MS && (!made || made.every((at) => at >= last))) return 0;
    if (made) order.sort((a, b) => made[a] - made[b]); // (a stable sort: buckets of one age stay in ring order)
  }
  // An interrupted sweep used to update only the same prefix of buckets. Rotate
  // before doing any work. The odd stride visits every start in the 128-bucket ring.
  await store.put(META, JSON.stringify({ at: now, buckets: BUCKETS, next: (start + 33) % BUCKETS }), { expirationTtl: KEEP_S });

  const at = on ? Math.min(read, now) : now;
  const { bodyFor, people } = bucketsOf(world, dbSolved, extra, ledger, at);
  await store.put(ESCROW, escrowBody(world, at), { expirationTtl: KEEP_S });
  let next = 0;
  const worker = async () => {
    while (next < BUCKETS && (!on || Date.now() - now < SWEEP_MS)) {
      const i = order[next++];
      await store.put(bucketKey(i), bodyFor(i), { expirationTtl: KEEP_S, ...(on ? { metadata: { at: now } } : {}) });
    }
  };
  await Promise.all(Array.from({ length: PUT_AT_ONCE }, worker));
  return people();
}

export type ReadSlice = { at: number; slice: ProfileSlice; merged: MergedEntry[] };
// This isolate's recent reads (a profile page reads its slice twice: the profile, then the submissions).
const RECENT = new Map<string, { t: number; v: ReadSlice }>();
const RECENT_MS = 60_000;

const usable = (v: { at: number; s?: unknown }) => Date.now() - v.at <= (slicesLateOn() && v.s === lateNumber() ? KEEP_S * 1000 : MAX_AGE_MS);
/** Older than MAX_AGE_MS: given only with PROFILE_SLICES_LATE. */
export const isLate = (at: number) => Date.now() - at > MAX_AGE_MS;
const kept = (text: string) => new Response(text, { headers: { "Content-Type": "application/json", "Cache-Control": `public, max-age=${KEEP_S}` } });
/** One stored copy, parsed, or null when there is none valid and recent enough. With PROFILE_SLICES_LATE, the newest of the network's
 * (KV) and of the one this data centre showed last: KV may answer an older one for a while, or a slower writer store one. */
async function readCopy<T extends { at: number; s?: unknown }>(store: KV, key: string, valid: (v: T) => boolean): Promise<T | null> {
  const parse = (text: unknown): T | null => {
    try {
      const v = typeof text === "string" ? JSON.parse(text) as T | null : null;
      return v && typeof v.at === "number" && valid(v) ? v : null;
    } catch {
      return null;
    }
  };
  const cache = slicesLateOn() ? edgeCache() : null;
  // (the newest decides: when it may not be used, neither may an older one)
  const use = (v: T | null) => (v && usable(v) ? v : null);
  if (!cache) return use(parse(await store.get(key, { type: "text", cacheTtl: 60 }).catch(() => null)));
  const near = () => cache.match(jsonCacheRequest(key)).catch(() => undefined);
  const [text, nearAt] = await Promise.all([
    store.get(key, { type: "text", cacheTtl: 60 }).catch(() => null),
    near().then((r) => (r?.body ? copyMadeAt(r.body, /^\{"at":(\d+),/) : 0)).catch(() => 0),
  ]);
  const far = parse(text);
  if (far && far.at === nearAt) return use(far);
  if (far && far.at > nearAt) {
    await cache.put(jsonCacheRequest(key), kept(text as string)).catch(() => undefined);
    return use(far);
  }
  return use(parse(await near().then((r) => r?.text()).catch(() => null)) ?? far);
}

type Bucket = { at: number; s?: unknown; n: number; h: Record<string, unknown> };
const readBucket = (store: KV, i: number) => readCopy<Bucket>(store, bucketKey(i), (b) => b.n === BUCKETS && !!b.h && typeof b.h === "object");

/** The person's slice (k: any spelling of the handle), or null when there is none recent enough to use. A person the
 * ledger does not know has an empty slice (in a late bucket: did not know then). */
export async function readProfileSlice(handle: string): Promise<ReadSlice | null> {
  const k = handle.toLowerCase();
  const hit = RECENT.get(k);
  if (hit && Date.now() - hit.t < (slicesLateOn() ? 10_000 : RECENT_MS)) return hit.v;
  const store = kv();
  if (!store) return null;
  const b = await readBucket(store, bucketOf(k));
  if (!b) return null;
  const own = Object.prototype.hasOwnProperty.call(b.h, k) ? decodeSlice(b.h[k]) : { slice: { name: null, rows: [], events: [], closures: [] }, merged: [] };
  if (!own) return null;
  const v = { at: b.at, ...own };
  if (RECENT.size >= 64) RECENT.delete(RECENT.keys().next().value as string);
  RECENT.set(k, { t: Date.now(), v });
  return v;
}

let ESCROW_HELD: { t: number; at: number; s?: unknown; held: World["held"] } | null = null;
const readTable = (store: KV) => readCopy<{ at: number; s?: unknown; r: EscrowRow[] }>(store, ESCROW, (t) => Array.isArray(t.r));
/** The world's `held` from the escrow table (cached a minute per isolate), or null when there is none recent enough. */
export async function readEscrowHeld(): Promise<World["held"] | null> {
  if (ESCROW_HELD && Date.now() - ESCROW_HELD.t < RECENT_MS && usable(ESCROW_HELD)) return ESCROW_HELD.held;
  const store = kv();
  const t = store && await readTable(store);
  if (!t) return null;
  ESCROW_HELD = { t: Date.now(), at: t.at, s: t.s, held: heldFromTable(t.r) };
  return ESCROW_HELD.held;
}
/** When the table readEscrowHeld last gave was made. */
export const escrowMadeAt = () => ESCROW_HELD?.at ?? 0;

/** (PROFILE_SLICES_LATE) The bucket of `handle` and the escrow table from a ledger read at `at`, where no stored copy is as recent: kept in
 * the data centre before the page made from them is shown, and in KV for the others, so no later page is made from an older one. */
export async function storeBucketOf(handle: string, world: World, dbSolved: Solved[], extra: Credit[], ledger: SliceEntry[], at: number): Promise<void> {
  const store = kv();
  if (!store || !world.entries || !ledger.length) return;
  const i = bucketOf(handle.toLowerCase());
  const [b, t] = await Promise.all([readBucket(store, i), readTable(store)]);
  const save = async (key: string, text: string, metadata?: { at: number }) => {
    await edgeCache()?.put(jsonCacheRequest(key), kept(text)).catch(() => undefined);
    const put = store.put(key, text, { expirationTtl: KEEP_S, ...(metadata ? { metadata } : {}) });
    inBackground(put, "profile slice");
    await put.catch(() => undefined);
  };
  if ((t?.at ?? 0) < at) await save(ESCROW, escrowBody(world, at));
  if ((b?.at ?? 0) < at) await save(bucketKey(i), bucketsOf(world, dbSolved, extra, ledger, at, i).bodyFor(i), { at });
  RECENT.clear();
  ESCROW_HELD = null;
}
