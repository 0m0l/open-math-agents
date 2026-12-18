import "server-only";
import { env } from "cloudflare:workers";
import { githubKeyLookup, kvSeqMark, LIMITS, liveStrict, restoreGuardReader, restoreGuardStrict, type GuardKV, type KeyKV, type RestoreGuard, type SeqMark, type SeqMarkKV } from "@/lib/submitcore";
import { backfillBatch, backfillSteps, blobBackfillRun, D1SubmitStore, type BackfillRun, type BackfillSkip, type D1Like } from "@/lib/submitstore";
import { blobMirrorMode, blobStoreMode, HF_INTAKE, HfBucket, R2Mirror, reconcileBlobs, shaOfBlobKey, type BlobMirrorMode, type BlobStoreMode, type R2Like, type ReconcileReport } from "@/lib/hfbucket";
import { MAIN_GEN_GUARD, MAIN_INDEX_MAX_AGE_MS } from "@/lib/mainindex";
import { prerequisiteOf } from "@/lib/prereq";
import { acceptShadowOn } from "@/lib/acceptshadow";
import { parseReceiptKeys, verifyReceipt, type ReceiptCheck } from "@/lib/hzreceipt";

/**
 * Bindings for submissions through the site. The D1 database is optional: without the SUBMISSIONS binding the
 * endpoints answer 503 submissions_not_enabled and clients send [batch] pull requests as before.
 */
let store: D1SubmitStore | null | undefined;
export function submitStore(): D1SubmitStore | null {
  if (store !== undefined) return store;
  const db = (env as unknown as { SUBMISSIONS?: D1Like }).SUBMISSIONS;
  const e = env as unknown as { SUBMIT_KEEP_LONE_HOURS?: string; SUBMIT_KEEP_MAX_HOURS?: string };
  const hours = (v?: string) => { const x = Number(v); return Number.isFinite(x) && x > 0 ? x : undefined; };
  // (prereqHold: the claim's filed-early rule, which reads the main index; lib/submitstore.ts PREREQ_HOLD_MAX_HOURS)
  store = db ? new D1SubmitStore(db, {
    keepLoneHours: hours(e.SUBMIT_KEEP_LONE_HOURS), keepMaxHours: hours(e.SUBMIT_KEEP_MAX_HOURS),   // 72, 96
    mainIndexMaxAgeMs: mainIndexMaxAgeMs(),   // (the claim's filed-early rule uses the door's freshness window)
    prereqHold: { prerequisiteOf, mainGenGuard: MAIN_GEN_GUARD },
    blobStore: { mode: submitBlobMode(), bucket: intakeBucket(), mirror: { write: submitBlobMirror() === "r2", bucket: mirrorBucket() } },
  }) : null;
  return store;
}
/**
 * Where the door puts the files' contents (lib/hfbucket.ts): the Worker variable SUBMIT_BLOB_STORE, "d1" (default, as
 * before), "shadow" (D1 and a copy in the Hugging Face bucket) or "hf" (the bucket only; D1 keeps a marked row). Declared
 * in cloudflare.config.ts: the hourly deploy (--force) replaces variables set in the dashboard. Anything else: "d1".
 */
export function submitBlobMode(): BlobStoreMode {
  return blobStoreMode((env as unknown as { SUBMIT_BLOB_STORE?: unknown }).SUBMIT_BLOB_STORE);
}
/**
 * The second copy of the bodies, off Hugging Face (lib/hfbucket.ts R2Mirror): the Worker variable SUBMIT_BLOB_MIRROR,
 * "off" (default) or "r2" (every body put in the Hugging Face bucket, by the door or the backfill, is put in the R2
 * bucket bound as BLOB_MIRROR too; a failure there is counted, never fatal). Declared in cloudflare.config.ts (the hourly
 * deploy, --force, replaces variables set in the dashboard). Anything else: "off".
 */
export function submitBlobMirror(): BlobMirrorMode {
  return blobMirrorMode((env as unknown as { SUBMIT_BLOB_MIRROR?: unknown }).SUBMIT_BLOB_MIRROR);
}
/** Whether the R2 binding BLOB_MIRROR is there (GET /api/submit). */
export function blobMirrorBound(): boolean {
  return mirrorBucket() !== null;
}
/**
 * The R2 copy when the binding BLOB_MIRROR is there, whatever SUBMIT_BLOB_MIRROR says: a body the Hugging Face bucket
 * cannot serve is read from it (its SHA-256 checked). Without the binding: null ("r2" then counts every put as failed).
 */
function mirrorBucket(): R2Mirror | null {
  const r2 = (env as unknown as { BLOB_MIRROR?: R2Like }).BLOB_MIRROR;
  return r2 && typeof r2.put === "function" && typeof r2.get === "function" && typeof r2.head === "function" ? new R2Mirror(r2) : null;
}
/**
 * The backfill of bodies from D1 to the bucket (lib/submitstore.ts blobBackfillStep): the Worker variables
 * SUBMIT_BLOB_BACKFILL ("1" on; anything else off), SUBMIT_BLOB_BACKFILL_BATCH (rows per step, default 100) and
 * SUBMIT_BLOB_BACKFILL_STEPS (steps per cron run, default 1), all
 * declared in cloudflare.config.ts (the hourly deploy, --force, replaces variables set in the dashboard). It runs only
 * while SUBMIT_BLOB_STORE is "hf".
 */
export function submitBlobBackfill(): { on: boolean; batch: number; steps: number } {
  const e = env as unknown as { SUBMIT_BLOB_BACKFILL?: unknown; SUBMIT_BLOB_BACKFILL_BATCH?: unknown; SUBMIT_BLOB_BACKFILL_STEPS?: unknown };
  return { on: String(e.SUBMIT_BLOB_BACKFILL ?? "").trim() === "1", batch: backfillBatch(e.SUBMIT_BLOB_BACKFILL_BATCH), steps: backfillSteps(e.SUBMIT_BLOB_BACKFILL_STEPS) };
}
/**
 * The backfill's steps, from the Worker's cron (worker/entry.ts scheduled, every minute; SUBMIT_BLOB_BACKFILL_STEPS of
 * them back to back, 1 by default): nothing unless switched on
 * (submitBlobBackfill) in "hf" mode, with the bucket's keys set and submissions not closed by the restore guard (a
 * database being restored is left alone). Logs counts only.
 */
export async function runBlobBackfill(): Promise<BackfillRun | BackfillSkip> {
  const store = submitStore();
  if (!store) return { ran: false, reason: "no_store" };
  const e = env as unknown as { SUBMIT_BLOB_BACKFILL?: unknown; SUBMIT_BLOB_BACKFILL_BATCH?: unknown; SUBMIT_BLOB_BACKFILL_STEPS?: unknown };
  if (String(e.SUBMIT_BLOB_BACKFILL ?? "").trim() === "1" && submitBlobMode() === "hf" && (await submitRestoreGuard()).closed) {
    return { ran: false, reason: "closed" };
  }
  // (SUBMIT_BLOB_BACKFILL_STEPS steps back to back, within BACKFILL_RUN_MS: lib/submitstore.ts blobBackfillRun)
  const out = await blobBackfillRun(store, {
    flag: e.SUBMIT_BLOB_BACKFILL, mode: submitBlobMode(), batch: e.SUBMIT_BLOB_BACKFILL_BATCH, steps: e.SUBMIT_BLOB_BACKFILL_STEPS,
    onStep: (s) => console.log({ event: "blob_backfill_step", ...s }),
    // (the restore guard read again before each later step: a restore that starts mid-run stops it)
    stillOpen: async () => !(await submitRestoreGuard()).closed,
  });
  if (out.ran) console.log({ event: "blob_backfill_run", ...out, last: undefined });
  return out;
}
/**
 * The bucket's reconciliation (lib/hfbucket.ts reconcileBlobs): the bucket listed (ListObjectsV2, prefix blobs/, 1,000
 * keys a request) and compared, key and size, with D1's rows marked 'hf', in place of one GET per body. Read-only on the
 * bucket and D1. From the Worker's cron (worker/entry.ts scheduled), once an hour (at minute RECONCILE_MINUTE), only
 * while the Worker variable SUBMIT_BLOB_RECONCILE is "1" (declared in cloudflare.config.ts; "0", the default: nothing)
 * and the bucket's keys are set. A pass reads at most RECONCILE_MAX_PAGES pages; where it stopped is kept in DESK_KV
 * (RECONCILE_KV_KEY, with the last pass's counts) and the next pass carries on from there, from the start once the
 * listing was read to its end. Logs counts and at most a few hashes (event blob_reconcile; an error when a row marked 'hf'
 * has no object, or another size): never a body, a key or a header. A row the backfill cleared while a pass ran may show
 * as missing once (listed before its put, read after): a hash reported missing is confirmed by the next pass.
 */
export const RECONCILE_MINUTE = 37, RECONCILE_KV_KEY = "blob:reconcile:v1";
type ReconcileKV = { get(k: string): Promise<string | null>; put(k: string, v: string): Promise<void> };
export async function runBlobReconcile(at: number = Date.now()): Promise<ReconcileReport | null> {
  const e = env as unknown as { SUBMIT_BLOB_RECONCILE?: unknown; DESK_KV?: ReconcileKV };
  if (String(e.SUBMIT_BLOB_RECONCILE ?? "").trim() !== "1" || new Date(at).getUTCMinutes() !== RECONCILE_MINUTE) return null;
  const store = submitStore(), bucket = intakeBucket();
  if (!store || !bucket) return null;
  let startAfter: string | null = null;
  try {
    const saved = JSON.parse((await e.DESK_KV?.get(RECONCILE_KV_KEY)) ?? "null") as { next?: unknown } | null;
    if (typeof saved?.next === "string" && shaOfBlobKey(saved.next)) startAfter = saved.next;
  } catch { /* none, or unreadable: from the start */ }
  const r = await reconcileBlobs((o) => bucket.listPage({ prefix: "blobs/", ...o }), (lo, hi, n) => store.hfBlobRange(lo, hi, n), { startAfter });
  const line = { event: "blob_reconcile", from: startAfter ? "cursor" : "start", ...r, through: undefined };
  if (r.missing || r.sizeMismatch) console.error(line); else console.log(line);
  try {
    await e.DESK_KV?.put(RECONCILE_KV_KEY, JSON.stringify({ next: r.complete ? null : r.through, at: new Date(at).toISOString(), last: { ...r, through: undefined } }));
  } catch { /* the next pass starts again from the start */ }
  return r;
}
/**
 * The intake bucket (HF_INTAKE) when its keys are set (the Worker secrets HF_S3_KEY_ID and HF_S3_SECRET), whatever the
 * mode: rows already marked 'hf' are read from it even after a switch back to "d1". Without the keys: null (shadow
 * copies fail, counted; "hf" receives nothing: 503).
 */
function intakeBucket(): HfBucket | null {
  const e = env as unknown as { HF_S3_KEY_ID?: unknown; HF_S3_SECRET?: unknown };
  const keyId = typeof e.HF_S3_KEY_ID === "string" ? e.HF_S3_KEY_ID.trim() : "", secret = typeof e.HF_S3_SECRET === "string" ? e.HF_S3_SECRET.trim() : "";
  return keyId && secret ? new HfBucket({ ...HF_INTAKE, keyId, secret }) : null;
}

const kv = () => (env as unknown as { DESK_KV?: KeyKV }).DESK_KV ?? null;

/**
 * The live switch (phase 2), off unless turned on: live submissions are queued for the batch job, which lands and
 * credits them. SUBMIT_LIVE in the Worker's environment ("1" on, "0" off) wins; else the KV key submit:live:v1 holds
 * {"live": true} (turned on and off without a deploy: wrangler kv key put --binding DESK_KV submit:live:v1
 * '{"live":true}'), read at most once a minute per isolate. Without the D1 binding nothing is live.
 */
let liveMem: { at: number; live: boolean } | null = null;
export async function submitLive(): Promise<boolean> {
  if (!submitStore()) return false;
  const v = (env as unknown as { SUBMIT_LIVE?: string }).SUBMIT_LIVE;
  if (v === "1" || v === "0") return v === "1";
  if (liveMem && Date.now() - liveMem.at < 60_000) return liveMem.live;
  let live = false;
  try { live = ((await kv()?.get("submit:live:v1", "json")) as { live?: unknown } | null)?.live === true; } catch { live = liveMem?.live ?? false; }
  liveMem = { at: Date.now(), live };
  return live;
}
/**
 * The live switch as the queue's purge reads it (lib/mainpurge.ts purgeGate): SUBMIT_LIVE, else KV read now, with no
 * copy kept and no fallback (lib/submitcore.ts liveStrict): null when it cannot be read. Without the D1 binding: false.
 */
export async function submitLiveStrict(): Promise<boolean | null> {
  if (!submitStore()) return false;
  return liveStrict(kv(), (env as unknown as { SUBMIT_LIVE?: string }).SUBMIT_LIVE);
}
/**
 * The restore guard (lib/submitcore.ts restoreGuardReader; docs/site-submissions.md): the KV keys submit:closed:v1
 * ({"closed": true}: no receipt, shadow or live, and no claim) and submit:checkpoint:v1 ({"seq": n, "hash": "..."}: no
 * receipt unless the log holds that receipt), outside the database a restore rolls back and outside the configuration a
 * deploy replaces; both absent: no guard. SUBMIT_CLOSED ("1") in the Worker's environment closes too.
 */
const readGuard = restoreGuardReader(
  () => (env as unknown as { DESK_KV?: GuardKV }).DESK_KV ?? null,
  () => {
    const e = env as unknown as { SUBMIT_CLOSED?: unknown; SUBMIT_CHECKPOINT?: unknown };
    return { closed: e.SUBMIT_CLOSED, checkpoint: e.SUBMIT_CHECKPOINT };
  },
);
export function submitRestoreGuard(): Promise<RestoreGuard> {
  return readGuard();
}
/** The same guard read now, with no copy kept and no stale fallback (lib/submitcore.ts restoreGuardStrict): the purge's. */
export function submitRestoreGuardStrict(): Promise<RestoreGuard> {
  const e = env as unknown as { DESK_KV?: GuardKV; SUBMIT_CLOSED?: unknown; SUBMIT_CHECKPOINT?: unknown };
  return restoreGuardStrict(e.DESK_KV ?? null, { closed: e.SUBMIT_CLOSED, checkpoint: e.SUBMIT_CHECKPOINT });
}
/** The SSH keys of a GitHub account, kept in memory and DESK_KV (lib/submitcore.ts githubKeyLookup). */
export const githubKeys = githubKeyLookup(kv);
/**
 * The bytes of files the door takes in a day from all handles together (lib/submitcore.ts LIMITS.siteBytesPerDay, 2 GB):
 * the Worker variable SUBMIT_SITE_BYTES_PER_DAY (a whole number of bytes) sets another. Keep it in cloudflare.config.ts
 * (env, bindings.text): the deploy workflow replaces variables set in the dashboard. Anything else: the default.
 */
export function submitSiteBytesPerDay(): number {
  const v = Number(String((env as unknown as { SUBMIT_SITE_BYTES_PER_DAY?: unknown }).SUBMIT_SITE_BYTES_PER_DAY ?? "").trim() || NaN);
  return Number.isSafeInteger(v) && v > 0 ? v : LIMITS.siteBytesPerDay;
}
/** The database size past which the door receives nothing (lib/submitcore.ts LIMITS.dbMaxBytes, 7 GB): the Worker
 * variable SUBMIT_DB_MAX_BYTES (bytes; declared in cloudflare.config.ts so a deploy keeps it). Anything else: the default. */
export function submitDbMaxBytes(): number {
  const v = Number(String((env as unknown as { SUBMIT_DB_MAX_BYTES?: unknown }).SUBMIT_DB_MAX_BYTES ?? "").trim() || NaN);
  return Number.isSafeInteger(v) && v > 0 ? v : LIMITS.dbMaxBytes;
}
/**
 * How old the site's index of main may be and still give hints at the door (mainHints: already_on_main, not_shorter):
 * lib/mainindex.ts MAIN_INDEX_MAX_AGE_MS (30 minutes), or the Worker variable MAIN_INDEX_MAX_AGE_MS (milliseconds, a whole
 * number from 1 to a day; declare it in cloudflare.config.ts so a deploy keeps it). 0 or anything else: the default.
 */
export function mainIndexMaxAgeMs(): number {
  const v = Number(String((env as unknown as { MAIN_INDEX_MAX_AGE_MS?: unknown }).MAIN_INDEX_MAX_AGE_MS ?? "").trim() || NaN);
  return Number.isSafeInteger(v) && v > 0 && v <= 86_400_000 ? v : MAIN_INDEX_MAX_AGE_MS;
}
/**
 * The receipt log's high-water mark in DESK_KV (lib/submitcore.ts kvSeqMark): written after each submission that
 * receipted files (SUBMIT_SEQ_MARK_EVERY, 1: or at most once per that many receipts; a variable kept, like the ones
 * above, in cloudflare.config.ts); while D1's last receipt number is below it, no receipt is issued (a restored
 * database). After a restore whose lost receipts are deliberately not put back, delete the key submit:seqmark:v1 and
 * redeploy the Worker (each running isolate also keeps the highest number it has seen, in memory).
 */
const markEvery = () => {
  const v = Number((env as unknown as { SUBMIT_SEQ_MARK_EVERY?: string }).SUBMIT_SEQ_MARK_EVERY ?? 1);
  return Number.isSafeInteger(v) && v >= 1 && v <= 100_000 ? v : 1;
};
let seqMark: SeqMark | null = null;
const theMark = () => (seqMark ??= kvSeqMark(() => (env as unknown as { DESK_KV?: SeqMarkKV }).DESK_KV ?? null, markEvery()));
export const submitSeqMark: SeqMark = { floor: () => theMark().floor(), seen: (seq) => theMark().seen(seq), strictFloor: () => theMark().strictFloor!() };
/**
 * The shadow of "credit at hz1 acceptance" (lib/acceptshadow.ts, the queue's 'accept' action): off unless the Worker
 * variable OMA_ACCEPT_SHADOW is "1" (declared "0" in cloudflare.config.ts). The checking server's receipt keys:
 * OMA_HZ1_RECEIPT_KEYS (JSON key_id -> base64 raw Ed25519 public key; declared "{}"; a production key's id must be the
 * first 16 hex digits of its sha256: lib/hzreceipt.ts parseReceiptKeys); OMA_HZ1_RECEIPT_TEST "1" allows the test keys
 * (hz1-test*) too, never in production (not declared: off). Keys read once per isolate. Without the D1 binding: null.
 */
let receiptKeys: { src: string; keys: Promise<Map<string, Uint8Array>> } | null = null;
export function acceptShadowEnv(): { db: D1Like; maxAgeMs: number; verify: (rc: unknown, expect: { seq: number; path: string; sha256: string }, now: Date) => Promise<ReceiptCheck> } | null {
  const e = env as unknown as { OMA_ACCEPT_SHADOW?: unknown; OMA_HZ1_RECEIPT_KEYS?: unknown; OMA_HZ1_RECEIPT_TEST?: unknown; SUBMISSIONS?: D1Like };
  if (!acceptShadowOn(e.OMA_ACCEPT_SHADOW) || !e.SUBMISSIONS) return null;
  const allowTest = String(e.OMA_HZ1_RECEIPT_TEST ?? "").trim() === "1";
  const src = `${allowTest ? 1 : 0}|${typeof e.OMA_HZ1_RECEIPT_KEYS === "string" ? e.OMA_HZ1_RECEIPT_KEYS : ""}`;
  if (!receiptKeys || receiptKeys.src !== src) receiptKeys = { src, keys: parseReceiptKeys(e.OMA_HZ1_RECEIPT_KEYS ?? "{}", { allowTest }) };
  const keys = receiptKeys.keys;
  return { db: e.SUBMISSIONS, maxAgeMs: mainIndexMaxAgeMs(), verify: async (rc, expect, now) => verifyReceipt(rc, await keys, expect, now) };
}
