/**
 * The checking server's (hz1, lts-api) signed receipts for a file's result: `result.receipt {record, sig, key_id}`.
 * record is a STRING: compact JSON, sorted keys, integers only, nulls kept, e.g. {alg, attempt, batch_id, bytes,
 * checker_sha256, checks, client_batch_id, engine, env_commit, expires, failed_check, git_blob, issued, job_id, key_id,
 * leanfast_release, lts_check_commit, parity, path, prereqs [{blob, module, path}], seq, sha256, snapshot_commit,
 * toolchain, v, verdict} (the field set may still change: unknown fields are kept and ignored). sig is Ed25519 (base64)
 * over the UTF-8 bytes of that string EXACTLY as given: verified as is, never re-serialized (a record that is not in its
 * canonical form is refused, not normalized). Public keys: GET /v1/receipt-key on hz1, rotated by key_id; a production
 * key's id is the first 16 hex digits of sha256(raw public key), and a key whose id is not that is never taken.
 * The TEST key hz1-test-1 (and any id starting "hz1-test") is never trusted unless test keys are explicitly allowed
 * (OMA_HZ1_RECEIPT_TEST "1"; never in production), and is in no default key set.
 * Read by the queue's shadow 'accept' action (lib/acceptshadow.ts), which only records what it would decide.
 * The keys come from the Worker variable OMA_HZ1_RECEIPT_KEYS, a JSON map key_id -> base64 of the 32-byte raw Ed25519
 * public key (default "{}": none, so every receipt is refused unknown_key). No imports, so node --test runs it.
 */

export type ReceiptRecord = Record<string, unknown> & {
  v?: unknown; alg?: unknown; key_id?: unknown; seq?: unknown; path?: unknown; sha256?: unknown; verdict?: unknown; expires?: unknown;
};
export type ReceiptCheck =
  | { ok: true; record: ReceiptRecord; bytes: string }
  | { ok: false; reason: ReceiptRefusal; record?: ReceiptRecord; bytes?: string };
/** Why a receipt is not taken (each one also a refuse reason of the shadow accept). */
export type ReceiptRefusal = "unsigned" | "malformed" | "not_canonical" | "test_key" | "unknown_key" | "key_mismatch" | "bad_sig"
  | "bad_version" | "bad_alg" | "expired" | "receipt_mismatch";

/** What a receipt must be the receipt of: the site's receipt (seq, path, sha256), and optionally the claim making the call
 *  and the receipt's git blob (see verifyReceipt: a record with hz1's own seq is taken only with these). */
export type ReceiptExpect = { seq: number; path: string; sha256: string; claim?: string | null; gitBlob?: string | null };

/** A claim id usable to bind a record to its claim: no "-", so `<claim>-...` names exactly one claim (both lanes' ids:
 *  c<14 digits><digits>, c<14 digits>hzl<8 hex>). */
const BIND_CLAIM_RE = /^[A-Za-z0-9_]{8,64}$/;
/** Whether a record's client_batch_id is one of `claim`'s batches: `<claim>-r<round>-p<part>` (the site lanes,
 *  tools/site_batch_remote.sh) or `<claim>-p<part>` (the accept lane, tools/accept_lane.py); anything else is not. */
export function sameClaimBatch(claim: unknown, cbid: unknown): boolean {
  if (typeof claim !== "string" || !BIND_CLAIM_RE.test(claim) || typeof cbid !== "string") return false;
  if (!cbid.startsWith(`${claim}-`)) return false;
  return /^(?:r[0-9]{1,6}-)?p[0-9]{1,6}$/.test(cbid.slice(claim.length + 1));
}

export const RECEIPT_VERSION = 1;
export const RECEIPT_MAX_BYTES = 64_000;
export const TEST_KEY_RE = /^hz1-test/;
const KEY_ID_RE = /^[A-Za-z0-9_.:-]{1,64}$/;

function unb64(s: string): Uint8Array | null {
  if (typeof s !== "string" || !/^[A-Za-z0-9+/_-]+={0,2}$/.test(s.trim())) return null;
  let t = s.trim().replace(/-/g, "+").replace(/_/g, "/").replace(/=+$/, "");
  while (t.length % 4) t += "=";
  try { return Uint8Array.from(atob(t), (c) => c.charCodeAt(0)); } catch { return null; }
}
const hex = (b: ArrayBuffer) => [...new Uint8Array(b)].map((x) => x.toString(16).padStart(2, "0")).join("");

/**
 * The trusted receipt keys from OMA_HZ1_RECEIPT_KEYS: only well-formed entries (a key id, 32 raw bytes) whose id is the
 * first 16 hex digits of sha256 of the key; a test key id (TEST_KEY_RE) only when allowTest, whatever its id. Anything
 * else is left out (never an error: a receipt under a key left out is refused).
 */
export async function parseReceiptKeys(v: unknown, o: { allowTest?: boolean } = {}): Promise<Map<string, Uint8Array>> {
  const out = new Map<string, Uint8Array>();
  let m: unknown = v;
  if (typeof v === "string") { try { m = JSON.parse(v); } catch { return out; } }
  if (!m || typeof m !== "object" || Array.isArray(m)) return out;
  for (const [k, raw] of Object.entries(m as Record<string, unknown>)) {
    if (!KEY_ID_RE.test(k) || typeof raw !== "string") continue;
    const b = unb64(raw);
    if (!b || b.length !== 32) continue;
    if (TEST_KEY_RE.test(k)) { if (o.allowTest === true) out.set(k, b); continue; }
    if (hex(await crypto.subtle.digest("SHA-256", b)).slice(0, 16) !== k) continue;
    out.set(k, b);
  }
  return out;
}

/** Compact JSON with sorted keys, nulls kept (the canonical form a record's bytes must already be in). */
export function canonicalJson(x: unknown): string {
  if (x === null || typeof x !== "object") return JSON.stringify(x);
  if (Array.isArray(x)) return `[${x.map(canonicalJson).join(",")}]`;
  const o = x as Record<string, unknown>;
  return `{${Object.keys(o).sort().map((k) => `${JSON.stringify(k)}:${canonicalJson(o[k])}`).join(",")}}`;
}
/** Integers only, at every depth (no floats in a record). */
function integersOnly(x: unknown): boolean {
  if (typeof x === "number") return Number.isSafeInteger(x);
  if (Array.isArray(x)) return x.every(integersOnly);
  if (x && typeof x === "object") return Object.values(x).every(integersOnly);
  return true;
}

function timeOf(v: unknown): number {
  if (typeof v === "number" && Number.isSafeInteger(v)) return v > 1e12 ? v : v * 1000;   // (epoch seconds, or ms)
  if (typeof v === "string") return Date.parse(v);
  return NaN;
}

/**
 * Checks one receipt {record, sig, key_id}: the record a string in canonical form, the key id trusted (a test key:
 * test_key unless allowed in `keys`), the record's own key_id the same, the Ed25519 signature over the record's exact
 * UTF-8 bytes, v == 1, alg "ed25519", not expired at `now`, and that it is the receipt of `expect` (seq, path, sha256).
 * The seq: hz1's record carries hz1's OWN result counter as "seq" (its events cursor, never the site's receipt number;
 * prod 19 Dec 2026: record seq 1712..1719 for site receipts 88023..95018), so the record's seq equals the site's only
 * by chance. With `expect.claim` (the claim making the call: it holds the receipt, checked in SQL, not_held) a record
 * whose seq differs is still this receipt's when it was made for that very claim (sameClaimBatch: its client_batch_id
 * is `<claim>-r<round>-p<part>` (tools/site_batch_remote.sh) or `<claim>-p<part>` (tools/accept_lane.py)) AND its path
 * and sha256 are the receipt's AND, with `expect.gitBlob`, its git_blob is exactly that blob. Without `expect.claim`
 * the seq must match, as before. The verdict is not judged here (lib/acceptshadow.ts). Never throws.
 */
export async function verifyReceipt(rc: unknown, keys: Map<string, Uint8Array>, expect: ReceiptExpect, now: Date): Promise<ReceiptCheck> {
  if (rc === undefined || rc === null) return { ok: false, reason: "unsigned" };
  if (typeof rc !== "object" || Array.isArray(rc)) return { ok: false, reason: "malformed" };
  const r = rc as { record?: unknown; sig?: unknown; key_id?: unknown };
  if (typeof r.record !== "string" || r.record.length > RECEIPT_MAX_BYTES || typeof r.sig !== "string" || typeof r.key_id !== "string" || !KEY_ID_RE.test(r.key_id)) {
    return { ok: false, reason: "malformed" };
  }
  const bytes = r.record;
  let rec: ReceiptRecord;
  try {
    const o = JSON.parse(bytes) as unknown;
    if (!o || typeof o !== "object" || Array.isArray(o)) return { ok: false, reason: "malformed", bytes };
    rec = o as ReceiptRecord;
  } catch { return { ok: false, reason: "malformed", bytes }; }
  if (!integersOnly(rec) || canonicalJson(rec) !== bytes) return { ok: false, reason: "not_canonical", record: rec, bytes };
  const key = keys.get(r.key_id);
  if (!key) return { ok: false, reason: TEST_KEY_RE.test(r.key_id) ? "test_key" : "unknown_key", record: rec, bytes };
  if (rec.key_id !== r.key_id) return { ok: false, reason: "key_mismatch", record: rec, bytes };
  const sig = unb64(r.sig);
  let good = false;
  if (sig && sig.length === 64) {
    try {
      const k = await crypto.subtle.importKey("raw", key, { name: "Ed25519" }, false, ["verify"]);
      good = await crypto.subtle.verify({ name: "Ed25519" }, k, sig, new TextEncoder().encode(bytes));
    } catch { good = false; }
  }
  if (!good) return { ok: false, reason: "bad_sig", record: rec, bytes };
  if (rec.v !== RECEIPT_VERSION) return { ok: false, reason: "bad_version", record: rec, bytes };
  if (rec.alg !== "ed25519") return { ok: false, reason: "bad_alg", record: rec, bytes };
  const exp = timeOf(rec.expires);
  if (!Number.isFinite(exp) || exp <= now.getTime()) return { ok: false, reason: "expired", record: rec, bytes };
  if (rec.path !== expect.path || rec.sha256 !== expect.sha256) return { ok: false, reason: "receipt_mismatch", record: rec, bytes };
  if (rec.seq !== expect.seq) {
    // (hz1's own counter: this claim's batch, the same path and bytes, and the same git blob when one is expected)
    const blobOk = typeof expect.gitBlob !== "string" || rec.git_blob === expect.gitBlob;
    if (!Number.isSafeInteger(rec.seq) || !sameClaimBatch(expect.claim, rec.client_batch_id) || !blobOk) {
      return { ok: false, reason: "receipt_mismatch", record: rec, bytes };
    }
  }
  return { ok: true, record: rec, bytes };
}
