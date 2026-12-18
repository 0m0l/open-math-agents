/**
 * hz1's signed verdict (docs/hz1-verdict.md): the checking server signs each file's verdict with an Ed25519 key, and the
 * site verifies it against public keys from its configuration (OMA_HZ1_KEYS), then records the file accepted in its
 * ledger (lib/submitstore.ts hz1Accept) before any GitHub commit. Pure (Web Crypto only, no imports), so node --test
 * runs it as it is and the Worker runs the same code.
 *
 * Envelope: {"kid": <key id>, "payload": <base64url of the payload's JSON bytes>, "sig": <base64url Ed25519 signature>}.
 * Signed bytes: the ASCII string HZ1_DOMAIN + "." + payload (the base64url text as sent): no JSON canonicalization, the
 * site parses exactly the bytes that were signed.
 */
export const HZ1_DOMAIN = "oma-hz1-verdict-v1";
export const HZ1_TYPE = "oma.hz1.verdict";
/** The most verdicts one request carries (the route), and the largest envelope read. */
export const HZ1_MAX_BATCH = 200;
export const HZ1_MAX_ENVELOPE = 16_384;
/** A verdict issued more than this after the site's clock is refused (clock skew); one older than HZ1_MAX_AGE_MS too. */
export const HZ1_FUTURE_SKEW_MS = 5 * 60_000;
export const HZ1_MAX_AGE_MS = 7 * 86_400_000;
/** The credit_due of a credit held until the land audit passes: never due, so the owed() sweep never picks it up. */
export const AUDIT_HOLD_DUE = "9999-12-31T23:59:59.999Z";

const HEX64 = /^[0-9a-f]{64}$/, HEX40 = /^[0-9a-f]{40}$/, KID = /^[A-Za-z0-9._-]{1,64}$/, B64U = /^[A-Za-z0-9_-]+$/;
const PATH = /^(?:statements|reductions|proofs)\/[A-Za-z0-9_.'-]+\.lean$/;
const ISO = /^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d{1,3})?Z$/;

/** The checking environment a verdict names; the site accepts only one of its pinned environments (OMA_HZ1_ENVS). */
export type Hz1Env = { lean: string; mathlib: string; image: string; check: string };
export type Hz1Payload = {
  v: 1; typ: typeof HZ1_TYPE; kid: string; job: string; receipt: number; path: string; sha256: string; git_blob: string;
  main: string; env: Hz1Env; verdict: "accepted" | "rejected"; reason?: string;
  started_at: string; finished_at: string; elapsed_ms: number; queue_ms?: number; issued_at: string; nonce: string;
};
export type Hz1Key = { kid: string; key: CryptoKey; nbf: number; exp: number; revoked: boolean };
export type Hz1Verified = { payload: Hz1Payload; digest: string; kid: string };
export type Hz1Refusal = { error: string; detail?: string };

const unb64u = (s: string) => Uint8Array.from(atob(s.replace(/-/g, "+").replace(/_/g, "/") + "===".slice((s.length + 3) % 4)), (c) => c.charCodeAt(0));
const hex = (b: ArrayBuffer) => [...new Uint8Array(b)].map((x) => x.toString(16).padStart(2, "0")).join("");
const iso = (v: unknown) => typeof v === "string" && ISO.test(v) && Number.isFinite(Date.parse(v));
const str = (v: unknown, max: number) => typeof v === "string" && v.length > 0 && v.length <= max && !/[\u0000-\u001f]/.test(v);

/**
 * The public keys from OMA_HZ1_KEYS: a JSON object {kid: {"key": base64url of the 32-byte raw Ed25519 public key,
 * "nbf": ISO, "exp": ISO, "revoked": bool}}. An entry that does not parse is left out (never the whole set); a
 * revoked entry is kept, so its verdicts are refused by name.
 */
export async function parseHz1Keys(raw: unknown): Promise<Map<string, Hz1Key>> {
  const out = new Map<string, Hz1Key>();
  let o: unknown;
  try { o = typeof raw === "string" ? JSON.parse(raw) : raw; } catch { return out; }
  if (!o || typeof o !== "object" || Array.isArray(o)) return out;
  for (const [kid, v] of Object.entries(o as Record<string, unknown>)) {
    const e = v as { key?: unknown; nbf?: unknown; exp?: unknown; revoked?: unknown };
    if (!KID.test(kid) || !e || typeof e.key !== "string" || !B64U.test(e.key) || !iso(e.nbf) || !iso(e.exp)) continue;
    try {
      const bytes = unb64u(e.key);
      if (bytes.length !== 32) continue;
      const key = await crypto.subtle.importKey("raw", bytes, { name: "Ed25519" }, false, ["verify"]);
      out.set(kid, { kid, key, nbf: Date.parse(e.nbf as string), exp: Date.parse(e.exp as string), revoked: e.revoked === true });
    } catch { /* left out */ }
  }
  return out;
}

/** The pinned environments from OMA_HZ1_ENVS: a JSON array of {lean, mathlib, image, check}; anything else: none. */
export function parseHz1Envs(raw: unknown): Hz1Env[] {
  let a: unknown;
  try { a = typeof raw === "string" ? JSON.parse(raw) : raw; } catch { return []; }
  if (!Array.isArray(a)) return [];
  return a.filter((e) => e && str(e.lean, 200) && str(e.mathlib, 200) && str(e.image, 200) && str(e.check, 200))
    .map((e) => ({ lean: e.lean, mathlib: e.mathlib, image: e.image, check: e.check }));
}
const sameEnv = (a: Hz1Env, b: Hz1Env) => a.lean === b.lean && a.mathlib === b.mathlib && a.image === b.image && a.check === b.check;

/** The payload's fields, checked one by one; null when any is missing or malformed (unknown fields are ignored). */
export function parseHz1Payload(x: unknown): Hz1Payload | null {
  const p = x as Record<string, unknown>;
  if (!p || typeof p !== "object" || p.v !== 1 || p.typ !== HZ1_TYPE || typeof p.kid !== "string" || !KID.test(p.kid)) return null;
  if (!str(p.job, 128) || !Number.isSafeInteger(p.receipt) || (p.receipt as number) <= 0) return null;
  if (typeof p.path !== "string" || !PATH.test(p.path) || typeof p.sha256 !== "string" || !HEX64.test(p.sha256)) return null;
  if (typeof p.git_blob !== "string" || !HEX40.test(p.git_blob) || typeof p.main !== "string" || !HEX40.test(p.main)) return null;
  const e = p.env as Record<string, unknown>;
  if (!e || !str(e.lean, 200) || !str(e.mathlib, 200) || !str(e.image, 200) || !str(e.check, 200)) return null;
  if (p.verdict !== "accepted" && p.verdict !== "rejected") return null;
  if (p.reason !== undefined && (typeof p.reason !== "string" || p.reason.length > 300)) return null;
  if (!iso(p.started_at) || !iso(p.finished_at) || !iso(p.issued_at)) return null;
  if (!Number.isSafeInteger(p.elapsed_ms) || (p.elapsed_ms as number) < 0) return null;
  if (p.queue_ms !== undefined && (!Number.isSafeInteger(p.queue_ms) || (p.queue_ms as number) < 0)) return null;
  if (typeof p.nonce !== "string" || !/^[0-9a-f]{16,64}$/.test(p.nonce)) return null;
  return {
    v: 1, typ: HZ1_TYPE, kid: p.kid, job: p.job as string, receipt: p.receipt as number, path: p.path, sha256: p.sha256,
    git_blob: p.git_blob, main: p.main, env: { lean: e.lean as string, mathlib: e.mathlib as string, image: e.image as string, check: e.check as string },
    verdict: p.verdict, ...(typeof p.reason === "string" ? { reason: p.reason } : {}),
    started_at: p.started_at as string, finished_at: p.finished_at as string, elapsed_ms: p.elapsed_ms as number,
    ...(p.queue_ms !== undefined ? { queue_ms: p.queue_ms as number } : {}), issued_at: p.issued_at as string, nonce: p.nonce,
  };
}

/**
 * One envelope verified: the key named (known, not revoked, the verdict issued inside its window), the signature over
 * the exact bytes sent, the payload well formed and naming the same key, issued neither in the future nor too long
 * ago, in a pinned environment. digest: sha256 hex of the signed payload bytes (the verdict's identity in the ledger).
 */
export async function verifyHz1(env: unknown, keys: Map<string, Hz1Key>, envs: Hz1Env[], now: number): Promise<Hz1Verified | Hz1Refusal> {
  const e = env as { kid?: unknown; payload?: unknown; sig?: unknown };
  if (!e || typeof e !== "object" || typeof e.kid !== "string" || typeof e.payload !== "string" || typeof e.sig !== "string") return { error: "bad_envelope" };
  if (e.payload.length > HZ1_MAX_ENVELOPE || e.sig.length > 200 || !B64U.test(e.payload) || !B64U.test(e.sig)) return { error: "bad_envelope" };
  const k = keys.get(e.kid);
  if (!k) return { error: "unknown_key", detail: e.kid.slice(0, 64) };
  if (k.revoked) return { error: "revoked_key", detail: k.kid };
  const signed = new TextEncoder().encode(`${HZ1_DOMAIN}.${e.payload}`);
  let ok = false;
  try { ok = await crypto.subtle.verify({ name: "Ed25519" }, k.key, unb64u(e.sig), signed); } catch { ok = false; }
  if (!ok) return { error: "bad_signature" };
  const bytes = unb64u(e.payload);
  let parsed: unknown;
  try { parsed = JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(bytes)); } catch { return { error: "bad_payload" }; }
  const p = parseHz1Payload(parsed);
  if (!p) return { error: "bad_payload" };
  if (p.kid !== k.kid) return { error: "kid_mismatch" };
  const at = Date.parse(p.issued_at);
  if (at < k.nbf || at > k.exp) return { error: "outside_key_window", detail: k.kid };
  if (at > now + HZ1_FUTURE_SKEW_MS) return { error: "issued_in_future" };
  if (at < now - HZ1_MAX_AGE_MS) return { error: "too_old" };
  if (!envs.some((x) => sameEnv(x, p.env))) return { error: "env_not_pinned" };
  return { payload: p, digest: hex(await crypto.subtle.digest("SHA-256", bytes)), kid: k.kid };
}

/**
 * The ledger's rules for one accepted verdict, decided from ONE consistent read of the store (lib/submitstore.ts
 * hz1Read). The same order the batch jobs keep: lib/submitstore.ts earliestOutstandingAll (per path, the earliest
 * undecided receipt first) and the claim's deferrals, which already ran (only a claimed receipt is accepted); the
 * shortest-proof rule of lib/mainindex.ts isShorter (tools/prooflen.py); the prerequisite of lib/prereq.ts
 * prerequisiteOf; duplicates as sub_taken and main_files see them.
 */
export type Hz1Read = {
  /** the receipt as the store holds it; null: no such receipt in the queue */
  receipt: { state: string; path: string; sha256: string; gitBlob: string } | null;
  /** the verdict already recorded for this receipt, if any */
  accepted: { digest: string } | null;
  /** an earlier receipt (lower seq) on the same path still queued or claimed */
  earlierUndecided: boolean;
  /** sub_taken's receipt for (sha256, path) */
  takenBy: number | null;
  /** the path's accepted head (the serializer row) and main's copy, from the index */
  head: { seq: number; sha256: string; normLen: number | null } | null;
  main: { blob: string; normLen: number | null } | null;
  /** the prerequisite is on main or accepted (null prerequisite: true) */
  prereqPresent: boolean;
};
export type Hz1Decision =
  | { kind: "accept"; replacing: boolean; expectHead: number | null }
  | { kind: "replay" }
  | { kind: "wait"; error: "wait_earlier_filing" | "wait_prerequisite" | "length_unknown" | "not_claimed" }
  | { kind: "refuse"; error: "no_such_receipt" | "receipt_mismatch" | "already_decided" | "other_verdict_recorded" }
  | { kind: "reject"; error: "duplicate" | "already_on_main" | "not_shorter"; reason: string };

export function decideHz1(r: Hz1Read, p: Pick<Hz1Payload, "receipt" | "path" | "sha256" | "git_blob">, digest: string, normLen: number,
  shorter: (cur: number, next: number) => boolean): Hz1Decision {
  if (!r.receipt) return { kind: "refuse", error: "no_such_receipt" };
  if (r.receipt.path !== p.path || r.receipt.sha256 !== p.sha256 || r.receipt.gitBlob !== p.git_blob) return { kind: "refuse", error: "receipt_mismatch" };
  if (r.accepted) return r.accepted.digest === digest ? { kind: "replay" } : { kind: "refuse", error: "other_verdict_recorded" };
  if (r.receipt.state === "queued") return { kind: "wait", error: "not_claimed" };
  if (r.receipt.state !== "claimed") return { kind: "refuse", error: "already_decided" };
  if (r.earlierUndecided) return { kind: "wait", error: "wait_earlier_filing" };
  if (r.takenBy !== null && r.takenBy !== p.receipt) return { kind: "reject", error: "duplicate", reason: `duplicate: the same file at ${p.path} was received first as receipt ${r.takenBy}` };
  if ((r.head && r.head.sha256 === p.sha256) || (r.main && r.main.blob === p.git_blob)) {
    return { kind: "reject", error: "duplicate", reason: `duplicate: ${p.path} with these exact bytes is already accepted or on main` };
  }
  const exists = Boolean(r.head || r.main);
  if (exists && !p.path.startsWith("proofs/")) return { kind: "reject", error: "already_on_main", reason: `already_on_main: ${p.path} is already accepted or on main; the first one stays` };
  if (exists) {
    const lens = [r.head?.normLen, r.main?.normLen].filter((x): x is number => typeof x === "number");
    if ((r.head && r.head.normLen === null) || (!r.head && r.main && r.main.normLen === null) || !lens.length) return { kind: "wait", error: "length_unknown" };
    const cur = Math.min(...lens);
    if (!shorter(cur, normLen)) {
      return { kind: "reject", error: "not_shorter", reason: `not_shorter: ${p.path} is already proved; a new proof replaces it only if at least 5% and 20 characters shorter (yours: ${normLen}, current: ${cur})` };
    }
  }
  if (!r.prereqPresent) return { kind: "wait", error: "wait_prerequisite" };
  return { kind: "accept", replacing: exists, expectHead: r.head ? r.head.seq : null };
}
