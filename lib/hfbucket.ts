/**
 * Proof bodies in a Hugging Face Storage Bucket (hf://buckets/Left-To-Solve/proof-intake, private), through its
 * S3-compatible gateway (https://huggingface.co/docs/hub/storage-buckets-s3): path-style, AWS Signature Version 4,
 * signed here with WebCrypto (no SDK). A body is stored once, under its SHA-256 (blobKey), never overwritten (PUT with
 * If-None-Match: *; 412: already there). No Workers imports, so tests run it under node.
 *
 * Where a body goes is the Worker variable SUBMIT_BLOB_STORE (lib/submitenv.ts, cloudflare.config.ts): "d1" (default:
 * D1 only, as before), "shadow" (D1, and a copy in the bucket that never fails a submission), "hf" (the bucket only: a
 * submission whose bodies the bucket did not take gets no receipt; D1 keeps a row with empty content, store = 'hf').
 * The keys (HF_S3_KEY_ID, HF_S3_SECRET) are Worker secrets: never logged, never in an error message.
 */
export type BlobStoreMode = "d1" | "shadow" | "hf";
export const blobStoreMode = (v: unknown): BlobStoreMode => {
  const s = String(v ?? "").trim().toLowerCase();
  return s === "shadow" || s === "hf" ? s : "d1";
};
/** The gateway of the Left-To-Solve organization's buckets and the intake bucket. */
export const HF_INTAKE = { endpoint: "https://left-to-solve.s3.hf.co", bucket: "proof-intake", region: "us-east-1" } as const;
/** A body's key: blobs/<first two hex digits>/<sha256>.lean (never a leading or trailing '/', '//', '..' or '\'). */
export function blobKey(sha256: string): string {
  if (!/^[0-9a-f]{64}$/.test(sha256)) throw new Error("bad sha256");
  return `blobs/${sha256.slice(0, 2)}/${sha256}.lean`;
}

/** What the submissions store needs of a bucket: put a body under its hash, get it back (checked against the hash). */
export interface BodyBucket {
  /** "created", or "exists" (412: the key holds it already). Throws on anything else (the body was not stored). */
  put(sha256: string, content: string): Promise<"created" | "exists">;
  /** The body, its SHA-256 checked; null when the bucket has no such key. Throws on anything else. */
  get(sha256: string): Promise<string | null>;
  /**
   * put, asking the bucket to check the bytes against their SHA-256 (x-amz-checksum-sha256): attested is true only when
   * the bucket took them (2xx) and answered with that same checksum (S3: computed over the bytes it stored). The
   * backfill's alone (blobBackfillStep): optional, a bucket without it is read back as before.
   */
  putChecked?(sha256: string, content: string): Promise<{ put: "created" | "exists"; attested: boolean }>;
  /** put with no check for an object already there (R2Mirror: the bytes still checked by the store); optional. */
  putFresh?(sha256: string, content: string): Promise<"created">;
}

const enc = new TextEncoder();
const hex = (b: ArrayBuffer | Uint8Array) => [...new Uint8Array(b)].map((x) => x.toString(16).padStart(2, "0")).join("");
export const sha256Hex = async (data: string | Uint8Array) =>
  hex(await crypto.subtle.digest("SHA-256", (typeof data === "string" ? enc.encode(data) : data) as BufferSource));
async function hmac(key: Uint8Array | string, data: string): Promise<Uint8Array> {
  const k = await crypto.subtle.importKey("raw", (typeof key === "string" ? enc.encode(key) : key) as BufferSource, { name: "HMAC", hash: "SHA-256" }, false, ["sign"]);
  return new Uint8Array(await crypto.subtle.sign("HMAC", k, enc.encode(data)));
}
/** RFC 3986 encoding as SigV4 wants it (A-Z a-z 0-9 - . _ ~ kept); '/' kept in a path. */
const uriEncode = (s: string, path: boolean) => [...enc.encode(s)].map((b) => {
  const c = String.fromCharCode(b);
  return /[A-Za-z0-9\-._~]/.test(c) || (path && c === "/") ? c : `%${b.toString(16).toUpperCase().padStart(2, "0")}`;
}).join("");

export type SigV4Input = {
  method: string;
  /** The path as sent (already encoded or not: each segment is encoded once here) and the query (k=v&..., decoded). */
  path: string; query?: Record<string, string>;
  /** Every header to sign (host and x-amz-date included); names in any case. */
  headers: Record<string, string>;
  payloadHash: string;
  keyId: string; secret: string; region: string; service: string;
  /** YYYYMMDDTHHMMSSZ, the x-amz-date header's value */
  amzDate: string;
};
/** AWS Signature Version 4 for one request (header auth): the Authorization header's value and its parts. */
export async function signV4(i: SigV4Input) {
  const headers = Object.entries(i.headers).map(([k, v]) => [k.toLowerCase().trim(), String(v).trim().replace(/\s+/g, " ")] as const)
    .sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0));
  const signedHeaders = headers.map(([k]) => k).join(";");
  const path = i.path.split("/").map((seg) => uriEncode(decodeURIComponent(seg), false)).join("/");
  const query = Object.entries(i.query ?? {}).map(([k, v]) => [uriEncode(k, false), uriEncode(v, false)])
    .sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0)).map(([k, v]) => `${k}=${v}`).join("&");
  const canonicalRequest = [i.method.toUpperCase(), path.startsWith("/") ? path : `/${path}`, query,
    headers.map(([k, v]) => `${k}:${v}\n`).join(""), signedHeaders, i.payloadHash].join("\n");
  const day = i.amzDate.slice(0, 8), scope = `${day}/${i.region}/${i.service}/aws4_request`;
  const stringToSign = ["AWS4-HMAC-SHA256", i.amzDate, scope, await sha256Hex(canonicalRequest)].join("\n");
  let key = await hmac(`AWS4${i.secret}`, day);
  for (const part of [i.region, i.service, "aws4_request"]) key = await hmac(key, part);
  const signature = hex(await hmac(key, stringToSign));
  return {
    canonicalRequest, stringToSign, signedHeaders, signature,
    authorization: `AWS4-HMAC-SHA256 Credential=${i.keyId}/${scope},SignedHeaders=${signedHeaders},Signature=${signature}`,
  };
}
const amzDateOf = (d: Date) => d.toISOString().replace(/[-:]/g, "").replace(/\.\d{3}/, "");
const EMPTY_SHA = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";

export type BucketConfig = {
  endpoint: string; bucket: string; region: string; keyId: string; secret: string;
  fetch?: typeof fetch; timeoutMs?: number; now?: () => Date;
};
/**
 * An error that names the operation and the HTTP status only (never a key, a header or a URL with credentials); for an
 * HTTP error, also what the gateway said of it, when it said it in the expected shape: the S3 error code (<Code>, letters
 * only), Retry-After (seconds) and the Hub's RateLimit header (draft-ietf-httpapi-ratelimit-headers), cut short.
 */
export type BucketErrorInfo = { code: string | null; retryAfter: string | null; rateLimit: string | null };
export class BucketError extends Error {
  op: "put" | "get"; status: number | null; info: BucketErrorInfo | null;
  constructor(op: "put" | "get", status: number | null, why: string, info: BucketErrorInfo | null = null) {
    super(`bucket ${op}: ${why}`); this.op = op; this.status = status; this.info = info;
  }
}
/** What an error response says of itself (BucketErrorInfo), read from at most a few KB of its body; never throws. */
async function errorInfo(res: Response): Promise<BucketErrorInfo> {
  let text = "";
  try { text = (await res.text()).slice(0, 4096); } catch { /* none */ }
  const code = /<Code>([A-Za-z]{1,40})<\/Code>/.exec(text)?.[1] ?? null;
  const ra = res.headers.get("retry-after")?.trim() ?? "";
  const rl = res.headers.get("ratelimit")?.trim() ?? "";
  return { code, retryAfter: /^\d{1,6}$/.test(ra) ? ra : null, rateLimit: /^[\w";=,|.\- ]{1,120}$/.test(rl) ? rl : null };
}
/** A hex SHA-256 as base64 (the x-amz-checksum-sha256 value). */
const b64OfHex = (h: string) => btoa(String.fromCharCode(...h.match(/../g)!.map((x) => parseInt(x, 16))));

/** Hugging Face's hosts a GET may be redirected to: hf.co, huggingface.co and their subdomains (cas-bridge.xethub.hf.co). */
const REDIRECT_DOMAINS = ["hf.co", "huggingface.co"] as const;
/** Whether a redirect target may be followed: https, no credentials in the URL, a Hugging Face host (REDIRECT_DOMAINS). */
export function redirectAllowed(u: URL): boolean {
  if (u.protocol !== "https:" || u.username !== "" || u.password !== "") return false;
  if (u.port !== "") return false;   // (443 is the default: URL gives "")
  const host = u.hostname.toLowerCase().replace(/\.$/, "");
  return REDIRECT_DOMAINS.some((d) => host === d || host.endsWith(`.${d}`));
}
/** The intake bucket through the S3 gateway. */
export class HfBucket implements BodyBucket {
  private c: Required<Omit<BucketConfig, "fetch" | "now">> & { fetch: typeof fetch; now: () => Date };
  constructor(cfg: BucketConfig) {
    this.c = { timeoutMs: 10_000, fetch: (...a) => fetch(...a), now: () => new Date(), ...cfg } as typeof this.c;
  }
  private async request(method: "PUT" | "GET", sha256: string, body?: Uint8Array, payloadHash = EMPTY_SHA, extra: Record<string, string> = {}) {
    const url = new URL(`${this.c.endpoint.replace(/\/+$/, "")}/${this.c.bucket}/${blobKey(sha256)}`);
    const amzDate = amzDateOf(this.c.now());
    const headers: Record<string, string> = { host: url.host, "x-amz-content-sha256": payloadHash, "x-amz-date": amzDate, ...extra };
    const { authorization } = await signV4({
      method, path: url.pathname, headers, payloadHash, keyId: this.c.keyId, secret: this.c.secret,
      region: this.c.region, service: "s3", amzDate,
    });
    const { host: _host, ...sent } = headers;   // (fetch sets Host itself)
    return this.c.fetch(url.toString(), {
      method, headers: { ...sent, authorization, ...(body ? { "content-type": "application/octet-stream" } : {}) },
      ...(body ? { body: body as BodyInit } : {}), redirect: "manual", signal: AbortSignal.timeout(this.c.timeoutMs),
    });
  }
  async put(sha256: string, content: string): Promise<"created" | "exists"> {
    return (await this.putOnce(sha256, content, false)).put;
  }
  /**
   * Per isolate: set once the gateway refused a PUT that carried x-amz-checksum-sha256 (400, 501) and took it without:
   * putChecked then sends no checksum (and is never attested), so the backfill reads every row back, as before.
   */
  private noChecksum = false;
  async putChecked(sha256: string, content: string): Promise<{ put: "created" | "exists"; attested: boolean }> {
    if (this.noChecksum) return { put: (await this.putOnce(sha256, content, false)).put, attested: false };
    try { return await this.putOnce(sha256, content, true); }
    catch (e) {
      if (!(e instanceof BucketError) || (e.status !== 400 && e.status !== 501)) throw e;
      const again = await this.putOnce(sha256, content, false);   // (If-None-Match: * still: never an overwrite)
      this.noChecksum = true;
      return { put: again.put, attested: false };
    }
  }
  private async putOnce(sha256: string, content: string, checksum: boolean): Promise<{ put: "created" | "exists"; attested: boolean }> {
    const bytes = enc.encode(content);
    // the key is the body's hash: a body that is not what its key says is never written
    if ((await sha256Hex(bytes)) !== sha256) throw new BucketError("put", null, "content does not match its sha256");
    const sum = checksum ? b64OfHex(sha256) : null;
    let res: Response;
    try { res = await this.request("PUT", sha256, bytes, sha256, { "if-none-match": "*", ...(sum ? { "x-amz-checksum-sha256": sum } : {}) }); }
    catch (e) { throw new BucketError("put", null, e instanceof Error && e.name === "TimeoutError" ? "timeout" : "network"); }
    if (res.status === 200 || res.status === 201 || res.status === 204 || res.status === 412) {
      try { await res.body?.cancel(); } catch { /* nothing to read */ }
      // 412: If-None-Match: * held: the same key, so the same bytes (never attested: nothing was checked)
      if (res.status === 412) return { put: "exists", attested: false };
      return { put: "created", attested: sum !== null && res.headers.get("x-amz-checksum-sha256")?.trim() === sum };
    }
    throw new BucketError("put", res.status, `HTTP ${res.status}`, await errorInfo(res));
  }
  async get(sha256: string): Promise<string | null> {
    let res: Response;
    try {
      res = await this.request("GET", sha256);
      // the gateway answers 302 to a signed CDN address: followed here without the Authorization header (a presigned
      // URL with another auth header is refused, and the key must not leave for another host), and only to an https
      // address on Hugging Face's own hosts (redirectAllowed); any other target is an error that names no URL
      for (let hop = 0; hop < 3 && res.status >= 300 && res.status < 400; hop++) {
        const to = res.headers.get("location");
        if (!to) break;
        try { await res.body?.cancel(); } catch { /* */ }
        let next: URL | null = null;
        try { next = new URL(to, this.c.endpoint); } catch { /* unparsable: refused below */ }
        if (!next || !redirectAllowed(next)) throw new BucketError("get", res.status, "redirect to a host that is not Hugging Face's");
        res = await this.c.fetch(next.toString(), { method: "GET", redirect: "manual", signal: AbortSignal.timeout(this.c.timeoutMs) });
      }
    } catch (e) {
      if (e instanceof BucketError) throw e;
      throw new BucketError("get", null, e instanceof Error && e.name === "TimeoutError" ? "timeout" : "network");
    }
    if (res.status === 404) { try { await res.body?.cancel(); } catch { /* */ } return null; }
    if (res.status !== 200) throw new BucketError("get", res.status, `HTTP ${res.status}`, await errorInfo(res));
    const bytes = new Uint8Array(await res.arrayBuffer());
    if ((await sha256Hex(bytes)) !== sha256) throw new BucketError("get", 200, "sha256 mismatch");
    return new TextDecoder("utf-8", { fatal: true }).decode(bytes);
  }
}

// --- the R2 mirror ---------------------------------------------------------------------------------------------------
/**
 * A second copy of the proof bodies, off Hugging Face: a Cloudflare R2 bucket (lts-proof-bodies) bound to the Worker as
 * BLOB_MIRROR, under the same keys as the Hugging Face bucket (blobKey). Tests run it under node with a stub of the binding.
 *
 * The Worker variable SUBMIT_BLOB_MIRROR (lib/submitenv.ts, cloudflare.config.ts): "off" (default) or "r2". When "r2",
 * every body written to the Hugging Face bucket (the door in "shadow" or "hf" mode, each backfill step) is also put here;
 * an object already here with the same size and the same stored SHA-256 (R2's checksums.sha256) is left as it is. A
 * failure here is counted, never fatal: it never fails or holds up a submission (each operation is bounded by
 * MIRROR_TIMEOUT_MS); a backfill row whose put failed stays in D1 (lib/submitstore.ts blobBackfillStep). Whatever the variable, while the binding is
 * there, a claim, a credit or the purge reads a body from here when the Hugging Face bucket cannot serve it (its
 * SHA-256 checked, as the bucket's).
 */

export type BlobMirrorMode = "off" | "r2";
export const blobMirrorMode = (v: unknown): BlobMirrorMode => (String(v ?? "").trim().toLowerCase() === "r2" ? "r2" : "off");
/** The R2 bucket's name (created once by the owner: see cloudflare.config.ts BLOB_MIRROR). */
export const R2_MIRROR_BUCKET = "lts-proof-bodies";
/** At most this long for one R2 operation (head, put or get): past it, the operation counts as failed. */
export const MIRROR_TIMEOUT_MS = 5_000;

/** What this needs of the R2 binding (a subset of the Workers R2Bucket API). */
export interface R2Like {
  head(key: string): Promise<{ size: number; checksums?: { sha256?: ArrayBuffer } } | null>;
  put(key: string, value: Uint8Array, options?: { sha256?: string; httpMetadata?: { contentType?: string } }): Promise<unknown>;
  get(key: string): Promise<{ arrayBuffer(): Promise<ArrayBuffer> } | null>;
}
/** An error that names the operation only (never a key or a body). */
export class MirrorError extends Error {
  op: "put" | "get"; status: number | null;
  constructor(op: "put" | "get", why: string, status: number | null = null) { super(`mirror ${op}: ${why}`); this.op = op; this.status = status; }
}
async function bounded<T>(p: Promise<T>, ms: number, op: "put" | "get"): Promise<T> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    return await Promise.race([p, new Promise<never>((_, reject) => { timer = setTimeout(() => reject(new MirrorError(op, "timeout")), ms); })]);
  } finally { if (timer !== undefined) clearTimeout(timer); }
}
/** The R2 copy, with the same contract as the Hugging Face bucket (lib/hfbucket.ts BodyBucket). */
export class R2Mirror implements BodyBucket {
  private r2: R2Like; private timeoutMs: number;
  constructor(r2: R2Like, timeoutMs = MIRROR_TIMEOUT_MS) { this.r2 = r2; this.timeoutMs = timeoutMs; }
  /**
   * "exists" when an object of the same size whose stored SHA-256 (checksums.sha256, kept by R2 from a put that gave
   * one) is this body's is there (nothing written), else "created": the object is written, or written over, with
   * sha256 (R2 checks the bytes against it). Throws on any failure.
   */
  async put(sha256: string, content: string): Promise<"created" | "exists"> {
    const bytes = enc.encode(content);
    if ((await sha256Hex(bytes)) !== sha256) throw new MirrorError("put", "content does not match its sha256");
    const key = blobKey(sha256);
    let head: { size: number; checksums?: { sha256?: ArrayBuffer } } | null;
    try { head = await bounded(this.r2.head(key), this.timeoutMs, "put"); }
    catch (e) { throw e instanceof MirrorError ? e : new MirrorError("put", "head failed"); }
    // (the same size with no stored SHA-256, or another one, is written over: its bytes are not known to be these)
    const stored = head?.checksums?.sha256;
    if (head && Number(head.size) === bytes.length && stored && stored.byteLength === 32 && hex(stored) === sha256) return "exists";
    // (sha256: R2 checks the bytes it received against it and refuses the write otherwise)
    try { await bounded(this.r2.put(key, bytes, { sha256, httpMetadata: { contentType: "application/octet-stream" } }), this.timeoutMs, "put"); }
    catch (e) { throw e instanceof MirrorError ? e : new MirrorError("put", "put failed"); }
    return "created";
  }
  /**
   * put without the head first (the backfill's: its bodies are new to R2, and an object under this key can only hold
   * these bytes, R2 checking them against sha256): one operation in place of two. "created", or throws.
   */
  async putFresh(sha256: string, content: string): Promise<"created"> {
    const bytes = enc.encode(content);
    if ((await sha256Hex(bytes)) !== sha256) throw new MirrorError("put", "content does not match its sha256");
    try { await bounded(this.r2.put(blobKey(sha256), bytes, { sha256, httpMetadata: { contentType: "application/octet-stream" } }), this.timeoutMs, "put"); }
    catch (e) { throw e instanceof MirrorError ? e : new MirrorError("put", "put failed"); }
    return "created";
  }
  /** The body, its SHA-256 checked; null when R2 has no such key. Throws on anything else (other bytes included). */
  async get(sha256: string): Promise<string | null> {
    const key = blobKey(sha256);
    let bytes: Uint8Array;
    try {
      const obj = await bounded(this.r2.get(key), this.timeoutMs, "get");
      if (!obj) return null;
      bytes = new Uint8Array(await bounded(obj.arrayBuffer(), this.timeoutMs, "get"));
    } catch (e) { throw e instanceof MirrorError ? e : new MirrorError("get", "get failed"); }
    if ((await sha256Hex(bytes)) !== sha256) throw new MirrorError("get", "sha256 mismatch", 200);
    return new TextDecoder("utf-8", { fatal: true }).decode(bytes);
  }
}
