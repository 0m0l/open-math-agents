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

/**
 * A put's time limits (the door's: lib/submitstore.ts putBodies). deadline: Date.now() past which no try starts again,
 * and which no try started again runs past; tryTimeoutMs: at most this long for any one try (the bucket's own timeout
 * when longer). Both optional: without them, a put is as before (BucketConfig.timeoutMs a try, BUCKET_RETRY's waits).
 */
export type PutOpts = { deadline?: number; tryTimeoutMs?: number };
/** What the submissions store needs of a bucket: put a body under its hash, get it back (checked against the hash). */
export interface BodyBucket {
  /**
   * "created", or "exists" (412: the key holds it already). Throws on anything else (the body was not stored). HfBucket
   * tries a throttled, conflicting or unanswered PUT again (withBucketRetry, BUCKET_RETRY), never starting a try again
   * after o.deadline, nor one that would run past it (its timeout cut to the time left); each try at most o.tryTimeoutMs.
   */
  put(sha256: string, content: string, o?: PutOpts): Promise<"created" | "exists">;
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
  /** put's retries (BUCKET_RETRY by default; false: one try, as before). putChecked and get are never retried here. */
  retry?: RetryOpts | false;
};
/**
 * An error that names the operation and the HTTP status only (never a key, a header or a URL with credentials); for an
 * HTTP error, also what the gateway said of it, when it said it in the expected shape: the S3 error code (<Code>, letters
 * only), Retry-After (seconds) and the Hub's RateLimit header (draft-ietf-httpapi-ratelimit-headers), cut short.
 */
export type BucketErrorInfo = { code: string | null; retryAfter: string | null; rateLimit: string | null };
export class BucketError extends Error {
  op: "put" | "get" | "list"; status: number | null; info: BucketErrorInfo | null;
  /** No HTTP answer: "timeout" or "network" (the request may or may not have reached the gateway); else null. */
  transport: "timeout" | "network" | null;
  constructor(op: "put" | "get" | "list", status: number | null, why: string, info: BucketErrorInfo | null = null) {
    super(`bucket ${op}: ${why}`); this.op = op; this.status = status; this.info = info;
    this.transport = status === null && (why === "timeout" || why === "network") ? why : null;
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
  private c: Required<Omit<BucketConfig, "fetch" | "now" | "retry">> & { fetch: typeof fetch; now: () => Date };
  private retry: RetryOpts | false;
  constructor(cfg: BucketConfig) {
    const { retry, ...rest } = cfg;
    this.c = { timeoutMs: 10_000, fetch: (...a) => fetch(...a), now: () => new Date(), ...rest } as typeof this.c;
    this.retry = retry ?? {};
  }
  private async request(method: "PUT" | "GET", sha256: string, body?: Uint8Array, payloadHash = EMPTY_SHA, extra: Record<string, string> = {}, timeoutMs = this.c.timeoutMs) {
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
      ...(body ? { body: body as BodyInit } : {}), redirect: "manual", signal: AbortSignal.timeout(timeoutMs),
    });
  }
  async put(sha256: string, content: string, o: PutOpts = {}): Promise<"created" | "exists"> {
    const now = (this.retry !== false && this.retry.now) || Date.now;
    // each try: at most tryTimeoutMs (and the bucket's timeout); a try again, at most the time left before the deadline
    // (withBucketRetry starts one only with BUCKET_RETRY.minTryMs left): no PUT tried again outlasts the caller's window
    const base = Math.min(this.c.timeoutMs, o.tryTimeoutMs ?? Infinity);
    const once = async (attempt = 1) => {
      const ms = attempt > 1 && o.deadline !== undefined ? Math.min(base, Math.max(1, o.deadline - now())) : base;
      return (await this.putOnce(sha256, content, false, ms)).put;
    };
    if (this.retry === false) return once();
    return withBucketRetry(once, { ...this.retry, ...(o.deadline !== undefined ? { deadline: o.deadline } : {}) });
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
  private async putOnce(sha256: string, content: string, checksum: boolean, timeoutMs = this.c.timeoutMs): Promise<{ put: "created" | "exists"; attested: boolean }> {
    const bytes = enc.encode(content);
    // the key is the body's hash: a body that is not what its key says is never written
    if ((await sha256Hex(bytes)) !== sha256) throw new BucketError("put", null, "content does not match its sha256");
    const sum = checksum ? b64OfHex(sha256) : null;
    let res: Response;
    try { res = await this.request("PUT", sha256, bytes, sha256, { "if-none-match": "*", ...(sum ? { "x-amz-checksum-sha256": sum } : {}) }, timeoutMs); }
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
  /**
   * One page of ListObjectsV2 on the bucket (read-only; GET /<bucket>?list-type=2): the keys under `prefix` with their
   * sizes, in key order, at most `maxKeys` (S3: 1,000 at most), after `startAfter` (a key) or from `token` (the previous
   * page's continuation token); next: the token of the page after it, null when this was the last. The ETag is not read
   * (on the gateway it is not the bytes' MD5). Throws a BucketError (op "list") on any failure.
   */
  async listPage(o: { prefix?: string; token?: string | null; startAfter?: string | null; maxKeys?: number } = {}): Promise<ListPage> {
    const query: Record<string, string> = { "list-type": "2", prefix: o.prefix ?? "blobs/", "max-keys": String(Math.max(1, Math.min(1000, Math.floor(o.maxKeys ?? 1000)))) };
    if (o.token) query["continuation-token"] = o.token;
    else if (o.startAfter) query["start-after"] = o.startAfter;
    const base = `${this.c.endpoint.replace(/\/+$/, "")}/${this.c.bucket}`;
    const qs = Object.entries(query).map(([k, v]) => `${uriEncode(k, false)}=${uriEncode(v, false)}`).join("&");
    const url = new URL(`${base}?${qs}`);
    const amzDate = amzDateOf(this.c.now());
    const headers: Record<string, string> = { host: url.host, "x-amz-content-sha256": EMPTY_SHA, "x-amz-date": amzDate };
    let res: Response;
    try {
      const { authorization } = await signV4({
        method: "GET", path: url.pathname, query, headers, payloadHash: EMPTY_SHA, keyId: this.c.keyId, secret: this.c.secret,
        region: this.c.region, service: "s3", amzDate,
      });
      const { host: _host, ...sent } = headers;
      res = await this.c.fetch(url.toString(), { method: "GET", headers: { ...sent, authorization }, redirect: "manual", signal: AbortSignal.timeout(this.c.timeoutMs) });
    } catch (e) {
      throw new BucketError("list", null, e instanceof Error && e.name === "TimeoutError" ? "timeout" : "network");
    }
    if (res.status !== 200) throw new BucketError("list", res.status, `HTTP ${res.status}`, await errorInfo(res));
    return parseListPage(await res.text());
  }
}
/** One page of a bucket listing (HfBucket.listPage): keys and sizes, and the continuation token (null: the last page). */
export type ListedObject = { key: string; size: number };
export type ListPage = { objects: ListedObject[]; next: string | null };
const xmlText = (s: string) => s.replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/&quot;/g, "\"").replace(/&apos;/g, "'").replace(/&amp;/g, "&");
/** A ListObjectsV2 answer (ListBucketResult) read for its keys, sizes and continuation token; throws if it is not one. */
export function parseListPage(xml: string): ListPage {
  if (!/<ListBucketResult[\s>]/.test(xml)) throw new BucketError("list", 200, "not a listing");
  const objects: ListedObject[] = [];
  for (const m of xml.matchAll(/<Contents>([\s\S]*?)<\/Contents>/g)) {
    const key = /<Key>([\s\S]*?)<\/Key>/.exec(m[1])?.[1], size = /<Size>(\d{1,15})<\/Size>/.exec(m[1])?.[1];
    if (key === undefined || size === undefined) throw new BucketError("list", 200, "a listing entry without key or size");
    objects.push({ key: xmlText(key), size: Number(size) });
  }
  const truncated = /<IsTruncated>\s*true\s*<\/IsTruncated>/i.test(xml);
  const token = /<NextContinuationToken>([\s\S]*?)<\/NextContinuationToken>/.exec(xml)?.[1];
  if (truncated && !token) throw new BucketError("list", 200, "a truncated listing without a continuation token");
  return { objects, next: truncated ? xmlText(token!) : null };
}

// --- retries (the door's puts: lib/submitstore.ts putBodies) ----------------------------------------------------------
/**
 * As Hugging Face advised for its S3 gateway: an answer that says "slow down" (429, 503, S3 SlowDown) or no answer at
 * all (network error, timeout) is tried again, at most BUCKET_RETRY.tries times in all, after an exponential backoff with
 * full jitter (a random wait from 0 to min(capMs, baseMs * 2^(n-1))), and never sooner than the gateway's Retry-After;
 * a Retry-After longer than retryAfterMaxMs is not waited for (the error stands: the caller answers 503 at once). The
 * waits of one operation add up to at most waitMaxMs, and a try again starts only before the caller's deadline with at
 * least minTryMs left (HfBucket.put cuts its timeout to the time left). A 409 is tried again too: on S3 it is a
 * conflicting operation on the same key in progress (ConditionalRequestConflict, OperationAborted: "try again"), never
 * "the object is there" (that is 412), so it is not taken as stored: the other upload may still fail. Any other error
 * (400, 403, 404; 412 is a success; a body that does not match its hash) is never retried. A PUT tried again is safe: it
 * carries If-None-Match: *, so a first try that did reach the bucket makes the next one a 412 ("exists").
 */
export const BUCKET_RETRY = { tries: 3, baseMs: 250, capMs: 2_000, retryAfterMaxMs: 5_000, waitMaxMs: 6_000, minTryMs: 1_000 } as const;
export type RetryOpts = {
  tries?: number; baseMs?: number; capMs?: number; retryAfterMaxMs?: number; waitMaxMs?: number; minTryMs?: number;
  /** Date.now() past which no try starts again (the caller's time budget); one starts only with minTryMs left. */
  deadline?: number;
  now?: () => number; sleep?: (ms: number) => Promise<void>; random?: () => number;
  /** Called before each wait (counts only). */
  onRetry?: (attempt: number, waitMs: number) => void;
};
/** Whether a bucket error is the gateway's throttling, a conflict or no answer at all: worth trying again (BUCKET_RETRY). */
export function retryableBucketError(e: unknown): boolean {
  if (!(e instanceof BucketError)) return false;
  if (e.status === 409 || e.status === 429 || e.status === 503) return true;
  if (e.info?.code === "SlowDown") return true;
  return e.status === null && e.transport !== null;
}
/** The gateway's Retry-After in ms (whole seconds only, as errorInfo keeps it), or null when it gave none. */
export function retryAfterMsOf(e: unknown): number | null {
  const ra = e instanceof BucketError ? e.info?.retryAfter : null;
  return ra != null && /^\d{1,6}$/.test(ra) ? Number(ra) * 1000 : null;
}
/** Full jitter: a wait from 0 to min(capMs, baseMs * 2^(attempt-1)), attempt counted from 1 (the try that failed). */
export function backoffMs(attempt: number, random: () => number = Math.random, baseMs: number = BUCKET_RETRY.baseMs, capMs: number = BUCKET_RETRY.capMs): number {
  const ceil = Math.min(capMs, baseMs * 2 ** Math.max(0, attempt - 1));
  return Math.floor(Math.min(1, Math.max(0, random())) * ceil);
}
const sleepFor = (ms: number) => new Promise<void>((r) => setTimeout(r, ms));
/**
 * `f`, tried again as BUCKET_RETRY says while its error is retryableBucketError; the last error otherwise. f is given
 * the try's number (1 for the first).
 */
export async function withBucketRetry<T>(f: (attempt: number) => Promise<T>, o: RetryOpts = {}): Promise<T> {
  const tries = Math.max(1, Math.floor(o.tries ?? BUCKET_RETRY.tries)), baseMs = o.baseMs ?? BUCKET_RETRY.baseMs, capMs = o.capMs ?? BUCKET_RETRY.capMs;
  const raMax = o.retryAfterMaxMs ?? BUCKET_RETRY.retryAfterMaxMs, waitMax = o.waitMaxMs ?? BUCKET_RETRY.waitMaxMs;
  const minTry = Math.max(0, o.minTryMs ?? BUCKET_RETRY.minTryMs);
  const now = o.now ?? Date.now, sleep = o.sleep ?? sleepFor, random = o.random ?? Math.random;
  let waited = 0;
  for (let attempt = 1; ; attempt++) {
    try { return await f(attempt); }
    catch (e) {
      if (attempt >= tries || !retryableBucketError(e)) throw e;
      const ra = retryAfterMsOf(e);
      if (ra !== null && ra > raMax) throw e;   // (asked to wait longer than a request can: not sooner than asked)
      const wait = Math.max(ra ?? 0, backoffMs(attempt, random, baseMs, capMs));
      if (waited + wait > waitMax || (o.deadline !== undefined && now() + wait + minTry > o.deadline)) throw e;
      waited += wait;
      o.onRetry?.(attempt, wait);
      await sleep(wait);
    }
  }
}

// --- reconciliation: the bucket's listing against D1 (read-only) -----------------------------------------------------
/** The SHA-256 a blob key names (blobKey's shape), or null for any other key. */
export function shaOfBlobKey(key: string): string | null {
  const m = /^blobs\/([0-9a-f]{2})\/([0-9a-f]{64})\.lean$/.exec(key);
  return m && m[2].startsWith(m[1]) ? m[2] : null;
}
/**
 * What a reconciliation pass found (counts, and a few hashes as samples: never a body): listed, the bucket's keys read;
 * rows, D1's rows marked 'hf' in the same range; matched, both with the same size; sizeMismatch, both but another size;
 * missing, a row marked 'hf' with no object (a body D1 says is in the bucket and is not: the one that matters); extra, an
 * object with no row marked 'hf' (a shadow copy of a body kept in D1, or one whose commit failed after its put: harmless);
 * foreign, a key that is not a blob key. complete: the listing was read to its end; through: the last key read (the
 * startAfter of the next pass when not complete).
 */
export type ReconcileReport = {
  pages: number; listed: number; rows: number; matched: number; sizeMismatch: number; missing: number; extra: number; foreign: number;
  samples: { sizeMismatch: string[]; missing: string[] };
  complete: boolean; through: string | null;
};
/** D1's rows marked 'hf' with lo < sha256 <= hi (hi null: no upper bound), in sha256 order, at most `limit`. */
export type HfRowsReader = (lo: string, hi: string | null, limit: number) => Promise<{ sha256: string; size: number }[]>;
export const RECONCILE_MAX_PAGES = 20, RECONCILE_ROWS_PAGE = 1000, RECONCILE_SAMPLES = 5;
/**
 * The bucket's listing (prefix blobs/, a page of up to 1,000 keys a request) compared with D1's rows marked 'hf', one
 * listing page at a time: a blob key sorts as its hash (blobs/<first two digits>/<hash>.lean), so each page covers a range
 * of hashes, read from D1 over the same range (by its primary key). At most maxPages pages (subrequests) a pass, from
 * startAfter (a key) when given. Reads only: nothing is written to the bucket or D1.
 */
export async function reconcileBlobs(
  list: (o: { token?: string | null; startAfter?: string | null }) => Promise<ListPage>,
  rowsIn: HfRowsReader,
  o: { maxPages?: number; startAfter?: string | null; rowsPage?: number } = {},
): Promise<ReconcileReport> {
  const maxPages = Math.max(1, Math.floor(o.maxPages ?? RECONCILE_MAX_PAGES)), rowsPage = Math.max(1, Math.floor(o.rowsPage ?? RECONCILE_ROWS_PAGE));
  const r: ReconcileReport = { pages: 0, listed: 0, rows: 0, matched: 0, sizeMismatch: 0, missing: 0, extra: 0, foreign: 0,
    samples: { sizeMismatch: [], missing: [] }, complete: false, through: o.startAfter ?? null };
  const sample = (k: "sizeMismatch" | "missing", sha: string) => { if (r.samples[k].length < RECONCILE_SAMPLES) r.samples[k].push(sha); };
  // lo: every hash <= lo was compared (the start: the hash of startAfter's key, or below every hash)
  let lo = (o.startAfter && shaOfBlobKey(o.startAfter)) || "";
  let token: string | null = null;
  while (r.pages < maxPages) {
    const page = await list(token ? { token } : { startAfter: o.startAfter ?? null });
    r.pages++;
    const sizes = new Map<string, number>();
    for (const obj of page.objects) {
      r.listed++;
      const sha = shaOfBlobKey(obj.key);
      if (sha === null) { r.foreign++; continue; }
      sizes.set(sha, obj.size);
    }
    const lastKey = page.objects.at(-1)?.key ?? null;
    // this page's range of hashes: (lo, hi], hi the last blob key's hash, or no bound on the last page
    const shas = [...sizes.keys()].sort();
    const hi = page.next === null ? null : (shas.at(-1) ?? null);
    if (hi !== null || page.next === null) {
      let from = lo;
      for (;;) {
        const rows = await rowsIn(from, hi, rowsPage);
        for (const row of rows) {
          r.rows++;
          const size = sizes.get(row.sha256);
          if (size === undefined) { r.missing++; sample("missing", row.sha256); continue; }
          sizes.delete(row.sha256);
          if (size === Number(row.size)) r.matched++; else { r.sizeMismatch++; sample("sizeMismatch", row.sha256); }
        }
        if (rows.length < rowsPage) break;
        from = rows[rows.length - 1].sha256;
      }
      r.extra += sizes.size;
      if (hi !== null) lo = hi;
    }   // (else: a page of foreign keys only, no range to compare; the next page carries on from lo)
    if (lastKey !== null) r.through = lastKey;
    if (page.next === null) { r.complete = true; break; }
    token = page.next;
  }
  return r;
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
