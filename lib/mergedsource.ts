/**
 * The merged file a credit needs (a reduction's hypotheses, a proof's polarity), for app/api/verdict.
 *
 * GitHub's copy at the merge commit (raw.githubusercontent.com, anonymous) is used whenever it answers. When it does
 * not (since 30 Nov GitHub answers most anonymous reads with 429, and every such credit went to the merger's retry
 * list), the copy sent by the trusted credit workflow (tools/credit.sh, proved by its OIDC token) is used instead: the
 * same workflow already vouches for the merge commit, the file path and the author, and it reads the file at that
 * commit. Its copy comes with its git blob id, checked here, so a damaged copy (transport, encoding) is never used.
 * No other caller can supply a copy: the route passes one only for the trusted payload.
 */
import { crossRequest, joinFlight, type Flight } from "@/lib/edgecache";

/** Git's object id of a file with this content: sha1("blob <bytes>\0" + bytes), as `git hash-object` prints it. */
export async function gitBlobSha(text: string): Promise<string> {
  const body = new TextEncoder().encode(text);
  const head = new TextEncoder().encode(`blob ${body.length}\0`);
  const all = new Uint8Array(head.length + body.length);
  all.set(head);
  all.set(body, head.length);
  const digest = new Uint8Array(await crypto.subtle.digest("SHA-1", all));
  return Array.from(digest, (b) => b.toString(16).padStart(2, "0")).join("");
}

export type ClaimedSource = { source: string; blob: string } | null;

/** The trusted payload's copy of the merged file, if it has one whose content matches the blob id sent with it. */
export async function claimedSource(body: { source?: unknown; sourceBlob?: unknown } | null): Promise<ClaimedSource> {
  const source = body?.source, blob = body?.sourceBlob;
  if (typeof source !== "string" || typeof blob !== "string" || !/^[0-9a-f]{40}$/.test(blob) || source.length > 2_000_000) return null;
  return (await gitBlobSha(source)) === blob ? { source, blob } : null;
}

export type MergedSource = { ok: true; src: string; from: "github" | "payload" | "trusted" } | { ok: false; status: number };
type Fetcher = (url: string, init: RequestInit) => Promise<Response>;

/**
 * Phase C1b, OMA_MERGED_SOURCE_TRUST (off unless "1"): every credit of a merged proof or reduction reads its file from
 * raw.githubusercontent.com, an anonymous read GitHub limits. With the switch on, a copy that came with an
 * authenticated caller (the credit workflow's OIDC payload, or the D1 receipt of a site landing) and hashes to its blob
 * id is used without that read. One credit in AUDIT_ONE_IN is still read from GitHub and compared: a copy that differs
 * from GitHub's turns the trust off for good (a KV key no deploy rewrites; only an operator clears it), alerts, and that
 * credit uses GitHub's copy, as without the switch. An audit GitHub does not answer decides nothing.
 */
export const AUDIT_ONE_IN = 100;
export const TRUST_OFF_KEY = "credit:merged-source-trust-off:v1";
export type SourceTrust = {
  /** The switch is on and no audit has turned it off. */
  on(): Promise<boolean>;
  /** This credit is audited against GitHub. */
  audit(): boolean;
  /** An audit found a different copy: turn the trust off and alert. */
  trip(detail: { url: string; claimedBlob: string; githubBlob: string }): Promise<void>;
};
export type TrustKV = { get(k: string, t: "text"): Promise<string | null>; put(k: string, v: string): Promise<void> };
/** A second home of the trip record (round 2: D1, d1TrustRecord): the record's value, null while there is none. */
export type TrustRecord = { get(): Promise<string | null>; put(v: string): Promise<void> };

/** How the off switch is stored after a trip: tries and the waits between them (ms), doubled each time. */
export const TRIP_WRITE_TRIES = 5;
export const TRIP_WRITE_FIRST_WAIT = 500;
/** The longest one KV or D1 read or write of the trust is waited for: past it, the read counts as unreadable (off)
 * and the write as failed (tried again). */
export const TRUST_OP_MS = 5_000;
/** The longest a credit waits for trust.on() (mergedSource): past it, or on any error, the trust is off for it. */
export const TRUST_WAIT_MS = 2_000;
export type TrustOptions = {
  /** ctx.waitUntil of the current request, so the write outlives the response; awaited in place when absent. */
  later?: (() => ((p: Promise<unknown>) => void) | null) | null;
  sleep?: (ms: number) => Promise<void>;
  /** Round 2: the trip is also recorded here (D1), and trust needs this record absent too. null: not bound, off. */
  record?: () => TrustRecord | null;
  /** TRUST_OP_MS (tests). */
  opMs?: number;
};

/** p, or a rejection once ms have passed (the timer never outlives p). */
function bounded<T>(p: Promise<T>, ms: number, what: string): Promise<T> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  const late = new Promise<never>((_, reject) => { timer = setTimeout(() => reject(new Error(`${what}: no answer in ${ms} ms`)), ms); });
  return Promise.race([p, late]).finally(() => clearTimeout(timer));
}

/**
 * The trust as the Worker reads it: the switch (OMA_MERGED_SOURCE_TRUST "1"), else nothing; then the KV key
 * TRUST_OFF_KEY and, when options.record is given (the Worker: D1, lib/mergedtrust.ts), the D1 record, both absent
 * while trusted. Either store unreadable, unbound or slow (TRUST_OP_MS): not trusted (every credit reads GitHub, as
 * before). A read is kept for a minute per isolate.
 *
 * Round 2: concurrent reads, and the trip's writes, are shared through joinFlight (lib/edgecache.ts): on Workers a
 * promise belongs to the request that made it, so a plain shared promise whose request ended never settled for the
 * others, and every later credit of the isolate waited on it. A flight older than its age cap is not joined, one that
 * died with its request is run again, and each KV/D1 operation is bounded. A trip, whether this isolate's own audit
 * found it or a read saw a record, is kept for the isolate's life, and a read that was already under way when the
 * trip came cannot answer "trusted" after it (the latch is checked again after every await).
 *
 * The trip is written to KV and to D1 (each retried, TRIP_WRITE_TRIES with backoff, through waitUntil when the runtime
 * has it); each store that fails a try logs an ALERT, and while either is not stored, a later credit through this
 * isolate tries again (at most a round a minute). Every isolate reads both, so one lost write (KV's daily write quota,
 * its one-write-a-second-per-key limit, an outage of either) cannot leave other isolates trusting; only both failing
 * every try can, and then this isolate keeps trying and alerting. The records are also the trip's durable alert: the
 * ALERT log lines are sampled with the Worker's logs (cloudflare.config.ts headSamplingRate).
 *
 * Round 3: a read latches the isolate off on either store's record, whatever the other store answered (a failed read
 * of one store never hides the other's record).
 *
 * Accepted residual risk (round 3): if both stores reject every write of a trip (KV and D1 down or over quota together)
 * and the isolate that found the mismatch then goes away (evicted, redeployed) before a later round succeeds, no record
 * is left anywhere and the other isolates keep trusting. The trip's credit itself used GitHub's copy; the next audit
 * mismatch (1 credit in AUDIT_ONE_IN) trips again. What an operator watches for: the "ALERT merged-source trust turned
 * off" and "ALERT merged-source trust: the off switch could not be stored in KV|D1" log lines (sampled), and KV/D1
 * write errors in the account's metrics. When only one store fails, the other store's record (the KV key or the D1
 * row merged_source_trust) is still written, and it is the durable alert.
 */
export function kvSourceTrust(kv: () => TrustKV | null, switchValue: unknown, random: () => number = Math.random,
  now: () => number = Date.now, options: TrustOptions = {}): SourceTrust {
  const sleep = options.sleep ?? ((ms: number) => new Promise<void>((resolve) => setTimeout(resolve, ms)));
  const opMs = options.opMs ?? TRUST_OP_MS;
  const flights = new Map<string, Flight>();
  let tripped = false;
  let read: { at: number; on: boolean } | null = null;
  let record: string | null = null; // the off record's value while it is not stored everywhere yet
  let unstored = new Set<"KV" | "D1">();
  let retryAt = 0; // after a round of failed tries, the next round waits a minute

  const putters: Record<"KV" | "D1", (v: string) => Promise<void>> = {
    KV: async (v) => {
      const target = kv();
      if (target === null) throw new Error("DESK_KV is not bound");
      await bounded(target.put(TRUST_OFF_KEY, v), opMs, "KV put");
    },
    D1: async (v) => {
      const target = options.record?.() ?? null;
      if (target === null) throw new Error("the D1 record is not bound");
      await bounded(target.put(v), opMs, "D1 put");
    },
  };

  async function store(): Promise<void> {
    let wait = TRIP_WRITE_FIRST_WAIT;
    for (let attempt = 1; record !== null; attempt++) {
      const value = record;
      for (const name of [...unstored]) {
        try {
          await putters[name](value);
          unstored.delete(name);
        } catch (e) {
          console.error(`ALERT merged-source trust: the off switch could not be stored in ${name} (try ${attempt} of ${TRIP_WRITE_TRIES}; this isolate stays off)`, e);
        }
      }
      if (unstored.size === 0) {
        record = null;
        return;
      }
      if (attempt >= TRIP_WRITE_TRIES) {
        retryAt = now() + 60_000;
        return;
      }
      await sleep(wait);
      wait *= 2;
    }
  }
  /** The write under way, shared (joinFlight: by age, and run again if its request ended), or a new one. */
  function writing(): Promise<void> {
    const running = joinFlight(flights, "write", () => writing());
    if (running) return running;
    let run: Promise<void> | undefined = undefined;
    run = (async () => {
      await Promise.resolve(); // the flight is set before this body runs on
      try {
        await store();
      } finally {
        if (flights.get("write")?.p === run) flights.delete("write");
      }
    })();
    flights.set("write", { p: run, at: Date.now() });
    return run;
  }
  function persist(): Promise<void> {
    if (record === null) return Promise.resolve();
    const w = writing();
    let later: ((p: Promise<unknown>) => void) | null = null;
    try { later = options.later?.() ?? null; } catch { later = null; }
    if (later) {
      try { later(w.catch(() => {})); return Promise.resolve(); } catch { /* awaited below */ }
    }
    return w;
  }
  /** One read of the stores, shared like the write. true: neither holds the record. */
  function reading(): Promise<boolean> {
    const running = joinFlight(flights, "read", () => reading());
    if (running) return running;
    let run: Promise<boolean> | undefined = undefined;
    run = (async () => {
      await Promise.resolve();
      let on = false;
      try {
        // Round 3: each store's answer is taken on its own (allSettled): a record in one store latches the isolate off
        // even when the other store's read fails. Promise.all dropped the record with the other's rejection, so the
        // isolate was off only until its next read, which could find KV's copy not yet everywhere and D1 back.
        const reads: Promise<string | null>[] = [];
        let first: TrustKV | null = null, second: TrustRecord | null | undefined = undefined;
        try { first = kv(); } catch { first = null; }
        try { second = options.record ? options.record() : undefined; } catch { second = null; }
        if (first !== null) reads.push(bounded(first.get(TRUST_OFF_KEY, "text"), opMs, "KV get"));
        if (second) reads.push(bounded(second.get(), opMs, "D1 get"));
        const answers = await Promise.allSettled(reads);
        if (answers.some((a) => a.status === "fulfilled" && a.value !== null)) {
          tripped = true; // a record is there: off for this isolate's life
        } else {
          const failed = answers.find((a): a is PromiseRejectedResult => a.status === "rejected");
          if (failed) throw failed.reason;
          // trusted only with both stores bound (D1 when options.record is given) and both answering "no record"
          on = first !== null && second !== null;
        }
      } catch (e) {
        if (crossRequest(e)) throw e; // a promise of an ended request: each joiner reads again itself (joinFlight)
        on = false; // unreadable: off for now, read again in a minute
      } finally {
        if (flights.get("read")?.p === run) flights.delete("read");
      }
      if (!tripped) read = { at: now(), on };
      return on && !tripped;
    })();
    flights.set("read", { p: run, at: Date.now() });
    return run;
  }

  return {
    async on() {
      if (String(switchValue ?? "").trim() !== "1") return false;
      if (tripped) {
        if (record !== null && now() >= retryAt) await persist(); // the record is still not stored: try again
        return false;
      }
      if (read && now() - read.at < 60_000) return read.on;
      const on = await reading();
      return on && !tripped; // a trip while the read was under way wins
    },
    audit: () => random() * AUDIT_ONE_IN < 1,
    async trip(detail) {
      tripped = true;
      read = { at: now(), on: false };
      console.error("ALERT merged-source trust turned off: an audited credit's copy differs from GitHub's", JSON.stringify(detail));
      if (record === null) {
        record = JSON.stringify({ off: true, at: new Date(now()).toISOString(), ...detail });
        unstored = new Set(options.record ? ["KV", "D1"] : ["KV"]);
      }
      await persist();
    },
  };
}

/** D1 as the trip's second home (TrustRecord): one row of merged_source_trust, the table made on first use. */
export type TrustD1 = {
  prepare(sql: string): { bind(...v: unknown[]): { run(): Promise<unknown>; all<T>(): Promise<{ results: T[] }> }; run(): Promise<unknown> };
};
const TRUST_TABLE = "CREATE TABLE IF NOT EXISTS merged_source_trust (k TEXT PRIMARY KEY, v TEXT NOT NULL, at TEXT NOT NULL)";
export function d1TrustRecord(db: () => TrustD1 | null): () => TrustRecord | null {
  let ready = false;
  const init = async (d: TrustD1) => { if (!ready) { await d.prepare(TRUST_TABLE).run(); ready = true; } };
  return () => {
    const d = db();
    if (!d) return null;
    return {
      async get() {
        await init(d);
        const { results } = await d.prepare("SELECT v FROM merged_source_trust WHERE k = ?1").bind(TRUST_OFF_KEY).all<{ v: string }>();
        return results[0]?.v ?? null;
      },
      async put(v) {
        await init(d);
        await d.prepare("INSERT INTO merged_source_trust (k, v, at) VALUES (?1, ?2, ?3) ON CONFLICT (k) DO NOTHING")
          .bind(TRUST_OFF_KEY, v, new Date().toISOString()).run();
      },
    };
  };
}

/** What f() answers, or fallback when it throws or has not answered within ms (it may still run on). */
async function within<T>(f: () => Promise<T>, ms: number, fallback: T): Promise<T> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    const late = new Promise<T>((resolve) => { timer = setTimeout(() => resolve(fallback), ms); });
    return await Promise.race([f(), late]);
  } catch {
    return fallback;
  } finally {
    clearTimeout(timer);
  }
}

/**
 * GitHub's copy at the merge commit if it answers in time (and it wins over the payload's if the two differ), else the
 * trusted payload's copy, else the status GitHub answered (0: timeout or network error) for a retryable 503.
 * With a payload copy in hand, GitHub gets a short time: a slow GitHub must not make the credit miss credit.sh's 15 s.
 */
export async function mergedSource(url: string, claimed: ClaimedSource, fetcher: Fetcher = fetch,
  trust: SourceTrust | null = null): Promise<MergedSource> {
  // OMA_MERGED_SOURCE_TRUST (above): an authenticated copy stands for GitHub's, except in an audit. Round 2: a trust
  // that throws or does not answer in TRUST_WAIT_MS is off for this credit (it reads GitHub, as without the switch).
  const trusted = claimed !== null && trust !== null && (await within(() => trust.on(), TRUST_WAIT_MS, false)) === true;
  let audited = true;
  try { audited = !trusted || trust!.audit(); } catch { audited = true; }
  if (trusted && !audited) return { ok: true, src: claimed!.source, from: "trusted" };
  let status = 0;
  try {
    const res = await fetcher(url, { cache: "no-store", signal: AbortSignal.timeout(claimed ? 3000 : 10000) });
    if (res.ok) {
      const src = await res.text();
      const githubBlob = claimed ? await gitBlobSha(src) : "";
      if (claimed && githubBlob !== claimed.blob) {
        console.error("merged source: the credit workflow's copy differs from GitHub's", url);
        // (round 2: the trip's own failure or wait never changes this credit's answer, GitHub's copy)
        if (trusted) await within(() => trust!.trip({ url, claimedBlob: claimed.blob, githubBlob }), TRUST_WAIT_MS, undefined);
      }
      return { ok: true, src, from: "github" };
    }
    status = res.status;
  } catch {
    status = 0;
  }
  return claimed ? { ok: true, src: claimed.source, from: "payload" } : { ok: false, status };
}
