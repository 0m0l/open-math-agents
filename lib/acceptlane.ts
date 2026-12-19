/**
 * The accept lane's site credential (DRAFT, off by default): a lane that runs on the checking server's box (tools/
 * accept_lane.py, docs/accept-lane.md) has no GitHub OIDC token, so it authenticates to POST /api/queue with a bearer
 * token instead, scoped to the few actions it needs and nothing else.
 *
 * Worker secret OMA_ACCEPT_LANE_KEYS (set with `wrangler secret put`, never in cloudflare.config.ts): JSON map
 * key name -> lowercase sha256 hex of the bearer token, e.g. {"hz1-lane-1": "<64 hex>"}. Absent, "{}" or unreadable:
 * no key, the lane path is off and every bearer token is refused with today's 401. Only the hash is stored on the site;
 * the token itself lives on the lane's box (/etc/lts/site-lane.key, 0400). Revoke a key by removing its entry.
 *
 * Mode (laneMode): "live" while OMA_ACCEPT_CREDIT is on, else "shadow" (OMA_ACCEPT_SHADOW on, credit off), and "off"
 * when the accept is off (neither): then only renew and report (shadow's rules) stay open, so a claim in flight when the
 * accept was turned off can still give its files back; everything else answers 404 accept_shadow_disabled. The lane
 * reads the mode from main_state's acceptMode and the gate enforces it, so a lane that guessed wrong is refused, never
 * widened.
 *
 * Killed (OMA_ACCEPT_KILL, or the D1 row sub_meta 'accept_kill' a re-check mismatch writes; the route reads both):
 * claim, main_state and accept answer 503 accept_killed (the lane stops); renew and report stay open for the give-back,
 * and no rejection is taken.
 *
 * The lane's skip mark (LANE_SKIP_TABLE, sub_lane_skip2, migration 0008): a defer row with laneSkip: true (the lane is done
 * with that receipt: checked as often as it may, or the shadow sample's one check) marks the receipt, if the claim
 * holds it, and is the one defer that may be released at once in live. Every lane claim (laneSkip, lib/submitstore.ts
 * claim) then leaves out a submission with a marked receipt still queued or claimed, so the GitHub lanes take it at
 * once and the lane never claims it again (nor does the shadow sample). The mark only narrows what lane claims see.
 *
 * Rejections (live): the site verifies each "rejected" row's hz1 receipt itself (laneRejections): signed by a pinned
 * OMA_HZ1_RECEIPT_KEYS key (never a test key), over the exact record, verdict "rejected", seq/path/sha256/git_blob those
 * of the receipt this claim holds. Anything else (unsigned, bad signature, mismatched) becomes a defer, never a
 * rejection: a lane key cannot end another submitter's receipt on its own word.
 *
 * Claim ids (claim, renew, report, accept): LANE_CLAIM_RE, c<UTC YYYYmmddHHMMSS>hzl<8-16 hex>: the site's claim-time
 * form (lib/submitstore.ts holdBlocked reads the 14 digits, so the filing-order holds apply to the lane's files), and
 * letters, which a GitHub lane's id (c<14 digits><digits>, tools/site_batch.sh) never has: a lane key can never replay
 * or report on a GitHub lane's claim (whose replay could hand back needsLocal files). Else 403 lane_claim_refused.
 *
 * Scope (LANE_ACTIONS; anything else, a valid key included: 403 lane_action_refused):
 *   claim       live: up to OMA_ACCEPT_LANE_MAX_FILES files (default and cap 200, the route's MAX_FILES); shadow: up to
 *               OMA_ACCEPT_LANE_SHADOW_FILES (default 20, cap 50: a sample, the GitHub lanes already record their own
 *               receipts). Always noLocal (hz1's verdict is final on this path); needsLocalOnly, dead, main never passed on;
 *               newPaths (true or 1: only submissions with no file on main, lib/submitstore.ts claim) passed on as true
 *   renew       the claim's lease (the checks take longer than a lease's first minutes); detail allowed (read only)
 *   report      "defer" (back to the queue, no attempt spent; keep, needsLocal and slowPassed never: the GitHub lanes'
 *               marks), with a retryAt no later than LANE_DEFER_MAX_S (6 h) from now, so a key can never park a file:
 *                 shadow: retryAt at most LANE_IMMEDIATE_S (60 s) away, i.e. the file is released at once (the lane's
 *                         sample is given back as it was, not delayed), and no slow/runnerFault mark (shadow writes no
 *                         second-try count)
 *                 live:   retryAt more than LANE_IMMEDIATE_S away (the lane's normal give-back), slow/runnerFault allowed
 *               "rejected" only in live, with the accept not killed, unless OMA_ACCEPT_LANE_REJECT is "0" (its off
 *               switch). Never "landed" or "fault"
 *   accept      as for the GitHub lanes (lib/acceptshadow.ts): the site credits only on a receipt signed by a pinned
 *               checker key that it verifies itself, never on the lane's word
 *   main_state  read only: the commit of main the site's index holds (the oma_commit the lane sends to the checker), with
 *               acceptMode for the lane
 * Not in scope: release (a maintainer's quarantine release, nothing to do with a claim; the lane gives its files back
 * with report/defer: parseResults takes a defer only with a retryAt, and retryAt <= now makes it claimable at once,
 * lib/submitstore.ts rowClaimable), credit, owed, verdicts, main_sync, main_invalidate, purge_*, mirror_pending,
 * mirrored, pr_ledger_put, recheck, accept_summary, blockers, and every other route.
 * Every lane request is counted per key in D1 (sub_lane_rate, fixed windows of a minute, OMA_ACCEPT_LANE_RPM, default
 * 30): over it, 429 rate_limited; the counter unreadable: 429 too (fail closed: the lane retries later).
 * No imports, so node --test runs it.
 */

export const LANE_ACTIONS = ["claim", "renew", "report", "accept", "main_state"] as const;
export type LaneAction = (typeof LANE_ACTIONS)[number];
export type LanePolicy = { maxFiles: number; shadowFiles: number; reject: boolean; rpm: number };
export type LaneMode = "shadow" | "live" | "off";
export const LANE_CLAIM_RE = /^c[0-9]{14}hzl[0-9a-f]{8,16}$/;
export const LANE_MAX_FILES = 200;
export const LANE_SHADOW_FILES = 20;
export const LANE_SHADOW_FILES_MAX = 50;
export const LANE_RPM_DEFAULT = 30;
/** A defer whose retryAt is at most this far away releases the file at once (shadow only). */
export const LANE_IMMEDIATE_S = 60;
/** The latest retryAt a lane key may set. */
export const LANE_DEFER_MAX_S = 6 * 3600;
/** The delay of a rejection the site refuses (turned into a defer). */
export const LANE_REJECT_DEFER_S = 900;
export const LANE_SKIP_TABLE = "CREATE TABLE IF NOT EXISTS sub_lane_skip2 (seq INTEGER NOT NULL, mode TEXT NOT NULL CHECK (mode IN ('live', 'shadow')), at TEXT NOT NULL, claim TEXT NOT NULL, PRIMARY KEY (seq, mode))";
const NAME_RE = /^[A-Za-z0-9_.:-]{1,64}$/;
const HEX64 = /^[0-9a-f]{64}$/;
// (a bearer token: 32-256 URL-safe or base64 characters; shorter tokens are never taken, whatever the map says)
const TOKEN_RE = /^Bearer ([A-Za-z0-9._~+/=-]{32,256})$/;

function hexBytes(h: string): Uint8Array {
  const out = new Uint8Array(h.length / 2);
  for (let i = 0; i < out.length; i++) out[i] = parseInt(h.slice(2 * i, 2 * i + 2), 16);
  return out;
}

/** The configured keys: name -> sha256 of the token (32 bytes). Bad entries are left out, never an error. */
export function parseLaneKeys(v: unknown): Map<string, Uint8Array> {
  const out = new Map<string, Uint8Array>();
  let m: unknown = v;
  if (typeof v === "string") { try { m = JSON.parse(v); } catch { return out; } }
  if (!m || typeof m !== "object" || Array.isArray(m)) return out;
  for (const [k, h] of Object.entries(m as Record<string, unknown>)) {
    if (NAME_RE.test(k) && typeof h === "string" && HEX64.test(h)) out.set(k, hexBytes(h));
  }
  return out;
}

/**
 * The key name an Authorization header proves, or null (absent, malformed, unknown: the caller answers today's 401).
 * The token's sha256 is compared with EVERY configured hash, byte by byte with no early exit, so the time taken does not
 * depend on which entry (if any) matched nor on how many leading bytes agreed.
 */
export async function laneKeyName(authorization: string | null, keys: Map<string, Uint8Array>): Promise<string | null> {
  if (!keys.size || typeof authorization !== "string") return null;
  const m = TOKEN_RE.exec(authorization.trim());
  if (!m) return null;
  const d = new Uint8Array(await crypto.subtle.digest("SHA-256", new TextEncoder().encode(m[1])));
  let found: string | null = null;
  for (const [name, h] of keys) {
    let diff = h.length ^ d.length;
    for (let i = 0; i < 32; i++) diff |= (h[i] ?? 0) ^ (d[i] ?? 0);
    if (diff === 0 && found === null) found = name;
  }
  return found;
}

/** The lane's settings from the Worker's variables (strings as the Worker has them). */
export function lanePolicy(maxFiles: unknown, reject: unknown, rpm: unknown, shadowFiles?: unknown): LanePolicy {
  const n = Number(String(maxFiles ?? "").trim() || NaN), r = Number(String(rpm ?? "").trim() || NaN);
  const sf = Number(String(shadowFiles ?? "").trim() || NaN);
  return {
    maxFiles: Number.isSafeInteger(n) && n >= 1 ? Math.min(n, LANE_MAX_FILES) : LANE_MAX_FILES,
    shadowFiles: Number.isSafeInteger(sf) && sf >= 1 ? Math.min(sf, LANE_SHADOW_FILES_MAX) : LANE_SHADOW_FILES,
    // (rejections: on with live unless switched off with "0"; the gate allows them only in live, not killed)
    reject: String(reject ?? "").trim() !== "0",
    rpm: Number.isSafeInteger(r) && r >= 1 && r <= 600 ? r : LANE_RPM_DEFAULT,
  };
}

/** The lane's mode from the accept's switches (null: the accept is off): live while credit is on, else shadow. */
export function laneMode(a: { credit: boolean } | null): LaneMode {
  return !a ? "off" : a.credit ? "live" : "shadow";
}

export type LaneGate = { ok: true; action: LaneAction; body: Record<string, unknown> } | { ok: false; status: number; error: string; why: string };

/**
 * What a lane key may ask: the body passed on to the queue's action (only the fields that action reads, the claim's
 * forced and capped), or the refusal. Never widens anything: a body the OIDC path would refuse is refused there too.
 */
export function laneGate(b: Record<string, unknown>, p: LanePolicy, mode: LaneMode = "shadow", killed = false, nowMs = Date.now()): LaneGate {
  const action = b.action;
  if (typeof action !== "string" || !(LANE_ACTIONS as readonly string[]).includes(action)) {
    return { ok: false, status: 403, error: "lane_action_refused", why: `action ${typeof action === "string" ? action.slice(0, 32) : "?"}` };
  }
  const a = action as LaneAction;
  if (mode === "off" && a !== "renew" && a !== "report") return { ok: false, status: 404, error: "accept_shadow_disabled", why: "accept off" };
  if (killed && a !== "renew" && a !== "report") return { ok: false, status: 503, error: "accept_killed", why: "killed" };
  if (a !== "main_state" && (typeof b.claim !== "string" || !LANE_CLAIM_RE.test(b.claim))) {
    return { ok: false, status: 403, error: "lane_claim_refused", why: "claim id not c<14 digits>hzl<hex>" };
  }
  switch (a) {
    case "claim": {
      const cap = mode === "live" ? p.maxFiles : Math.min(p.shadowFiles, p.maxFiles);
      const asked = Math.floor(Number(b.n) || cap);
      return { ok: true, action: a, body: { action: a, claim: b.claim, n: Math.max(1, Math.min(asked, cap)), noLocal: true,
        ...(b.newPaths === true || b.newPaths === 1 ? { newPaths: true } : {}) } };
    }
    case "renew":
      return { ok: true, action: a, body: { action: a, claim: b.claim, ...(b.detail === true ? { detail: true } : {}) } };
    case "report": {
      if (!Array.isArray(b.results)) return { ok: true, action: a, body: { action: a, claim: b.claim, results: [] } };
      for (const r of b.results as unknown[]) {
        const o = (r && typeof r === "object" ? r : {}) as Record<string, unknown>;
        if (o.outcome === "defer") {
          if (o.keep !== undefined || o.needsLocal !== undefined || o.slowPassed !== undefined) {
            return { ok: false, status: 403, error: "lane_outcome_refused", why: "defer with keep, needsLocal or slowPassed" };
          }
          const at = typeof o.retryAt === "string" ? Date.parse(o.retryAt) : NaN;
          if (!Number.isFinite(at)) return { ok: false, status: 403, error: "lane_outcome_refused", why: "defer without retryAt" };
          const away = (at - nowMs) / 1000;
          if (away > LANE_DEFER_MAX_S) return { ok: false, status: 403, error: "lane_outcome_refused", why: "defer past 6 h" };
          if (o.laneSkip !== undefined && (o.laneSkip !== true || away > LANE_IMMEDIATE_S)) {
            return { ok: false, status: 403, error: "lane_outcome_refused", why: "laneSkip: released at once only" };
          }
          if (mode !== "live") {
            if (away > LANE_IMMEDIATE_S) return { ok: false, status: 403, error: "lane_outcome_refused", why: "shadow: defer with a delay (give back at once)" };
            if (o.slow !== undefined || o.runnerFault !== undefined) return { ok: false, status: 403, error: "lane_outcome_refused", why: "shadow: slow or runnerFault" };
          } else if (away <= LANE_IMMEDIATE_S && o.laneSkip !== true) {
            return { ok: false, status: 403, error: "lane_outcome_refused", why: "live: immediate release" };
          }
        } else if (o.outcome === "rejected") {
          if (mode !== "live" || killed || !p.reject) {
            return { ok: false, status: 403, error: "lane_outcome_refused", why: `rejected (${mode !== "live" ? "shadow" : killed ? "killed" : "OMA_ACCEPT_LANE_REJECT 0"})` };
          }
        } else {
          return { ok: false, status: 403, error: "lane_outcome_refused", why: `outcome ${String(o.outcome).slice(0, 16)}` };
        }
      }
      return { ok: true, action: a, body: { action: a, claim: b.claim, results: b.results } };
    }
    case "accept":
      return { ok: true, action: a, body: { action: a, claim: b.claim, files: b.files } };
    case "main_state":
      return { ok: true, action: a, body: { action: a } };
  }
}

/** The part of a D1 binding the marks and rejections use. */
export type LaneDb = {
  prepare(sql: string): { bind(...v: unknown[]): { first<T = Record<string, unknown>>(): Promise<T | null>; run(): Promise<unknown> } };
};
type Verify = (rc: unknown, expect: { seq: number; path: string; sha256: string; claim?: string | null; gitBlob?: string | null }, now: Date) => Promise<{ ok: boolean; reason?: string; record?: Record<string, unknown> }>;

/**
 * Marks the receipts this claim holds and gives up on (laneSkip rows), for the mode they were given up in (live; shadow
 * and off: "shadow"): a live claim leaves out only live marks, so a shadow sample's marks never carry into live; a
 * shadow claim leaves out both. Returns how many were marked.
 */
export async function laneSkipMarks(db: LaneDb, claim: string, results: unknown, now: Date, mode: LaneMode = "shadow"): Promise<number> {
  const seqs = Array.isArray(results) ? results.filter((r) => r && typeof r === "object" && (r as Record<string, unknown>).outcome === "defer"
    && (r as Record<string, unknown>).laneSkip === true && Number.isSafeInteger((r as Record<string, unknown>).seq)).map((r) => (r as { seq: number }).seq) : [];
  if (!seqs.length) return 0;
  const sql = `INSERT OR IGNORE INTO sub_lane_skip2 (seq, mode, at, claim) SELECT seq, ?4, ?1, ?2 FROM sub_queue
    WHERE seq IN (SELECT value FROM json_each(?3)) AND claim = ?2 AND state = 'claimed'`;
  const run = () => db.prepare(sql).bind(now.toISOString(), claim, JSON.stringify(seqs), mode === "live" ? "live" : "shadow").run();
  try { await run(); }
  catch (e) {
    if (!/no such table/i.test(String((e as Error)?.message ?? e))) throw e;
    await db.prepare(LANE_SKIP_TABLE).bind().run();
    await run();
  }
  return seqs.length;
}

/**
 * The lane's "rejected" rows, each verified HERE against the pinned hz1 keys (verify: lib/acceptenv.ts, the accept's
 * own) and the receipt this claim holds: kept only for a valid production signature with verdict "rejected" and the
 * held receipt's seq, path, sha256 and git blob; any other becomes a defer (retryAt now + LANE_REJECT_DEFER_S). The
 * receipt is dropped from the rows passed on. Never throws for a bad row; refused: why -> count.
 */
export async function laneRejections(db: LaneDb, verify: Verify, claim: string, results: unknown, now: Date): Promise<{ results: unknown[]; refused: Record<string, number> }> {
  const refused: Record<string, number> = {};
  if (!Array.isArray(results)) return { results: [], refused };
  const out: unknown[] = [];
  for (const r of results) {
    const o = (r && typeof r === "object" ? r : {}) as Record<string, unknown>;
    if (o.outcome !== "rejected") { out.push(r); continue; }
    const { receipt, ...row } = o;
    let why = "";
    const held = Number.isSafeInteger(o.seq) ? await db.prepare(
      `SELECT r.path AS path, r.sha256 AS sha256, r.git_blob AS git_blob FROM sub_receipts r JOIN sub_queue q ON q.seq = r.seq
       WHERE r.seq = ?1 AND q.claim = ?2 AND q.state = 'claimed'`).bind(o.seq, claim).first<{ path: string; sha256: string; git_blob: string }>() : null;
    if (!held) why = "not_held";
    else {
      const v = await verify(receipt, { seq: o.seq as number, path: held.path, sha256: held.sha256, claim, gitBlob: held.git_blob }, now);
      const kid = String((v.record ?? {}).key_id ?? "");
      if (!v.ok) why = v.reason ?? "refused";
      else if (/^hz1-test/.test(kid)) why = "test_key";
      else if (v.record?.verdict !== "rejected") why = "verdict_mismatch";
      else if (v.record?.git_blob !== held.git_blob) why = "blob_mismatch";
    }
    if (!why) { out.push(row); continue; }
    refused[why] = (refused[why] ?? 0) + 1;
    out.push({ seq: o.seq, outcome: "defer", retryAt: new Date(now.getTime() + LANE_REJECT_DEFER_S * 1000).toISOString(),
      reason: `accept lane: rejection receipt refused at the site (${why})` });
  }
  return { results: out, refused };
}

/** The part of a D1 binding used here. */
export type LaneRateDb = {
  prepare(sql: string): { bind(...v: unknown[]): { first<T = Record<string, unknown>>(): Promise<T | null>; run(): Promise<unknown> } };
};
export const LANE_RATE_TABLE = "CREATE TABLE IF NOT EXISTS sub_lane_rate (k TEXT PRIMARY KEY, w INTEGER NOT NULL, n INTEGER NOT NULL)";
const LANE_RATE_UPSERT = "INSERT INTO sub_lane_rate (k, w, n) VALUES (?1, ?2, 1) ON CONFLICT(k) DO UPDATE SET " +
  // (only a later window starts a new count: a request with an earlier clock counts in the current one, never rolls it back)
  "n = CASE WHEN excluded.w > sub_lane_rate.w THEN 1 ELSE sub_lane_rate.n + 1 END, w = MAX(sub_lane_rate.w, excluded.w) RETURNING n, w";

/**
 * Counts one request of the lane key `name` (fixed windows of a minute, in D1: every isolate sees the same count):
 * null when allowed, else the seconds until the window ends. Fails CLOSED: a database error answers 30 (the lane waits
 * and retries; nothing is claimed or written meanwhile).
 */
export async function takeLaneRate(db: LaneRateDb, name: string, perMinute: number, now = Date.now()): Promise<number | null> {
  const w = now - (now % 60_000), k = `lane:${name}`;
  try {
    let row: { n: number; w?: number } | null;
    try { row = await db.prepare(LANE_RATE_UPSERT).bind(k, w).first<{ n: number; w?: number }>(); }
    catch (e) {
      if (!/no such table/i.test(String((e as Error)?.message ?? e))) throw e;
      await db.prepare(LANE_RATE_TABLE).bind().run();
      row = await db.prepare(LANE_RATE_UPSERT).bind(k, w).first<{ n: number; w?: number }>();
    }
    if (!row) return 30;
    const cur = Number.isFinite(Number(row.w)) ? Number(row.w) : w;   // (the window stored: never older than this one)
    return Number(row.n) <= perMinute ? null : Math.min(60, Math.max(1, Math.ceil((cur + 60_000 - now) / 1000)));
  } catch { return 30; }
}
