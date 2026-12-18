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
 * Scope (LANE_ACTIONS; anything else, a valid key included: 403 lane_action_refused):
 *   claim       up to OMA_ACCEPT_LANE_MAX_FILES files (default and cap 200, the route's MAX_FILES), always noLocal (the
 *               lane runs no Lean of its own); needsLocalOnly, dead and main are never passed on
 *   renew       the claim's lease (the checks take longer than a lease's first minutes); detail allowed (read only)
 *   report      outcome "defer" only (back to the queue, no attempt spent; slow and runnerFault allowed, keep and
 *               needsLocal not: those are the GitHub lanes' push and runner marks), and "rejected" only while
 *               OMA_ACCEPT_LANE_REJECT is "1" (default off: the lane can never end a receipt). Never "landed" or "fault"
 *   accept      as for the GitHub lanes (lib/acceptshadow.ts): the site credits only on a receipt signed by a pinned
 *               checker key that it verifies itself, never on the lane's word
 *   main_state  read only: the commit of main the site's index holds (the oma_commit the lane sends to the checker)
 * Not in scope: release (a maintainer's quarantine release; the lane gives its files back with report/defer), credit,
 * owed, verdicts, main_sync, main_invalidate, purge_*, mirror_pending, mirrored, pr_ledger_put, recheck,
 * accept_summary, blockers, and every other route.
 * Every lane request is counted per key in D1 (sub_lane_rate, fixed windows of a minute, OMA_ACCEPT_LANE_RPM, default
 * 30): over it, 429 rate_limited; the counter unreadable: 429 too (fail closed: the lane retries later).
 * No imports, so node --test runs it.
 */

export const LANE_ACTIONS = ["claim", "renew", "report", "accept", "main_state"] as const;
export type LaneAction = (typeof LANE_ACTIONS)[number];
export type LanePolicy = { maxFiles: number; reject: boolean; rpm: number };
export const LANE_MAX_FILES = 200;
export const LANE_RPM_DEFAULT = 30;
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
export function lanePolicy(maxFiles: unknown, reject: unknown, rpm: unknown): LanePolicy {
  const n = Number(String(maxFiles ?? "").trim() || NaN), r = Number(String(rpm ?? "").trim() || NaN);
  return {
    maxFiles: Number.isSafeInteger(n) && n >= 1 ? Math.min(n, LANE_MAX_FILES) : LANE_MAX_FILES,
    reject: String(reject ?? "").trim() === "1",
    rpm: Number.isSafeInteger(r) && r >= 1 && r <= 600 ? r : LANE_RPM_DEFAULT,
  };
}

export type LaneGate = { ok: true; action: LaneAction; body: Record<string, unknown> } | { ok: false; status: number; error: string; why: string };

/**
 * What a lane key may ask: the body passed on to the queue's action (only the fields that action reads, the claim's
 * forced and capped), or the refusal. Never widens anything: a body the OIDC path would refuse is refused there too.
 */
export function laneGate(b: Record<string, unknown>, p: LanePolicy): LaneGate {
  const action = b.action;
  if (typeof action !== "string" || !(LANE_ACTIONS as readonly string[]).includes(action)) {
    return { ok: false, status: 403, error: "lane_action_refused", why: `action ${typeof action === "string" ? action.slice(0, 32) : "?"}` };
  }
  const a = action as LaneAction;
  switch (a) {
    case "claim": {
      const asked = Math.floor(Number(b.n) || p.maxFiles);
      return { ok: true, action: a, body: { action: a, claim: b.claim, n: Math.max(1, Math.min(asked, p.maxFiles)), noLocal: true } };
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
        } else if (o.outcome === "rejected") {
          if (!p.reject) return { ok: false, status: 403, error: "lane_outcome_refused", why: "rejected (OMA_ACCEPT_LANE_REJECT off)" };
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

/** The part of a D1 binding used here. */
export type LaneRateDb = {
  prepare(sql: string): { bind(...v: unknown[]): { first<T = Record<string, unknown>>(): Promise<T | null>; run(): Promise<unknown> } };
};
export const LANE_RATE_TABLE = "CREATE TABLE IF NOT EXISTS sub_lane_rate (k TEXT PRIMARY KEY, w INTEGER NOT NULL, n INTEGER NOT NULL)";
const LANE_RATE_UPSERT = "INSERT INTO sub_lane_rate (k, w, n) VALUES (?1, ?2, 1) ON CONFLICT(k) DO UPDATE SET " +
  "n = CASE WHEN sub_lane_rate.w = excluded.w THEN sub_lane_rate.n + 1 ELSE 1 END, w = excluded.w RETURNING n, w";

/**
 * Counts one request of the lane key `name` (fixed windows of a minute, in D1: every isolate sees the same count):
 * null when allowed, else the seconds until the window ends. Fails CLOSED: a database error answers 30 (the lane waits
 * and retries; nothing is claimed or written meanwhile).
 */
export async function takeLaneRate(db: LaneRateDb, name: string, perMinute: number, now = Date.now()): Promise<number | null> {
  const w = now - (now % 60_000), k = `lane:${name}`;
  try {
    let row: { n: number } | null;
    try { row = await db.prepare(LANE_RATE_UPSERT).bind(k, w).first<{ n: number }>(); }
    catch (e) {
      if (!/no such table/i.test(String((e as Error)?.message ?? e))) throw e;
      await db.prepare(LANE_RATE_TABLE).bind().run();
      row = await db.prepare(LANE_RATE_UPSERT).bind(k, w).first<{ n: number }>();
    }
    if (!row) return 30;
    return Number(row.n) <= perMinute ? null : Math.max(1, Math.ceil((w + 60_000 - now) / 1000));
  } catch { return 30; }
}
