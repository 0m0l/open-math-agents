/**
 * The physics clock: GitHub's own schedule started only about one physics-merge run in eight (21 Dec), so the Worker's
 * cron (worker/entry.ts scheduled, every minute) starts the two physics workflows itself, with workflow_dispatch on main:
 * physics-retrigger.yml at minutes 1, 11, 21, 31, 41 and 51, physics-merge.yml at minutes 6, 16, 26, 36, 46 and 56.
 * The workflows keep their own cron lines as a backup, and their concurrency groups keep at most one run waiting.
 *
 * Only while the Worker secret PHYSICS_DISPATCH_TOKEN is set (a fine-grained token of this one repository, Actions:
 * write only, with an expiry; created, stored and rotated by the owner, never in this file, a log or a message).
 * Unset: nothing at all. Each dispatch logs its HTTP status (event physics_dispatch; 204 is the good answer), never the
 * token or a header. A 4xx (expired or revoked token, a workflow file missing from main) also posts one line to the
 * Discord webhook in the Worker secret PHYSICS_DISPATCH_ALERT_WEBHOOK when it is set, at most once an hour (DESK_KV).
 * No other state, no cooldown.
 */

export const PHYSICS_REPO = "lefttosolve2/open-math-agents";
export const PHYSICS_CLOCK: Record<number, string> = { 1: "physics-retrigger.yml", 6: "physics-merge.yml" };
export const PHYSICS_ALERT_KV_KEY = "physics:dispatch-alert:v1";
const ALERT_EVERY_S = 3600;
const TIMEOUT_MS = 10_000;

/** The workflow to start at this scheduled time (UTC minute modulo 10), or null. */
export function physicsDispatchTarget(at: number): string | null {
  const d = new Date(at);
  if (!Number.isFinite(d.getTime())) return null;
  return PHYSICS_CLOCK[d.getUTCMinutes() % 10] ?? null;
}

type KV = { get(k: string): Promise<string | null>; put(k: string, v: string, o?: { expirationTtl?: number }): Promise<void> };
export type PhysicsClockEnv = { PHYSICS_DISPATCH_TOKEN?: unknown; PHYSICS_DISPATCH_ALERT_WEBHOOK?: unknown; DESK_KV?: KV };
export type PhysicsDispatch = { workflow: string; status: number; alerted: boolean } | null;
type Fetch = (url: string, init: RequestInit) => Promise<Response>;

export async function runPhysicsDispatch(env: PhysicsClockEnv | null | undefined, at: number, f: Fetch = fetch,
  log: (o: Record<string, unknown>) => void = (o) => console.log(o)): Promise<PhysicsDispatch> {
  const token = typeof env?.PHYSICS_DISPATCH_TOKEN === "string" ? env.PHYSICS_DISPATCH_TOKEN.trim() : "";
  const workflow = physicsDispatchTarget(at);
  if (!token || !workflow) return null;
  let status = 0;
  try {
    const res = await f(`https://api.github.com/repos/${PHYSICS_REPO}/actions/workflows/${workflow}/dispatches`, {
      method: "POST",
      headers: {
        Authorization: `Bearer ${token}`,
        Accept: "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "lefttosolve-physics-clock",
        "Content-Type": "application/json",
      },
      body: JSON.stringify({ ref: "main" }),
      signal: AbortSignal.timeout(TIMEOUT_MS),
    });
    status = res.status;
    await res.body?.cancel().catch(() => undefined);
  } catch {
    status = 0; // network error or timeout: logged as 0, the next slot tries again
  }
  log({ event: "physics_dispatch", workflow, status });
  let alerted = false;
  if (status >= 400 && status < 500) alerted = await alert(env, workflow, status, f);
  return { workflow, status, alerted };
}

async function alert(env: PhysicsClockEnv | null | undefined, workflow: string, status: number, f: Fetch): Promise<boolean> {
  const hook = typeof env?.PHYSICS_DISPATCH_ALERT_WEBHOOK === "string" ? env.PHYSICS_DISPATCH_ALERT_WEBHOOK.trim() : "";
  if (!/^https:\/\/(discord\.com|discordapp\.com)\/api\/webhooks\//.test(hook)) return false;
  const kv = env?.DESK_KV;
  try {
    if (kv && (await kv.get(PHYSICS_ALERT_KV_KEY))) return false;
  } catch {
    return false; // KV unreadable: no alert rather than one a minute
  }
  try {
    if (kv) await kv.put(PHYSICS_ALERT_KV_KEY, String(status), { expirationTtl: ALERT_EVERY_S });
    const why = status === 401 ? " (token expired or revoked?)" : status === 404 ? " (workflow not on main, or token without access?)" : "";
    const res = await f(hook, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({
        content: `Physics clock: dispatch of ${workflow} answered HTTP ${status}${why}. The Worker secret PHYSICS_DISPATCH_TOKEN may need a new token. Next alert in an hour at most.`,
        allowed_mentions: { parse: [] },
      }),
      signal: AbortSignal.timeout(TIMEOUT_MS),
    });
    await res.body?.cancel().catch(() => undefined);
    return res.ok;
  } catch {
    return false;
  }
}
