import "server-only";
import { REPO } from "@/lib/site";
import { batchToken } from "@/lib/creditbatch";

/**
 * Verifies a GitHub Actions OIDC token: proof that a request comes from this repository's trusted verdict workflow
 * on main (it never runs pull request code). With it the site takes the pull request data the workflow read with its
 * own token. /api/verdict has no anonymous fallback: without this token (or the maintainer secret) it records nothing
 * (lib/verdictcaller.ts).
 */
const ISS = "https://token.actions.githubusercontent.com";
export const OIDC_AUDIENCE = "lefttosolve.com";
// The repository is identified by its numeric id, which GitHub keeps when a repository is transferred or renamed (and
// which a new repository later created under the old name could never have): moving the repository to an organization
// does not break the merger's calls, and nobody can impersonate it by taking the old name.
const REPO_ID = "1471973920";
void REPO;
// The trusted workflows that merge and credit (none ever runs pull request code); batch-pr.yml credits each file of a
// [batch] pull request it merged (tools/batch_pr.sh).
export const WORKFLOW_FILES: readonly string[] = ["verdict.yml", "backlog.yml", "batch-pr.yml"];
// The PR ingester (tools/pr_ledger.py; it reads the pull request listing only, never pull request code). Accepted only
// where a caller names it in verifyWorkflowToken's allowed list: today the queue's pr_ledger_put alone
export const PR_INGEST_FILE = "pr-ingest.yml";
const KNOWN_FILES: readonly string[] = [...WORKFLOW_FILES, PR_INGEST_FILE];
const workflowIs = (c: Record<string, unknown>, files: readonly string[]) =>
  files.some((w) => c.workflow_ref === `${c.repository}/.github/workflows/${w}@refs/heads/main`);

const unb64u = (s: string) => Uint8Array.from(atob(s.replace(/-/g, "+").replace(/_/g, "/") + "===".slice((s.length + 3) % 4)), (c) => c.charCodeAt(0));
// GitHub's signing keys, by kid, as last fetched (a fetch replaces them all: a key GitHub dropped is dropped here too)
let keys = new Map<string, CryptoKey>();
let fetchedAt = 0;   // the last fetch that succeeded
let failedAt = 0;    // the last fetch that failed
const KEYS_TTL_MS = 3_600_000;   // fetched again after an hour (while GitHub answers; else the keys held stay in use)
const UNKNOWN_KID_MS = 10_000;   // an unknown kid fetches again at most this often after a fetch that succeeded
const FAIL_COOLDOWN_MS = 3_000;  // no fetch within this of a failed one (GitHub down: no fetch per request)
const FETCH_TIMEOUT_MS = 5_000;
const FLIGHT_MAX_MS = 10_000;    // a fetch under way older than this is not joined
const KEYS_MAX_STALE_MS = 86_400_000;   // keys past their hour stay in use while GitHub fails, never past a day: refused
// One fetch under way per isolate, shared. Before, the first request set fetchedAt and then awaited the fetch, so every
// request that came in meanwhile (a fresh isolate, several jobs at once) found no key and was refused (HTTP 401, a
// valid token included) for 60 s, and a failed fetch refused every token for 60 s. On Workers a promise belongs to the
// request that created it: once that request has ended, a joiner is rejected ("... request that has since ended") and
// the creator's handlers never run (lib/edgecache.ts joinFlight). So the flight is dropped by age too, every awaiter
// applies what it got, and a joiner whose flight died that way fetches itself.
type Flight = { p: Promise<Map<string, CryptoKey>>; at: number };
let flight: Flight | null = null;
const crossRequest = (e: unknown) => e instanceof Error && /request that has since ended|behalf of a different request|different request(?:'s| context)/i.test(e.message);

async function load(): Promise<Map<string, CryptoKey>> {
  const res = await fetch(`${ISS}/.well-known/jwks`, { cache: "no-store", signal: AbortSignal.timeout(FETCH_TIMEOUT_MS) });
  if (!res.ok) throw new Error(`jwks: HTTP ${res.status}`);
  const { keys: list } = (await res.json()) as { keys: (JsonWebKey & { kid: string })[] };
  const next = new Map<string, CryptoKey>();
  for (const k of Array.isArray(list) ? list : []) {
    // (an entry that is not an RS256 signing key, or that does not import, is skipped: never the whole set)
    if (k?.kty !== "RSA" || typeof k.kid !== "string" || typeof k.n !== "string" || typeof k.e !== "string") continue;
    if ((k.alg !== undefined && k.alg !== "RS256") || (k.use !== undefined && k.use !== "sig")) continue;
    try {
      next.set(k.kid, await crypto.subtle.importKey("jwk", { kty: "RSA", n: k.n, e: k.e, alg: "RS256", ext: true }, { name: "RSASSA-PKCS1-v1_5", hash: "SHA-256" }, false, ["verify"]));
    } catch { /* skipped */ }
  }
  if (!next.size) throw new Error("jwks: no RSA key");
  return next;
}
function start(): Flight {
  const f: Flight = { p: load(), at: Date.now() };   // (load is async: a throw of fetch itself is its rejection)
  flight = f;
  f.p.then(() => {}, () => {}).finally(() => { if (flight === f) flight = null; });
  return f;
}
// awaits f; true when it brought keys (applied), false when it failed (recorded); a cross-request death rethrown
async function settle(f: Flight): Promise<boolean> {
  try {
    const m = await f.p;
    if (f.at >= fetchedAt) { keys = m; fetchedAt = f.at; }
    return true;
  } catch (e) {
    if (flight === f) flight = null;   // (a dead or failed flight is never joined again)
    if (crossRequest(e)) throw e;
    failedAt = Math.max(failedAt, Date.now());
    return false;
  }
}

async function key(kid: string): Promise<CryptoKey | null> {
  const now = Date.now();
  const fresh = fetchedAt > 0 && now - fetchedAt < KEYS_TTL_MS;
  if (fresh && keys.has(kid)) return keys.get(kid)!;
  // an unknown kid (GitHub rotated its keys, or a forged one) right after a fetch that succeeded: refused, no fetch
  if (fresh && now - fetchedAt < UNKNOWN_KID_MS) return null;
  // the fetch under way (joined), or a new one; none within FAIL_COOLDOWN_MS of a failed one
  const flightOrStart = (): Flight | null => {
    const t = Date.now();
    if (flight && t - flight.at <= FLIGHT_MAX_MS) return flight;
    return t - failedAt < FAIL_COOLDOWN_MS ? null : start();
  };
  const f = flightOrStart();
  if (f) {
    try {
      await settle(f);
    } catch {
      // (the flight died with the request that started it: the first such joiner starts another, the others join it)
      const g = flightOrStart();
      if (g) { try { await settle(g); } catch { /* refused below */ } }
    }
  }
  return held(kid);
}
// a key held: within its hour, or past it while GitHub fails (the fetch above did not replace it), never past a day
function held(kid: string): CryptoKey | null {
  if (!keys.has(kid) || fetchedAt === 0 || Date.now() - fetchedAt >= KEYS_MAX_STALE_MS) return null;
  return keys.get(kid)!;
}

/**
 * The token's claims if it is a valid token, on main, of one of the workflows in `allowed` (default: the trusted
 * workflows that merge and credit, WORKFLOW_FILES, exactly as before); null otherwise. A caller widens it only for
 * itself (the queue's pr_ledger_put: [...WORKFLOW_FILES, PR_INGEST_FILE]); every other route keeps the default.
 */
export async function verifyWorkflowToken(jwt: unknown, allowed: readonly string[] = WORKFLOW_FILES): Promise<Record<string, unknown> | null> {
  if (typeof jwt !== "string" || jwt.length > 8000) return null;
  // (the signature and claims are verified once per token and request (batchToken); the workflow, per caller here)
  const c = await batchToken(jwt, () => verifyToken(jwt));
  return c && workflowIs(c, allowed) ? c : null;
}

async function verifyToken(jwt: string): Promise<Record<string, unknown> | null> {
  const parts = jwt.split(".");
  if (parts.length !== 3) return null;
  try {
    const header = JSON.parse(new TextDecoder().decode(unb64u(parts[0])));
    if (header.alg !== "RS256" || typeof header.kid !== "string") return null;
    const k = await key(header.kid);
    if (!k) return null;
    const ok = await crypto.subtle.verify("RSASSA-PKCS1-v1_5", k, unb64u(parts[2]), new TextEncoder().encode(`${parts[0]}.${parts[1]}`));
    if (!ok) return null;
    const c = JSON.parse(new TextDecoder().decode(unb64u(parts[1])));
    const now = Date.now() / 1000;
    const aud = Array.isArray(c.aud) ? c.aud : [c.aud];
    if (c.iss !== ISS || !aud.some((a: unknown) => a === OIDC_AUDIENCE) || !(c.exp > now) || (c.nbf && c.nbf > now + 60)) return null;
    if (String(c.repository_id) !== REPO_ID || c.ref !== "refs/heads/main" || typeof c.repository !== "string") return null;
    if (!workflowIs(c, KNOWN_FILES)) return null;   // (which of them a caller takes: verifyWorkflowToken)
    return c;
  } catch {
    return null;
  }
}
