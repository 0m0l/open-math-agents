import type { D1Like } from "@/lib/submitstore";
import { ACCEPT_KILL_KEY, PR_LEDGER_CONTRACT } from "@/lib/acceptshadow";
import { mainIndexUsable } from "@/lib/mainindex";

/**
 * GET /api/ledger-status (app/api/ledger-status/route.ts): a public, read-only view of the PR ledger's seed state, the
 * accept switches and the latest stored credit check, so reviewers can read them without an operator in the loop.
 *
 * READ ONLY: three point SELECTs (pr_ledger_c9_head k = 1, sub_meta by two keys, main_sync k = 1), each on its own: a
 * table (or column) missing reads null for that part only. It never runs a DDL (no ensure*Schema, no CREATE, no ALTER)
 * and never writes.
 *
 * What it shows, and nothing else (never a lease, a claim, a token, an OIDC claim, an address or any other env value):
 *  - ledger: the head's own columns from LEDGER_COLUMNS that exist (their names as the columns; seeded as a boolean),
 *    the contract (PR_LEDGER_CONTRACT) and two derived facts: seeded_c12 (lib/acceptshadow.ts ledgerSeededC12: seeded,
 *    c12_gen set and = done_gen) and idle (gen = done_gen, no part in flight). null: no head row or no table.
 *  - switches: OMA_ACCEPT_SHADOW / OMA_ACCEPT_CREDIT as the route's Worker sees them (booleans), and the D1 kill row
 *    (sub_meta 'accept_kill'): present, and its time (the record's "at"; never its detail). kill null: unreadable.
 *  - credit_check: sub_meta 'credit_check_last' (written by another job, not here): its JSON value passed through, with
 *    updated_at taken from the value's own "updated_at" (else "at"; sub_meta has no time column). null: no row.
 *  - main: the site's index of main (main_sync k = 1): commit, synced_at, observed_at, loading (a sync in progress;
 *    never its id) and usable (lib/mainindex.ts mainIndexUsable, 30 min). null: no index.
 */
export const LEDGER_STATUS_CREDIT_CHECK_KEY = "credit_check_last";
/** The head's columns shown (lib/submitstore.ts PR_LEDGER_HEAD_DDL), in this order; any other column is never shown. */
export const LEDGER_COLUMNS = ["epoch", "gen", "done_gen", "c12_gen", "seeded", "next_part", "gen_parts", "gen_seed", "gen_base",
  "from_at", "through_at", "op", "invalid_reason", "invalid_at", "updated_at"] as const;
/** A stored credit check larger than this (characters of its JSON) is not passed through. */
export const CREDIT_CHECK_MAX_CHARS = 64_000;

export type LedgerStatusSwitches = { shadow: boolean; credit: boolean };
export type LedgerStatus = {
  now: string;
  ledger: (Record<string, unknown> & { contract: number; seeded_c12: boolean; idle: boolean }) | null;
  switches: { accept_shadow: boolean; accept_credit: boolean; kill: { present: boolean; at: string | null } | null };
  credit_check: { updated_at: string | null; value: unknown } | null;
  main: { commit: string | null; synced_at: string | null; observed_at: string | null; loading: boolean; usable: boolean } | null;
};

const iso = (v: unknown): string | null => (typeof v === "string" && v.length <= 40 && Number.isFinite(Date.parse(v)) ? v : null);
const num = (v: unknown): number | null => (v === null || v === undefined || v === "" ? null : Number.isFinite(Number(v)) ? Number(v) : null);

async function headRow(db: D1Like): Promise<LedgerStatus["ledger"]> {
  let h: Record<string, unknown> | null;
  try { h = await db.prepare("SELECT * FROM pr_ledger_c9_head WHERE k = 1").first<Record<string, unknown>>(); } catch { return null; }
  if (!h) return null;
  const out: Record<string, unknown> = {};
  for (const c of LEDGER_COLUMNS) {
    if (!Object.prototype.hasOwnProperty.call(h, c)) continue;
    const v = h[c];
    out[c] = c === "seeded" ? Number(v) === 1
      : c === "op" || c === "invalid_reason" ? (typeof v === "string" ? v.slice(0, 200) : null)
      : c.endsWith("_at") ? (typeof v === "string" ? v.slice(0, 40) : null)
      : num(v);
  }
  const seededC12 = Number(h.seeded) === 1 && num(h.c12_gen) !== null && num(h.c12_gen) === num(h.done_gen);
  const idle = num(h.gen) !== null && num(h.gen) === num(h.done_gen) && (h.next_part === null || h.next_part === undefined);
  return { ...out, contract: PR_LEDGER_CONTRACT, seeded_c12: seededC12, idle };
}

async function metaRows(db: D1Like): Promise<Map<string, string> | null> {
  try {
    const r = await db.prepare("SELECT k, v FROM sub_meta WHERE k IN (?1, ?2)").bind(ACCEPT_KILL_KEY, LEDGER_STATUS_CREDIT_CHECK_KEY)
      .all<{ k: string; v: string }>();
    return new Map((r.results ?? []).map((x) => [String(x.k), String(x.v)]));
  } catch { return null; }
}

function killOf(meta: Map<string, string> | null): LedgerStatus["switches"]["kill"] {
  if (!meta) return null;
  const v = meta.get(ACCEPT_KILL_KEY);
  if (v === undefined) return { present: false, at: null };
  let at: string | null = null;
  try { const p = JSON.parse(v) as unknown; if (p && typeof p === "object") at = iso((p as { at?: unknown }).at); } catch { /* not JSON: present, no time */ }
  return { present: true, at };
}

function creditCheckOf(meta: Map<string, string> | null): LedgerStatus["credit_check"] {
  const v = meta?.get(LEDGER_STATUS_CREDIT_CHECK_KEY);
  if (v === undefined) return null;
  if (v.length > CREDIT_CHECK_MAX_CHARS) return { updated_at: null, value: { error: "too_large", chars: v.length } };
  let p: unknown;
  try { p = JSON.parse(v); } catch { return { updated_at: null, value: { error: "unparsable" } }; }
  const o = p && typeof p === "object" && !Array.isArray(p) ? (p as Record<string, unknown>) : null;
  return { updated_at: o ? iso(o.updated_at) ?? iso(o.at) : null, value: p };
}

async function mainRow(db: D1Like, now: Date): Promise<LedgerStatus["main"]> {
  let m: { commit_sha?: unknown; synced_at?: unknown; observed_at?: unknown; pending?: unknown } | null;
  try { m = await db.prepare("SELECT commit_sha, synced_at, observed_at, pending FROM main_sync WHERE k = 1").first(); } catch { return null; }
  if (!m) return null;
  const commit = typeof m.commit_sha === "string" && /^[0-9a-f]{40}$/.test(m.commit_sha) ? m.commit_sha : null;
  const observedAt = typeof m.observed_at === "string" ? m.observed_at.slice(0, 40) : null;
  const loading = m.pending !== null && m.pending !== undefined;
  return { commit, synced_at: typeof m.synced_at === "string" ? m.synced_at.slice(0, 40) : null, observed_at: observedAt, loading,
    usable: mainIndexUsable({ commit, observedAt, pending: loading ? "1" : null }, now) };
}

/** The status (db null: no D1 binding, every D1 part null). Read only; never throws for a missing table. */
export async function ledgerStatus(db: D1Like | null, sw: LedgerStatusSwitches, now: Date): Promise<LedgerStatus> {
  const [ledger, meta, main] = db ? await Promise.all([headRow(db), metaRows(db), mainRow(db, now)]) : [null, null, null];
  return {
    now: now.toISOString(),
    ledger,
    switches: { accept_shadow: sw.shadow === true, accept_credit: sw.credit === true, kill: killOf(meta) },
    credit_check: creditCheckOf(meta),
    main,
  };
}
