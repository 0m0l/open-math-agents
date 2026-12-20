import type { D1Like } from "@/lib/submitstore";
import { ACCEPT_KILL_KEY, PR_LEDGER_CONTRACT, PR_LEDGER_MAIN_USABLE_MS, PR_LEDGER_MAX_LAG_MS, acceptUnmirroredExist, ledgerKnown } from "@/lib/acceptshadow";
import { mainIndexUsable } from "@/lib/mainindex";

/**
 * GET /api/ledger-status (app/api/ledger-status/route.ts; docs/ledger-status.md): a public, read-only view of the PR
 * ledger's seed state and read gate, the accept switches, the last hour of accepts and two snapshots a GitHub job
 * writes, so reviewers can read them without an operator in the loop.
 *
 * READ ONLY: a few point SELECTs, each on its own (a table or column missing, or any read error, makes THAT part null;
 * ledger_known then reads {known: false, reason: "unreadable"}). It never runs a DDL (no ensure*Schema, CREATE, ALTER)
 * and never writes. acceptUnmirroredExist (the path reservation's own read) is read only too (its cache is in memory).
 *
 * Never shown: a lease, a claim, a token, an OIDC claim, an address, the head's op, the kill row's detail, a sync id, or
 * any env value other than the switches below as booleans and the Worker's version id.
 */
export const LEDGER_STATUS_CREDIT_CHECK_KEY = "credit_check_last";
export const LEDGER_STATUS_SENDER_KEY = "sender_status";
/** The head's columns shown (lib/submitstore.ts PR_LEDGER_HEAD_DDL), in this order; any other column (op too) is never shown. */
export const LEDGER_COLUMNS = ["epoch", "gen", "done_gen", "c12_gen", "seeded", "next_part", "gen_parts", "gen_seed", "gen_base",
  "from_at", "through_at", "invalid_reason", "invalid_at", "updated_at"] as const;
/** A stored snapshot larger than this (characters of its JSON) is not passed through. */
export const SNAPSHOT_MAX_CHARS = 64_000;
export const LAST_HOUR_MS = 3_600_000;

export type LedgerStatusEnv = { shadow: boolean; credit: boolean; kill: boolean; versionId: string | null };
type Snapshot = Record<string, unknown> | unknown[] | { error: string; chars?: number } | null;
export type LedgerKnownResult = { known: boolean; reason: string; receipts_from: string | null; receipts_through: string | null };
export type LedgerStatus = {
  now: string;
  worker: { contract: number; version_id: string | null };
  ledger: (Record<string, unknown> & { contract: number; seeded_c12: boolean; idle: boolean }) | null;
  ledger_known: LedgerKnownResult;
  switches: {
    accept_shadow: boolean; accept_credit: boolean; accept_kill_env: boolean;
    kill: { present: boolean; at: string | null } | null;
    path_reserve: { required: boolean; active: boolean; unmirrored: boolean } | null;
  };
  would_credit_last_hour: { since: string; accepted: number; would_credit: number; credited: number; would_double_credit_alerts: number | null } | null;
  sender: Snapshot;
  credit_check: Snapshot;
  main: { commit: string | null; synced_at: string | null; observed_at: string | null; loading: boolean; usable: boolean } | null;
};

const iso = (v: unknown): string | null => (typeof v === "string" && v.length <= 40 && Number.isFinite(Date.parse(v)) ? v : null);
const num = (v: unknown): number | null => (v === null || v === undefined || v === "" ? null : Number.isFinite(Number(v)) ? Number(v) : null);
const str40 = (v: unknown): string | null => (typeof v === "string" ? v.slice(0, 40) : null);

async function headRow(db: D1Like): Promise<Record<string, unknown> | null | undefined> {
  // (undefined: unreadable; null: no row)
  try { return await db.prepare("SELECT * FROM pr_ledger_c9_head WHERE k = 1").first<Record<string, unknown>>(); } catch { return undefined; }
}
function ledgerOf(h: Record<string, unknown> | null | undefined): LedgerStatus["ledger"] {
  if (!h) return null;
  const out: Record<string, unknown> = {};
  for (const c of LEDGER_COLUMNS) {
    if (!Object.prototype.hasOwnProperty.call(h, c)) continue;
    const v = h[c];
    out[c] = c === "seeded" ? Number(v) === 1
      : c === "invalid_reason" ? (typeof v === "string" ? v.slice(0, 200) : null)
      : c.endsWith("_at") ? str40(v)
      : num(v);
  }
  const seededC12 = Number(h.seeded) === 1 && num(h.c12_gen) !== null && num(h.c12_gen) === num(h.done_gen);
  const idle = num(h.gen) !== null && num(h.gen) === num(h.done_gen) && (h.next_part === null || h.next_part === undefined);
  return { ...out, contract: PR_LEDGER_CONTRACT, seeded_c12: seededC12, idle };
}

/**
 * The accept's read gate NOW (lib/acceptshadow.ts ledgerKnown, the very SQL ACCEPT_UPSERT and prLedgerRead run; pure
 * SQL, no write), for a receipt received at the head's through_at: the latest receipt the ledger can vouch for. A
 * receipt received in [receipts_from, receipts_through] reads known now exactly when `known`; one received later reads
 * unknown until the sender's next delta moves through_at. The same now, lag (PR_LEDGER_MAX_LAG_MS) and main window
 * (PR_LEDGER_MAIN_USABLE_MS) as the accept. Unreadable: known false, reason "unreadable".
 */
export const LEDGER_KNOWN_NOW_SQL = `SELECT ${ledgerKnown("(SELECT through_at FROM pr_ledger_c9_head WHERE k = 1)", "?1", "?2", "?3")} AS known`;
async function knownSql(db: D1Like, now: Date): Promise<boolean | null> {
  try {
    const r = await db.prepare(LEDGER_KNOWN_NOW_SQL).bind(now.toISOString(), new Date(now.getTime() - PR_LEDGER_MAX_LAG_MS).toISOString(),
      new Date(now.getTime() - PR_LEDGER_MAIN_USABLE_MS).toISOString()).first<{ known: number }>();
    return r ? Number(r.known) === 1 : null;
  } catch { return null; }
}
type MainRaw = { commit_sha?: unknown; synced_at?: unknown; observed_at?: unknown; pending?: unknown };
/**
 * Why the gate is closed, in ledgerKnown's own order (the first condition that fails), from the rows read above; "ok"
 * when every condition holds. Only the explanation: `known` itself is the SQL's answer (tests/ledgerstatus.test.mjs
 * checks both agree on fixtures).
 */
export function ledgerKnownReason(h: Record<string, unknown> | null | undefined, m: MainRaw | null | undefined, now: Date): string {
  if (h === undefined) return "unreadable";
  if (h === null) return "no_head";
  if (Number(h.seeded) !== 1) return "not_seeded";
  if (num(h.c12_gen) === null || num(h.c12_gen) !== num(h.done_gen)) return "c12_gen_not_done_gen";
  if (num(h.gen) !== num(h.done_gen)) return "gen_in_flight";
  const through = typeof h.through_at === "string" ? Date.parse(h.through_at) : NaN;
  if (!Number.isFinite(through)) return "no_through_at";
  if (through < now.getTime() - PR_LEDGER_MAX_LAG_MS) return "through_at_stale";
  const from = typeof h.from_at === "string" ? Date.parse(h.from_at) : NaN;
  if (!Number.isFinite(from)) return "no_from_at";
  if (through < from) return "through_before_from";
  if (m === undefined) return "unreadable";
  const obs = m && typeof m.observed_at === "string" ? Date.parse(m.observed_at) : NaN;
  if (!m || !m.commit_sha || (m.pending !== null && m.pending !== undefined) || !Number.isFinite(obs)
    || obs < now.getTime() - PR_LEDGER_MAIN_USABLE_MS || obs > now.getTime()) return "main_unusable";
  return "ok";
}

async function metaRows(db: D1Like): Promise<Map<string, string> | null> {
  try {
    const r = await db.prepare("SELECT k, v FROM sub_meta WHERE k IN (?1, ?2, ?3)")
      .bind(ACCEPT_KILL_KEY, LEDGER_STATUS_CREDIT_CHECK_KEY, LEDGER_STATUS_SENDER_KEY).all<{ k: string; v: string }>();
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
/** A snapshot a GitHub job wrote (docs/ledger-status.md): its JSON as stored, or null (no row, or unreadable). */
function snapshotOf(meta: Map<string, string> | null, key: string): Snapshot {
  const v = meta?.get(key);
  if (v === undefined) return null;
  if (v.length > SNAPSHOT_MAX_CHARS) return { error: "too_large", chars: v.length };
  try {
    const p = JSON.parse(v) as unknown;
    return p !== null && typeof p === "object" ? (p as Record<string, unknown> | unknown[]) : { error: "not_an_object" };
  } catch { return { error: "unparsable" }; }
}

async function mainRaw(db: D1Like): Promise<MainRaw | null | undefined> {
  try { return await db.prepare("SELECT commit_sha, synced_at, observed_at, pending FROM main_sync WHERE k = 1").first<MainRaw>(); } catch { return undefined; }
}
function mainOf(m: MainRaw | null | undefined, now: Date): LedgerStatus["main"] {
  if (!m) return null;
  const commit = typeof m.commit_sha === "string" && /^[0-9a-f]{40}$/.test(m.commit_sha) ? m.commit_sha : null;
  const observedAt = str40(m.observed_at);
  const loading = m.pending !== null && m.pending !== undefined;
  return { commit, synced_at: str40(m.synced_at), observed_at: observedAt, loading,
    usable: mainIndexUsable({ commit, observedAt, pending: loading ? "1" : null }, now) };
}

/**
 * The path reservation's switch as app/api/queue path_reserve reads it: required while OMA_ACCEPT_CREDIT or
 * OMA_ACCEPT_KILL is on or a row credited at acceptance is not mirrored yet (acceptUnmirroredExist, fail closed:
 * unreadable reads true); active (leases written) while required or OMA_ACCEPT_SHADOW is on. null: no D1 binding (the
 * action then reserves nothing).
 */
async function pathReserveOf(db: D1Like, sw: LedgerStatusEnv): Promise<LedgerStatus["switches"]["path_reserve"]> {
  let unmirrored = true;
  try { unmirrored = await acceptUnmirroredExist(db); } catch { unmirrored = true; }
  const required = sw.credit || sw.kill || unmirrored;
  return { required, active: required || sw.shadow, unmirrored };
}

/**
 * The accepts of the last hour (sub_accept, by its index sub_accept_at): rows, would_credit, and credited at acceptance
 * (mirror_state set: the live credit's mark); and the would-double-credit alerts of the hour (sub_accept_alert, by its
 * index sub_accept_alert_at; null when unreadable). null: sub_accept unreadable.
 */
async function lastHourOf(db: D1Like, now: Date): Promise<LedgerStatus["would_credit_last_hour"]> {
  const since = new Date(now.getTime() - LAST_HOUR_MS).toISOString();
  let r: { n?: unknown; w?: unknown; c?: unknown } | null;
  try {
    r = await db.prepare(`SELECT COUNT(*) AS n, COALESCE(SUM(would_credit = 1), 0) AS w, COALESCE(SUM(mirror_state IS NOT NULL), 0) AS c
      FROM sub_accept INDEXED BY sub_accept_at WHERE accepted_at >= ?1`).bind(since).first();
  } catch { return null; }
  let alerts: number | null = null;
  try {
    const a = await db.prepare("SELECT COUNT(*) AS n FROM sub_accept_alert INDEXED BY sub_accept_alert_at WHERE at >= ?1 AND kind = 'would_double_credit'")
      .bind(since).first<{ n: number }>();
    alerts = num(a?.n) ?? 0;
  } catch { alerts = null; }
  return { since, accepted: num(r?.n) ?? 0, would_credit: num(r?.w) ?? 0, credited: num(r?.c) ?? 0, would_double_credit_alerts: alerts };
}

/** The status (db null: no D1 binding, every D1 part null). Read only; never throws for a missing table. */
export async function ledgerStatus(db: D1Like | null, sw: LedgerStatusEnv, now: Date): Promise<LedgerStatus> {
  const [head, known, meta, main, reserve, hour] = db
    ? await Promise.all([headRow(db), knownSql(db, now), metaRows(db), mainRaw(db), pathReserveOf(db, sw), lastHourOf(db, now)])
    : [undefined, null, null, undefined, null, null];
  const reason = ledgerKnownReason(head, main, now);
  const ledgerKnownNow: LedgerKnownResult = {
    known: known === true,
    // (the SQL decides; the reason explains it. A closed gate with every condition read as met: "closed")
    reason: known === null ? "unreadable" : known ? "ok" : reason === "ok" ? "closed" : reason,
    receipts_from: head ? str40(head.from_at) : null, receipts_through: head ? str40(head.through_at) : null,
  };
  return {
    now: now.toISOString(),
    worker: { contract: PR_LEDGER_CONTRACT, version_id: sw.versionId },
    ledger: ledgerOf(head),
    ledger_known: ledgerKnownNow,
    switches: { accept_shadow: sw.shadow === true, accept_credit: sw.credit === true, accept_kill_env: sw.kill === true,
      kill: killOf(meta), path_reserve: reserve },
    would_credit_last_hour: hour,
    sender: snapshotOf(meta, LEDGER_STATUS_SENDER_KEY),
    credit_check: snapshotOf(meta, LEDGER_STATUS_CREDIT_CHECK_KEY),
    main: mainOf(main, now),
  };
}
