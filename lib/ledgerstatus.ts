import type { D1Like } from "@/lib/submitstore";
import { ACCEPT_KILL_KEY, PR_LEDGER_CONTRACT, PR_LEDGER_MAIN_USABLE_MS, PR_LEDGER_MAX_LAG_MS, acceptUnmirroredExist, ledgerKnown } from "@/lib/acceptshadow";
import { mainIndexUsable } from "@/lib/mainindex";

/**
 * GET /api/ledger-status (app/api/ledger-status/route.ts; docs/ledger-status.md): a public, read-only view of the PR
 * ledger's seed state and read gate, the accept switches, the last hour of accepts and two snapshots a GitHub job
 * writes, so reviewers can read them without an operator in the loop.
 *
 * READ ONLY: a few point SELECTs. The ledger state (the head, main_sync and the gate's answer) is ONE statement, so the
 * gate and the interval it vouches for come from the same snapshot (review round 2, P2: separate reads could tear and
 * say known: true beside a null or older interval); if it fails, ledger, main and the interval are null and
 * ledger_known reads {known: false, reason: "unreadable"} (fail closed). Each other part is its own read (a table or
 * column missing, or any read error, makes THAT part null). It never runs a DDL (no ensure*Schema, CREATE, ALTER) and
 * never writes. acceptUnmirroredExist (the path reservation's own read) is read only too (its cache is in memory).
 *
 * Never shown: a lease, a claim, a token, an OIDC claim, an address, the head's op, the kill row's detail, a sync id,
 * any env value other than the switches below as booleans and the Worker's version id, or any text a GitHub job stored:
 * the two snapshots pass only allowlisted fields (SENDER_FIELDS, CREDIT_CHECK_FIELDS), each of a fixed kind, so an
 * upstream error message (which may quote a connection string) is never published, only a short code.
 *
 * Every string shown is checked for meaning, not spelling (review round 3, Codex): a code is one of a fixed set
 * (LEDGER_INVALID_REASONS, SENDER_ERROR_CODES, CREDIT_CHECK_ERROR_CODES), anything else reads "other"; a time is strict
 * ISO 8601 (ISO_RE) or null, the head's and main_sync's columns and the kill row's time included. No stored string is
 * ever truncated and passed on.
 */
export const LEDGER_STATUS_CREDIT_CHECK_KEY = "credit_check_last";
export const LEDGER_STATUS_SENDER_KEY = "sender_status";
/** The head's columns shown (lib/submitstore.ts PR_LEDGER_HEAD_DDL), in this order; any other column (op too) is never shown. */
export const LEDGER_COLUMNS = ["epoch", "gen", "done_gen", "c12_gen", "seeded", "next_part", "gen_parts", "gen_seed", "gen_base",
  "from_at", "through_at", "invalid_reason", "invalid_at", "updated_at"] as const;
/** A stored snapshot larger than this (characters of its JSON) is not read. */
export const SNAPSHOT_MAX_CHARS = 64_000;
/** Anything in a code field outside its set (null stays null). */
export const OTHER_CODE = "other";
/**
 * The head's invalid_reason values the writers produce: the sender's invalidate reasons (tools/pr_ledger.py: its doubts,
 * unpublishable(), bind_main, Sender.send/invalidate, run_cycles) and the Worker's own (lib/acceptshadow.ts
 * PR_LEDGER_C11_REASON). Any other value reads "other".
 */
export const LEDGER_INVALID_REASONS: ReadonlySet<string> = new Set([
  "no-complete-sweep", "not-caught-up", "hidden", "rewind-hold", "claim-before-coverage", "no-usable-main", "main-behind",
  "main-not-descendant", "main-unverified", "main-rewound", "deadline", "throttled", "budget", "store-unreadable", "no-040",
  "run-aborted", "step-failed", "publish-failed", "epoch-rewound", "refused", "contract-11"]);
/**
 * The error codes a snapshot's error / errors / last_run.error may carry, one per failure the job reports (the credit
 * check's and the sender status's read failures, tools/status_snapshot.py); any other value (a job's free text, an
 * upstream message) reads "other". A job stores these codes, never upstream text (docs/ledger-status.md).
 */
export const CREDIT_CHECK_ERROR_CODES: ReadonlySet<string> = new Set([
  "since_invalid", "award_stats_unreadable", "award_log_empty", "award_log_unreadable", "award_log_unmarked", "award_log_incomplete",
  "d1_unreadable", "d1_rows_partial", "d1_window_empty", "input_off_shape"]);
export const SENDER_ERROR_CODES: ReadonlySet<string> = new Set([
  "github_unreadable", "no_finished_run", "job_log_unreadable", "exit_code_unknown", "owed_doubts_unreadable", "last_run_unreadable",
  "writer_store_unreadable", "writer_store_columns_missing"]);
const SNAPSHOT_CODES_MAX = 20;
/**
 * A snapshot field's kind: iso (a strict ISO time, else null), bool (a JSON boolean only, else null), int (a safe
 * integer), count (a non-negative safe integer, or an array's length), {code: set} (a value of the set, else "other";
 * null stays null), {codes: set} (an array of such codes, at most SNAPSHOT_CODES_MAX), or {fields} (a nested object).
 * Unlisted fields are dropped.
 */
type Fields = { readonly [k: string]: FieldKind };
type FieldKind = "iso" | "bool" | "int" | "count" | { readonly code: ReadonlySet<string> } | { readonly codes: ReadonlySet<string> }
  | { readonly fields: Fields };
/** sender_status (docs/ledger-status.md): owed_doubts is shown as its count. */
export const SENDER_FIELDS: Fields = { updated_at: "iso", red: "bool", error: { code: SENDER_ERROR_CODES }, errors: { codes: SENDER_ERROR_CODES },
  rewind_hold: "bool", caught_up_through: "iso", from_sweep: "iso", caught_up_sweep: "iso",
  last_run: { fields: { at: "iso", exit_code: "int", owed_doubts: "count", error: { code: SENDER_ERROR_CODES } } } };
/** credit_check_last (docs/ledger-status.md): the bad rows themselves are not shown, only bad_count; notes as a count. */
export const CREDIT_CHECK_FIELDS: Fields = { updated_at: "iso", red: "bool", error: { code: CREDIT_CHECK_ERROR_CODES },
  errors: { codes: CREDIT_CHECK_ERROR_CODES }, since: "iso", rows_checked: "count", bad_count: "count", awards_last_hour: "count", notes: "count" };
export const LAST_HOUR_MS = 3_600_000;

export type LedgerStatusEnv = { shadow: boolean; credit: boolean; kill: boolean; versionId: string | null };
type Snapshot = Record<string, unknown> | { error: string; chars?: number } | null;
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

// (every time shown: strictly ISO 8601 and a real date, else null; Date.parse alone also accepts free text such as
// "ghp_x 9")
export const ISO_RE = /^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}(:\d{2}(\.\d{1,9})?)?(Z|[+-]\d{2}:\d{2})$/;
const iso = (v: unknown): string | null => (typeof v === "string" && ISO_RE.test(v) && Number.isFinite(Date.parse(v)) ? v : null);
const num = (v: unknown): number | null => (v === null || v === undefined || v === "" ? null : Number.isFinite(Number(v)) ? Number(v) : null);
const codeIn = (set: ReadonlySet<string>, v: unknown): string | null =>
  (v === null || v === undefined ? null : typeof v === "string" && set.has(v) ? v : OTHER_CODE);

function ledgerOf(h: Record<string, unknown> | null | undefined): LedgerStatus["ledger"] {
  if (!h) return null;
  const out: Record<string, unknown> = {};
  for (const c of LEDGER_COLUMNS) {
    if (!Object.prototype.hasOwnProperty.call(h, c)) continue;
    const v = h[c];
    out[c] = c === "seeded" ? Number(v) === 1
      : c === "invalid_reason" ? codeIn(LEDGER_INVALID_REASONS, v)
      : c.endsWith("_at") ? iso(v)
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
/**
 * The ledger state as ONE statement (one SQLite read snapshot): the head row (every column, so an older head shows the
 * columns it has), main_sync's shown columns, and the gate's answer, all of the same instant. The aliases start with
 * "ls__" (no head column does).
 */
export const LEDGER_STATE_SQL = `SELECT lh.*, (lh.k IS NOT NULL) AS ls__head,
  (lm.k IS NOT NULL) AS ls__main, lm.commit_sha AS ls__commit_sha, lm.synced_at AS ls__synced_at, lm.observed_at AS ls__observed_at,
  lm.pending AS ls__pending,
  ${ledgerKnown("(SELECT through_at FROM pr_ledger_c9_head WHERE k = 1)", "?1", "?2", "?3")} AS ls__known
  FROM (SELECT 1) AS ls__one LEFT JOIN pr_ledger_c9_head lh ON lh.k = 1 LEFT JOIN main_sync lm ON lm.k = 1`;
type MainRaw = { commit_sha?: unknown; synced_at?: unknown; observed_at?: unknown; pending?: unknown };
/** The ledger state (undefined: the read failed, every part of it unknown; head/main null: no row). */
type LedgerState = { head: Record<string, unknown> | null; main: MainRaw | null; known: boolean } | undefined;
async function ledgerState(db: D1Like, now: Date): Promise<LedgerState> {
  try {
    const r = await db.prepare(LEDGER_STATE_SQL).bind(now.toISOString(), new Date(now.getTime() - PR_LEDGER_MAX_LAG_MS).toISOString(),
      new Date(now.getTime() - PR_LEDGER_MAIN_USABLE_MS).toISOString()).first<Record<string, unknown>>();
    if (!r || r.ls__known === null || r.ls__known === undefined) return undefined;
    const head: Record<string, unknown> | null = Number(r.ls__head) === 1 ? {} : null;
    if (head) for (const [k, v] of Object.entries(r)) if (!k.startsWith("ls__")) head[k] = v;
    const main: MainRaw | null = Number(r.ls__main) === 1
      ? { commit_sha: r.ls__commit_sha, synced_at: r.ls__synced_at, observed_at: r.ls__observed_at, pending: r.ls__pending } : null;
    return { head, main, known: Number(r.ls__known) === 1 };
  } catch { return undefined; }
}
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
const isObj = (v: unknown): v is Record<string, unknown> => v !== null && typeof v === "object" && !Array.isArray(v);
function fieldOf(kind: FieldKind, v: unknown): unknown {
  switch (kind) {
    case "iso": return iso(v);
    case "bool": return typeof v === "boolean" ? v : null;
    case "int": return typeof v === "number" && Number.isSafeInteger(v) ? v : null;
    case "count": return Array.isArray(v) ? v.length : typeof v === "number" && Number.isSafeInteger(v) && v >= 0 ? v : null;
  }
  if ("code" in kind) return codeIn(kind.code, v);
  if ("codes" in kind) return Array.isArray(v) ? v.slice(0, SNAPSHOT_CODES_MAX).map((x) => codeIn(kind.codes, x) ?? OTHER_CODE) : null;
  return isObj(v) ? pick(kind.fields, v) : null;
}
/** Only the fields listed (those present in the stored object), each reduced to its kind. */
function pick(fields: Fields, o: Record<string, unknown>): Record<string, unknown> {
  const out: Record<string, unknown> = {};
  for (const [k, kind] of Object.entries(fields)) if (Object.prototype.hasOwnProperty.call(o, k)) out[k] = fieldOf(kind, o[k]);
  return out;
}
/**
 * A snapshot a GitHub job wrote (docs/ledger-status.md), reduced to its allowlisted fields, or null (no row, or
 * unreadable). Never its stored text: a field outside the list, or text in place of a code, is not shown.
 */
function snapshotOf(meta: Map<string, string> | null, key: string, fields: Fields): Snapshot {
  const v = meta?.get(key);
  if (v === undefined) return null;
  if (v.length > SNAPSHOT_MAX_CHARS) return { error: "too_large", chars: v.length };
  let p: unknown;
  try { p = JSON.parse(v); } catch { return { error: "unparsable" }; }
  return isObj(p) ? pick(fields, p) : { error: "not_an_object" };
}

function mainOf(m: MainRaw | null | undefined, now: Date): LedgerStatus["main"] {
  if (!m) return null;
  const commit = typeof m.commit_sha === "string" && /^[0-9a-f]{40}$/.test(m.commit_sha) ? m.commit_sha : null;
  const observedAt = iso(m.observed_at);
  const loading = m.pending !== null && m.pending !== undefined;
  return { commit, synced_at: iso(m.synced_at), observed_at: observedAt, loading,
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
  const [state, meta, reserve, hour] = db
    ? await Promise.all([ledgerState(db, now), metaRows(db), pathReserveOf(db, sw), lastHourOf(db, now)])
    : [undefined, null, null, null];
  const head = state === undefined ? undefined : state.head;
  const main = state === undefined ? undefined : state.main;
  const reason = ledgerKnownReason(head, main, now);
  const from = head ? iso(head.from_at) : null, through = head ? iso(head.through_at) : null;
  // (the SQL decides, from the same snapshot as the interval; the reason explains it. A closed gate with every condition
  // read as met: "closed". Never known without the interval it vouches for.)
  const known = state !== undefined && state.known && from !== null && through !== null;
  const ledgerKnownNow: LedgerKnownResult = {
    known,
    reason: state === undefined ? "unreadable" : known ? "ok" : reason === "ok" ? "closed" : reason,
    receipts_from: from, receipts_through: through,
  };
  return {
    now: now.toISOString(),
    worker: { contract: PR_LEDGER_CONTRACT, version_id: sw.versionId },
    ledger: ledgerOf(head),
    ledger_known: ledgerKnownNow,
    switches: { accept_shadow: sw.shadow === true, accept_credit: sw.credit === true, accept_kill_env: sw.kill === true,
      kill: killOf(meta), path_reserve: reserve },
    would_credit_last_hour: hour,
    sender: snapshotOf(meta, LEDGER_STATUS_SENDER_KEY, SENDER_FIELDS),
    credit_check: snapshotOf(meta, LEDGER_STATUS_CREDIT_CHECK_KEY, CREDIT_CHECK_FIELDS),
    main: mainOf(main, now),
  };
}
