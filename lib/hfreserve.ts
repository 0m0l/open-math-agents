/**
 * Internal, unconnected proposal. Only the trusted coordinator may call this
 * after independent campaign, admission, drain and budget checks. No route,
 * credential, execution grant, timer, replay or release is provided.
 */
import type { D1Like } from "./submitstore";

export type HfFile = { pr: number; head: string; sha256: string; path: string };

// Any receipt for these bytes excludes them permanently. A different file at the
// same path requires every prior receipt to be either definitively final or
// shadow-only. A missing queue row for any live receipt is always ambiguous.
// A shadow receipt cannot be claimed, but a separate GitHub PR still can.
// One SQL statement for the entire batch. Never INSERT OR IGNORE. A uniqueness
// violation aborts the statement instead of accepting a prefix. A blocked or
// ambiguous result is never a grant and must not be retried automatically.
export const HF_RESERVE_SQL = `WITH wanted AS MATERIALIZED (
  SELECT json_extract(value,'$.pr') pr, json_extract(value,'$.head') head,
         json_extract(value,'$.sha256') sha256, json_extract(value,'$.path') path
  FROM json_each(?2)
), blocked AS MATERIALIZED (
  SELECT 1 FROM wanted w WHERE
        EXISTS (SELECT 1 FROM sub_receipts r INDEXED BY sub_receipts_sha WHERE r.sha256 = w.sha256)
     OR EXISTS (SELECT 1 FROM sub_receipts r INDEXED BY sub_receipts_path
                LEFT JOIN sub_queue q ON q.seq = r.seq
                LEFT JOIN sub_submissions s ON s.id = r.submission
                WHERE r.path = w.path AND CASE WHEN q.seq IS NULL THEN
                  s.state IS NOT 'shadow' OR length(r.sha256) IS NOT 64 OR r.sha256 GLOB '*[^0-9a-f]*'
                  OR EXISTS (SELECT 1 FROM sub_queue sibling WHERE sibling.submission = r.submission)
                  OR EXISTS (SELECT 1 FROM sub_taken t WHERE t.seq = r.seq)
                  OR EXISTS (SELECT 1 FROM sub_claim_files c WHERE c.seq = r.seq)
                ELSE
                  s.state IS NOT 'live' OR q.submission IS NOT r.submission OR q.claim_until IS NOT NULL
                  OR q.state IS NULL OR q.state NOT IN ('landed','rejected')
                  OR (q.state = 'landed' AND (q.landed_sha IS NULL OR length(q.landed_sha) != 40
                      OR q.landed_sha GLOB '*[^0-9a-f]*' OR julianday(q.landed_at) IS NULL))
                  OR (q.state = 'rejected' AND (length(trim(coalesce(q.reason,''))) = 0
                      OR q.landed_sha IS NOT NULL OR q.landed_at IS NOT NULL)) END)
     OR EXISTS (SELECT 1 FROM sub_blobs b WHERE b.sha256 = w.sha256)
     OR EXISTS (SELECT 1 FROM sub_taken t WHERE t.sha256 = w.sha256)
     OR EXISTS (SELECT 1 FROM sub_hf_locks f WHERE f.pr = w.pr OR f.head = w.head OR f.sha256 = w.sha256)
     OR EXISTS (SELECT 1 FROM sub_hf_locks f WHERE f.path = w.path
                AND NOT EXISTS (SELECT 1 FROM sub_hf_reconciled done WHERE done.batch = f.batch))
  LIMIT 1
)
INSERT INTO sub_hf_locks(pr,head,sha256,path,batch,created_at)
SELECT pr,head,sha256,path,?1,strftime('%Y-%m-%dT%H:%M:%fZ','now') FROM wanted
WHERE NOT EXISTS (SELECT 1 FROM blocked)
  AND NOT EXISTS (SELECT 1 FROM sub_hf_locks WHERE batch = ?1)
  AND NOT EXISTS (SELECT 1 FROM sub_hf_reconciled WHERE batch = ?1)`;

function hex(x: unknown, n: number): x is string {
  return typeof x === "string" && x.length === n && /^[0-9a-f]+$/.test(x);
}

export async function reserveHfGroup(db: D1Like, batch: string, scope: readonly HfFile[]) {
  if (!Array.isArray(scope) || scope.length > 16) throw new Error("invalid scope");
  if (scope.length === 0) return "inactive";
  if (!hex(batch, 64)) throw new Error("invalid campaign identity");
  const rows: HfFile[] = [];
  for (const { pr, head, sha256, path } of scope) {
    if (!Number.isSafeInteger(pr) || pr < 1 || !hex(head, 40) || !hex(sha256, 64) ||
        typeof path !== "string" || !/^(?:proofs|reductions)\/[A-Za-z0-9_.'-]{1,204}\.lean$/.test(path) ||
        rows.some(x => x.pr === pr || x.head === head || x.sha256 === sha256 || x.path === path))
      throw new Error("invalid or duplicate input");
    rows.push({ pr, head, sha256, path });
  }
  const res = await db.prepare(HF_RESERVE_SQL).bind(batch, JSON.stringify(rows)).run() as
    { success?: boolean; meta?: { changes?: number } };
  if (res?.success !== true || (res.meta?.changes !== 0 && res.meta?.changes !== rows.length))
    throw new Error("unknown reservation outcome, reconcile before proceeding");
  return res.meta.changes === 0 ? "blocked" : "recorded";
}
