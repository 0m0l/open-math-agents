/** Drain the durable outbox. The receiver keys every write by /r/<seq>#<path>,
 * so a timeout after commit or a crash before acknowledgment can safely retry. */
import { DatabaseSync } from "node:sqlite";
import { pathToFileURL } from "node:url";
import { projectionMac } from "../../lib/creditprojection.ts";
import { REDUCTION_FILE_RE } from "../../lib/steps.ts";
import { entry } from "./store.mjs";
import { transaction } from "./sqlite.mjs";

export async function drainCredits(db, { url, key, limit = 100, fetcher = fetch, now = Date.now, onFailure }) {
  const target = new URL(url);
  if (target.protocol !== "https:" || target.username || target.password || target.search || target.hash ||
      target.pathname !== "/api/verdict") throw Error("expected HTTPS OMA_PROJECTION_URL ending in /api/verdict");
  if (!/^[0-9a-f]{64}$/.test(key ?? "")) throw Error("invalid OMA_PROJECTION_KEY");
  const take = db.prepare(`UPDATE hz_credit SET attempts=attempts+1, due=?+90000
    WHERE seq=(SELECT seq FROM hz_credit WHERE delivered_at IS NULL AND due<=? ORDER BY due,seq LIMIT 1)
    RETURNING seq, attempts`);
  const item = db.prepare(`SELECT c.seq,c.user_id AS userId,c.status,c.filed_at AS filedAt,c.created_at AS landedAt,
      r.handle,r.path,r.received_at AS receivedAt,r.git_blob AS gitBlob,r.sha256,r.submission,
      r.prev_hash AS prevHash,r.entry_hash AS entryHash,r.sig_digest AS sigDigest,
      s.agent,s.model,b.content,q.state,a.generation
    FROM hz_credit c JOIN sub_receipts r ON r.seq=c.seq JOIN sub_queue q ON q.seq=c.seq
    JOIN hz_accounts u ON u.user_id=c.user_id AND u.handle=r.handle
    JOIN sub_submissions s ON s.id=r.submission AND s.handle=r.handle JOIN sub_blobs b ON b.sha256=r.sha256
    JOIN hz_catalogue a ON a.seq=c.seq AND a.path=r.path AND a.sha256=r.sha256
    WHERE c.seq=? AND q.state='accepted' AND q.credit='owed'`);
  const retry = db.prepare("UPDATE hz_credit SET due=? WHERE seq=? AND attempts=? AND delivered_at IS NULL");
  const finish = db.prepare("UPDATE hz_credit SET delivered_at=? WHERE seq=? AND attempts=? AND delivered_at IS NULL");
  const mark = db.prepare("UPDATE sub_queue SET credit='ok' WHERE seq=? AND state='accepted' AND credit='owed'");
  const counts = { delivered: 0, pending: 0 };
  async function deliver() {
    // One short UPDATE reserves one delivery. No locks span network calls.
    const at = now(), job = take.get(at, at);
    if (!job) return false;
    const { seq, attempts } = job;
    const row = item.get(seq);
    let status = null;
    try {
      if (!row) throw Error("incomplete credit");
      const targetId = /^proofs\/(.+)\.lean$/.exec(row.path)?.[1] ?? REDUCTION_FILE_RE.exec(row.path)?.[1];
      row.statementSha = targetId ? entry(db, `statements/${targetId}.lean`, row.generation)?.sha256 ?? null : null;
      const body = JSON.stringify(row), stamp = String(now());
      const response = await fetcher(target.href, {
        method: "POST", redirect: "error", signal: AbortSignal.timeout(30_000),
        headers: { "content-type": "application/json", "x-lts-credit": stamp + "." + projectionMac(key, stamp, body) },
        body,
      });
      status = response.status;
      if (!response.ok || (await response.json()).ok !== true) throw Error("credit not acknowledged");
    } catch {
      // Retry refusals too. A reduction can still be awaiting registration.
      const delay = Math.min(900_000, 5000 * 2 ** Math.min(attempts - 1, 8));
      retry.run(now() + delay + Math.floor(Math.random() * 1000), seq, attempts);
      counts.pending++;
      onFailure?.({ seq, attempts, status, missing: !row });
      return true;
    }
    transaction(db, () => {
      if (finish.run(new Date(now()).toISOString(), seq, attempts).changes) {
        if (!mark.run(seq).changes) throw Error("missing credit state");
        counts.delivered++;
      }
    });
    return true;
  }
  // Bound memory use for large proof bodies and allow independent receipts to
  // make progress while a slow database call waits. Child steps may retry.
  let remaining = limit;
  await Promise.all(Array.from({ length: 4 }, async () => {
    while (remaining-- > 0 && await deliver()) {}
  }));
  return counts;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (!process.argv[2]) throw Error("pass the Hetzner submission database path");
  const db = new DatabaseSync(process.argv[2]);
  try {
    db.exec("PRAGMA busy_timeout=5000; PRAGMA synchronous=FULL");
    const result = await drainCredits(db, {
      url: process.env.OMA_PROJECTION_URL, key: process.env.OMA_PROJECTION_KEY,
      onFailure: detail => console.error(JSON.stringify(detail)),
    });
    console.log(JSON.stringify(result));
    if (result.pending) process.exitCode = 1;
  } finally { db.close(); }
}
