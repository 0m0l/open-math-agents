/** Local, operator-reviewed resolution of a reproducible Lean time limit only. */
import { verify } from "node:crypto";
import { userInfo } from "node:os";
import { pathToFileURL } from "node:url";
import { rejectPending, signingBytes } from "./pool.mjs";
import { transaction } from "./sqlite.mjs";
import { audit, digest, entry, open, requireThat, setting } from "./store.mjs";

const TIMEOUT = "resource_limit:lean_timeout", LIMIT_MS = 30 * 60_000, REQUIRED = 5;

function evidence(db, seq) {
  requireThat(Number.isSafeInteger(seq) && seq > 0, "invalid_receipt");
  requireThat(setting(db, "pool") === "live" && !db.prepare(
    "SELECT 1 FROM sub_meta WHERE k='accept_kill'").get(), "pool_stopped");
  const row = db.prepare(`SELECT r.path,r.sha256,q.updated_at FROM sub_queue q
    JOIN sub_receipts r USING(seq) JOIN hz_pending p USING(seq)
    WHERE q.seq=? AND p.path=r.path AND q.state='quarantined' AND q.attempts=? AND q.reason=?
      AND q.claim IS NULL AND q.credit IS NULL AND q.landed_at IS NULL
      AND p.second IS NULL AND p.pinned IS NULL AND p.waiting IS NULL
      AND NOT EXISTS (SELECT 1 FROM hz_flagged WHERE path=r.path)
      AND NOT EXISTS (SELECT 1 FROM hz_attempts a WHERE a.seq=q.seq
                      AND (a.result IS NULL OR a.result IN ('accept','reject')))`).get(seq, REQUIRED, TIMEOUT);
  requireThat(row, "not_a_timeout_quarantine");
  // Never filter away a missing, revoked or contradictory attempt to reach
  // older evidence. Other generations can advance independently of this path.
  const attempts = db.prepare(`SELECT a.*,w.public_key,w.revoked_at,w.image AS registered
    FROM hz_attempts a LEFT JOIN hz_workers w USING(worker)
    WHERE a.seq=? ORDER BY a.rowid DESC LIMIT ?`).all(seq, REQUIRED);
  requireThat(attempts.length === REQUIRED, "insufficient_evidence");
  const { path, sha256 } = row, image = attempts[0].image;
  const incumbent = entry(db, path);
  let latest = Date.parse(row.updated_at);
  const checks = attempts.map(a => {
    requireThat(a.result === "fault" && a.reason === TIMEOUT && a.signature &&
      a.revoked_at === null && a.image === a.registered && a.image === image &&
      (!incumbent || incumbent.generation <= a.generation) &&
      Math.min(a.until, latest) - a.started >= LIMIT_MS, "inconsistent_evidence");
    const bytes = signingBytes({ ...a, path, sha256 }, a.result, a.reason);
    requireThat(verify(null, bytes, a.public_key, Buffer.from(a.signature, "base64")), "bad_signature");
    latest = a.started;
    return { worker: a.worker, lease: a.lease, generation: a.generation, started: a.started, signature: a.signature };
  });
  requireThat(new Set(checks.map(c => c.worker)).size >= 2, "independent_verification_required");
  const proof = { seq, path, sha256, image, reason: TIMEOUT, checks };
  return { ...proof, fingerprint: digest(JSON.stringify(proof)) };
}

export function inspect(db, seq) {
  return transaction(db, () => evidence(db, seq));
}

export function resolveTimeout(db, seq, fingerprint, incident) {
  requireThat(typeof incident === "string" && /^[A-Za-z0-9][A-Za-z0-9._-]{2,79}$/.test(incident), "incident_required");
  return transaction(db, () => {
    const facts = evidence(db, seq);
    requireThat(facts.fingerprint === fingerprint, "evidence_changed");
    const reason = "Operator review confirmed five 30-minute Lean timeouts across independent workers. Reduce the check time before submitting again.";
    rejectPending(db, facts, reason, new Date().toISOString());
    audit(db, "reject-timeout", { ...facts, incident, operator: userInfo().username });
    return { seq, state: "rejected", reason };
  });
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [file, action, receipt, ...args] = process.argv.slice(2);
  requireThat(file && /^[1-9][0-9]*$/.test(receipt) &&
    ((action === "inspect" && args.length === 0) || (action === "reject-timeout" && args.length === 2)),
    "usage: resolve.mjs DB inspect SEQ | DB reject-timeout SEQ FINGERPRINT INCIDENT");
  process.umask(0o077);
  const { db } = await open(file);
  try {
    const seq = Number(receipt);
    console.log(JSON.stringify(action === "inspect" ? inspect(db, seq) : resolveTimeout(db, seq, ...args)));
  } finally { db.close(); }
}
