import { createPublicKey, randomInt, verify } from "node:crypto";
import { PATH_RE } from "../../lib/submitcore.ts";
import { audit, digest, entry, generation, random, requireThat, set, setting } from "./store.mjs";
import { transaction } from "./sqlite.mjs";

const LEASE = 600_000, MAX_RUN = 4_500_000;
export function register(db, { worker, tokenHash, publicKey, image, slots }) {
  requireThat(typeof worker === "string" && /^[a-zA-Z0-9._-]{1,64}$/.test(worker) &&
    /^[a-f0-9]{64}$/.test(tokenHash) && /^sha256:[a-f0-9]{64}$/.test(image) &&
    Number.isInteger(slots) && slots >= 1 && slots <= 128);
  const key = createPublicKey(publicKey);
  requireThat(key.asymmetricKeyType === "ed25519", "expected_ed25519");
  db.prepare("INSERT INTO hz_workers VALUES (?,?,?,?,?,NULL)").run(worker, tokenHash,
    key.export({ type: "spki", format: "pem" }), image, slots);
  audit(db, "worker", { worker, image, slots });
}

export function authenticate(db, header) {
  const match = /^Bearer ([A-Za-z0-9+/_.=-]{32,256})$/.exec(header ?? "");
  const worker = match && db.prepare("SELECT * FROM hz_workers WHERE token_hash=? AND revoked_at IS NULL")
    .get(digest(match[1]));
  requireThat(worker, "unauthorized", 401);
  return worker;
}

function retry(db, seq, now, reason, fault) {
  const attempts = db.prepare("SELECT attempts FROM sub_queue WHERE seq=?").get(seq).attempts + Number(fault);
  const quarantine = attempts >= 5;
  db.prepare(`UPDATE sub_queue SET state=?,attempts=?,claim=NULL,claim_until=NULL,reason=?,updated_at=?
              WHERE seq=?`).run(quarantine ? "quarantined" : "queued", attempts, reason, new Date(now).toISOString(), seq);
  db.prepare("UPDATE hz_pending SET waiting=NULL,ready=? WHERE seq=?")
    .run(quarantine ? Number.MAX_SAFE_INTEGER : now + (fault ? 15_000 * 2 ** attempts : 0), seq);
}

function claim(db, w, now) {
  // Bound maintenance work even if a whole rack goes away.
  for (const { seq } of db.prepare("UPDATE hz_attempts SET result='expired' WHERE lease IN (SELECT lease FROM hz_attempts WHERE result IS NULL AND until<=? LIMIT 128) RETURNING seq").all(now)) {
    retry(db, seq, now, "lease expired", true);
  }
  const busy = db.prepare("SELECT count(*) AS n FROM hz_attempts WHERE worker=? AND result IS NULL").get(w.worker);
  if (busy.n >= w.slots) return { job: null };
  const row = db.prepare(`SELECT p.seq,p.path,p.second,p.pinned,r.sha256 FROM hz_pending p INDEXED BY hz_claim_order
    JOIN sub_receipts r ON r.seq=p.seq WHERE p.ready<9007199254740991 AND p.ready<=? AND (p.second IS NULL OR p.second!=?)
    AND (NOT EXISTS (SELECT 1 FROM hz_flagged WHERE path=p.path)
      OR EXISTS (SELECT 1 FROM hz_catalogue WHERE path=p.path))
    AND NOT EXISTS (SELECT 1 FROM hz_pending earlier WHERE earlier.filing_group=p.filing_group
                    AND (earlier.filed_at,earlier.seq)<(p.filed_at,p.seq))
    ORDER BY p.filed_at,p.seq LIMIT 1`).get(now, w.worker);
  if (!row) return { job: null };
  // Only a second opinion reuses a snapshot. A retry of the entire pair
  // starts with the latest catalogue, then pins it for the next worker.
  const gen = row.second ? row.pinned : generation(db), lease = random(), until = now + LEASE;
  db.prepare(`INSERT INTO hz_attempts (lease,seq,worker,generation,image,started,until) VALUES (?,?,?,?,?,?,?)`)
    .run(lease, row.seq, w.worker, gen, w.image, now, until);
  db.prepare("UPDATE hz_pending SET waiting=NULL,ready=? WHERE seq=?").run(Number.MAX_SAFE_INTEGER, row.seq);
  requireThat(db.prepare(`UPDATE sub_queue SET state='claimed',claim=?,claim_until=?,updated_at=?
    WHERE state='queued' AND seq=?`).run(lease, new Date(until).toISOString(), new Date(now).toISOString(), row.seq).changes,
    "queue_inconsistent", 503);
  return { job: { seq: row.seq, path: row.path, sha256: row.sha256, worker: w.worker, lease,
    until, generation: gen, image: w.image, previousSha256: entry(db, row.path, gen)?.sha256 ?? null } };
}

export function signingBytes(job, result, reason) {
  return Buffer.from(JSON.stringify(["lts-verdict-v1", job.worker, job.lease, job.seq, job.path,
    job.sha256, job.generation, job.image, result, reason]));
}

function decide(db, job, { result, reason, signature }, now, sample) {
  const { seq, path, sha256 } = job, at = new Date(now).toISOString();
  requireThat(["accept","reject","waiting","fault"].includes(result) && typeof reason === "string" &&
    Array.from(reason).length <= 300 && typeof signature === "string" && /^[A-Za-z0-9+/]{86}==$/.test(signature));
  requireThat(verify(null, signingBytes(job, result, reason), job.public_key, Buffer.from(signature, "base64")),
    "bad_signature", 403);
  db.prepare("UPDATE hz_attempts SET result=?,reason=?,signature=? WHERE lease=?")
    .run(result, reason, signature, job.lease);
  const p = db.prepare("SELECT * FROM hz_pending WHERE seq=?").get(seq);
  if (result === "fault") {
    retry(db, seq, now, reason, true);
    return;
  }
  if (p.second && result !== "accept") {
    set(db, "pool", "halted");
    audit(db, "disagreement", { seq });
    db.prepare("UPDATE sub_queue SET state='quarantined',claim=NULL,claim_until=NULL,reason='verification disagreement',updated_at=? WHERE seq=?").run(at, seq);
    return;
  }
  if (result === "waiting") {
    requireThat(PATH_RE.test(reason) && !reason.startsWith("proofs/") && reason !== path);
    retry(db, seq, now, reason, false);
    if (!entry(db, reason)) {
      db.prepare("UPDATE hz_pending SET waiting=?,ready=? WHERE seq=?").run(reason, now + 3600_000, seq);
    }
    return;
  }

  const old = entry(db, path);
  if (!old && db.prepare("SELECT 1 FROM hz_flagged WHERE path=?").get(path)) {
    retry(db, seq, now, "statement under review", false);
    return;
  }
  // The trusted worker applies prooflen.py against the pinned incumbent.
  // Recheck against a fresh snapshot if that incumbent changed in flight.
  if (old && old.generation > job.generation) {
    retry(db, seq, now, "incumbent changed", false);
    db.prepare("UPDATE hz_pending SET second=NULL WHERE seq=?").run(seq);
    return;
  }
  if (result === "accept" && old && (!path.startsWith("proofs/") || old.sha256 === sha256)) {
    result = "reject";
    reason = "already_accepted";
  }
  if (result === "accept") {
    const source = db.prepare("SELECT content FROM sub_blobs WHERE sha256=?").get(sha256);
    requireThat(source && digest(source.content) === sha256, "body_unavailable", 503);
  }
  // Keep the catalogue and oma_register_reduction in agreement. This check and
  // the insertion below share the same transaction, including during rechecks.
  if (result === "accept" && path.startsWith("reductions/") &&
      db.prepare(`SELECT 1 FROM hz_catalogue WHERE path GLOB 'reductions/*' AND filing_group=?
                  LIMIT 1 OFFSET 2`).get(p.filing_group)) {
    result = "reject";
    reason = "too_many_reductions";
  }
  // A non-null pin without a first vote means a mandatory recheck.
  if (result === "accept" && !p.second && (p.pinned !== null || sample())) {
    // The second box sees the exact same immutable catalogue, even if other jobs finished.
    retry(db, seq, now, "independent check", false);
    db.prepare("UPDATE hz_pending SET second=?,pinned=? WHERE seq=?").run(job.worker, job.generation, seq);
    return;
  }
  if (result === "accept") {
    db.prepare("INSERT INTO hz_catalogue(path,sha256,generation,seq) VALUES (?,?,?,?)")
      .run(path, sha256, generation(db) + 1, seq);
    db.prepare(`INSERT INTO hz_credit(seq,user_id,status,filed_at,created_at) VALUES (?,?,?,?,?)`)
      .run(seq, p.user_id, old ? "modified" : "added", p.filed_at, at);
    db.prepare("UPDATE hz_pending SET waiting=NULL,ready=0 WHERE waiting=?").run(path);
    db.prepare(`UPDATE sub_queue SET state='accepted',claim=NULL,claim_until=NULL,landed_at=?,credit='owed',
      reason=NULL,updated_at=? WHERE seq=?`).run(at, at, seq);
    db.prepare("INSERT OR REPLACE INTO sub_taken SELECT sha256,path,seq,handle FROM sub_receipts WHERE seq=?").run(seq);
  } else return rejectPending(db, job, reason, at);
  db.prepare("DELETE FROM hz_pending WHERE seq=?").run(seq);
}

// Called only inside the verdict or operator resolution transaction.
export function rejectPending(db, { seq, path, sha256 }, reason, at) {
  db.prepare(`UPDATE sub_queue SET state='rejected',claim=NULL,claim_until=NULL,reason=?,updated_at=? WHERE seq=?`)
    .run(reason, at, seq);
  db.prepare("DELETE FROM sub_taken WHERE seq=?").run(seq);
  db.prepare("DELETE FROM hz_pending WHERE seq=?").run(seq);
  // PRs may have the same bytes as another receipt. Preserve that filing's claim.
  db.prepare(`INSERT OR IGNORE INTO sub_taken
    SELECT r.sha256,r.path,p.seq,r.handle FROM hz_pending p JOIN sub_receipts r USING(seq)
    WHERE p.path=? AND r.sha256=? ORDER BY p.filed_at,p.seq LIMIT 1`).run(path, sha256);
}

// Every test of the lease, worker revocation and kill switch shares the verdict transaction.
export function pool(db, header, action, data, now, sample = () => randomInt(50) === 0) {
  return transaction(db, () => {
    // BEGIN IMMEDIATE can block past lease expiry.
    now ??= Date.now();
    const w = authenticate(db, header);
    if (action !== "release") requireThat(setting(db, "pool") === "live" &&
      !db.prepare("SELECT 1 FROM sub_meta WHERE k='accept_kill'").get(), "pool_stopped", 503);
    if (action === "claim") return claim(db, w, now);
    const { seq, lease } = data;
    requireThat(Number.isSafeInteger(seq) && typeof lease === "string");
    const job = db.prepare(`SELECT a.*,r.path,r.sha256,w.public_key FROM hz_attempts a
      JOIN sub_receipts r USING(seq) JOIN hz_workers w USING(worker)
      WHERE a.seq=? AND a.lease=? AND a.worker=?`).get(seq, lease, w.worker);
    requireThat(job, "stale_claim", 409);
    if (action === "verdict" && job.signature && job.signature === data.signature &&
        job.result === data.result && job.reason === data.reason) return { ok: true };
    requireThat(!job.result && job.until > now, "stale_claim", 409);
    if (action === "renew") {
      const until = Math.min(now + LEASE, job.started + MAX_RUN);
      db.prepare("UPDATE hz_attempts SET until=? WHERE lease=?").run(until, lease);
      db.prepare("UPDATE sub_queue SET claim_until=? WHERE seq=?").run(new Date(until).toISOString(), seq);
      return { ok: true, until };
    }
    if (action === "release") {
      db.prepare("UPDATE hz_attempts SET result='released' WHERE lease=?").run(lease);
      retry(db, seq, now, "released", false);
    } else {
      requireThat(action === "verdict");
      decide(db, job, data, now, sample);
    }
    return { ok: true };
  });
}
