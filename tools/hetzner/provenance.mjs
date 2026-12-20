import { createHash } from "node:crypto";
import { digest, requireThat, setting } from "./store.mjs";

// The archive is private, including deleted bodies and evidence for exceptions.
// Only the two attribution records for each published holder are served.
export function checkHolders(db) {
  const seeded = db.prepare("SELECT 1 FROM hz_catalogue WHERE generation=0 AND path GLOB 'proofs/*' LIMIT 1").get();
  if (!seeded && !setting(db,"proof_history")) return;
  requireThat(/^[a-f0-9]{64}$/.test(setting(db,"proof_history") ?? ""), "proof_history_required");
  requireThat(!db.prepare(`SELECT 1 FROM hz_catalogue c LEFT JOIN hz_holders h ON h.path=c.path
    WHERE c.generation=0 AND c.path GLOB 'proofs/*' AND h.sha256 IS NOT c.sha256 LIMIT 1`).get(),
    "proof_history_incomplete");

  // Rebuild the stamp from the actual receipts, including superseded
  // versions. Never substitute a later site or PR filing for a missing one.
  const expected = setting(db,"proof_identity");
  requireThat(expected, "proof_history_upgrade_required");
  const stamp = createHash("sha256").update(setting(db,"proof_history"));
  for (const { line } of db.prepare("SELECT line FROM hz_proof_identity ORDER BY k").iterate()) stamp.update(line + "\n");
  const end = JSON.parse(setting(db,"history") ?? "{}").seq;
  requireThat(Number.isSafeInteger(end) && end >= 0, "history_required");
  for (const row of db.prepare(`SELECT s.seq,q.state,q.credit,q.landed_sha,s.rev,
      json_array(s.seq,s.rev,r.path,r.git_blob,r.sha256,lower(r.handle)) AS line
      FROM hz_proof_sites s LEFT JOIN sub_receipts r USING(seq)
      LEFT JOIN sub_queue q USING(seq) ORDER BY s.seq`).iterate()) {
    requireThat(row.seq <= end && row.credit === "ok" && (row.state === "accepted" ||
      row.state === "landed" && row.landed_sha === row.rev), "proof_receipt_unverified");
    stamp.update(row.line + "\n");
  }
  requireThat(stamp.digest("hex") === expected, "proof_identity_changed");
  requireThat(!db.prepare(`SELECT 1 FROM sub_queue q JOIN sub_receipts r USING(seq)
    LEFT JOIN hz_proof_sites s USING(seq)
    WHERE q.state IN ('landed','accepted') AND q.credit='ok' AND q.seq<=?
      AND r.path GLOB 'proofs/*' AND s.seq IS NULL LIMIT 1`).get(end), "proof_receipt_unlinked");
}

export function inspectArchive(db) {
  // Backups of pre-migration databases remain possible. They cannot activate
  // with seeded proofs until the pinned archive has been installed.
  const pin = setting(db, "proof_history");
  if (!pin && !setting(db,"promoted")) return;
  checkHolders(db);
  if (!pin) return;
  const hash = createHash("sha256");
  for (const row of db.prepare("SELECT bytes FROM hz_archive_chunks ORDER BY n").iterate()) hash.update(row.bytes);
  requireThat(hash.digest("hex") === pin, "proof_history_damaged");
  requireThat(db.prepare("SELECT count(*) AS n FROM hz_archive_blobs").get().n ===
    Number(setting(db,"proof_archive_bodies")), "proof_body_missing");
  for (const row of db.prepare("SELECT sha256,bytes FROM hz_archive_blobs").iterate())
    requireThat(digest(row.bytes) === row.sha256, "proof_body_damaged");
}

function liveAuthor(row) {
  return row?.handle ? { handle: row.handle, url: "/r/" + row.seq } : null;
}

export function attribution(db, path, generation) {
  if (!path.startsWith("proofs/")) return {};
  const seed = setting(db,"proof_history") && db.prepare("SELECT * FROM hz_holders WHERE path=?").get(path);
  const byVersion = db.prepare(`SELECT c.seq,c.generation,c.sha256,r.handle
    FROM hz_catalogue c LEFT JOIN sub_receipts r USING(seq)
    WHERE c.path=? AND c.generation<=? ORDER BY c.generation DESC LIMIT 2`);
  const [current, previous] = byVersion.all(path,generation);
  if (!current) return {};
  const author = current.seq ? liveAuthor(current)
    : seed?.handle ? { handle: seed.handle, url: seed.url } : null;
  const solver = seed ? (seed.solver ? { handle: seed.solver, url: seed.solution } : null)
    : liveAuthor(db.prepare(`SELECT c.seq,r.handle FROM hz_catalogue c JOIN sub_receipts r USING(seq)
      JOIN hz_credit k USING(seq) WHERE c.path=? AND c.generation<=? AND k.status='added'
      ORDER BY c.generation LIMIT 1`).get(path,generation));
  return { author, solver,
    ...(seed && !current.seq ? { sourceCommit: seed.rev } : {}),
    ...(previous ? { previous: { generation: previous.generation, sha256: previous.sha256,
      url: "/api/catalogue?path=" + encodeURIComponent(path) + "&generation=" + previous.generation } } : {}) };
}
