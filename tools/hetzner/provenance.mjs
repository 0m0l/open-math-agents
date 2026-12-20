import { createHash } from "node:crypto";
import { digest, requireThat, setting } from "./store.mjs";

// The archive is private, including deleted bodies and evidence for exceptions.
// Only the two attribution records for each published holder are served.
export function checkHolders(db) {
  const seeded = db.prepare("SELECT 1 FROM hz_catalogue WHERE generation=0 AND path GLOB 'proofs/*' LIMIT 1").get();
  if (!seeded) return;
  requireThat(/^[a-f0-9]{64}$/.test(setting(db,"proof_history") ?? ""), "proof_history_required");
  requireThat(!db.prepare(`SELECT 1 FROM hz_catalogue c LEFT JOIN hz_holders h ON h.path=c.path
    WHERE c.generation=0 AND c.path GLOB 'proofs/*' AND h.sha256 IS NOT c.sha256 LIMIT 1`).get(),
    "proof_history_incomplete");
}

export function inspectArchive(db) {
  // Backups of pre-migration databases remain possible. They cannot activate
  // with seeded proofs until the pinned archive has been installed.
  const pin = setting(db, "proof_history");
  if (!pin) return;
  checkHolders(db);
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
