// Import only operator-approved migration artifacts. Never execute PR code or
// obtain an identity, filing time or catalogue entry from a submission request.
import { createHash } from "node:crypto";
import { closeSync, constants, fstatSync, openSync, readSync } from "node:fs";
import { LIMITS, PATH_RE, receiptLine } from "../../lib/submitcore.ts";
import { account, audit, claimImports, importingPRs, digest, importKeys, requireThat, set, setting } from "./store.mjs";
import { validBody } from "./history.mjs";
import { transaction } from "./sqlite.mjs";

const SHA = /^[a-f0-9]{64}$/, OID = /^[a-f0-9]{40}$/;
const BLOCK = 1024 * 1024, ROW_LIMIT = 6 * LIMITS.fileBytes + 4096;

// Verify the independent export digest before the first write. Pin each block
// against replacement during the load without keeping the whole file in RAM.
function* blocks(fd, size) {
  const block = Buffer.allocUnsafe(BLOCK);
  for (let offset = 0; offset < size; offset += BLOCK) {
    const n = Math.min(BLOCK, size - offset);
    requireThat(readSync(fd, block, 0, n, offset) === n, "short_import");
    yield block.subarray(0, n);
  }
}
function* records(fd, expected) {
  const stat = fstatSync(fd), hash = createHash("sha256"), pins = [];
  requireThat(stat.isFile() && Number.isSafeInteger(stat.size), "bad_input");
  for (const block of blocks(fd, stat.size)) {
    hash.update(block);
    pins.push(digest(block));
  }
  requireThat(hash.digest("hex") === expected, "checksum_mismatch");
  const decoder = new TextDecoder("utf-8", { fatal: true });
  let line = "", i = 0;
  for (const block of blocks(fd, stat.size)) {
    requireThat(digest(block) === pins[i++], "import_changed");
    line += decoder.decode(block, { stream: true });
    let pos = 0, end;
    while ((end = line.indexOf("\n", pos)) >= 0) {
      requireThat(end - pos <= ROW_LIMIT, "row_too_large");
      yield line.slice(pos, end);
      pos = end + 1;
    }
    line = line.slice(pos);
    requireThat(line.length <= ROW_LIMIT, "row_too_large");
  }
  requireThat(line + decoder.decode() === "" && fstatSync(fd).size === stat.size, "incomplete_export");
}

function blob(db, { path, content, gitBlob, sha256 }) {
  requireThat(typeof path === "string" && PATH_RE.test(path) && typeof content === "string" &&
    content.isWellFormed() && !content.includes("\0"), "invalid_file");
  const bytes = Buffer.from(content), size = bytes.length;
  requireThat(validBody(bytes, size, sha256, gitBlob), "file_mismatch");
  const saved = db.prepare(`INSERT OR IGNORE INTO sub_blobs(sha256,git_blob,size,content,store)
    VALUES(?,?,?,?,'d1')`).run(sha256, gitBlob, size, content);
  if (!saved.changes) requireThat(db.prepare(`SELECT 1 FROM sub_blobs
    WHERE sha256=? AND git_blob=? AND size=? AND content=? AND store='d1'`).get(sha256, gitBlob, size, content),
    "body_conflict");
}

function catalogue(db, row) {
  requireThat(typeof row.commit === "string" && OID.test(row.commit), "invalid_commit");
  const base = setting(db, "base");
  if (!base) set(db, "base", row.commit);
  else requireThat(base === row.commit, "mixed_catalogue");
  db.prepare("INSERT INTO hz_catalogue(path,sha256,generation) VALUES(?,?,0)").run(row.path, row.sha256);
}

function provenance({ pr, head, handle, userId, receivedAt: filedAt, path, gitBlob, sha256 }) {
  // This is a digest of migration provenance, never an SSH signature.
  const source = "github-pr-v1";
  const manifest = JSON.stringify({ source, repository: "lefttosolve2/open-math-agents",
    pr, head, handle, userId, filedAt, path, gitBlob, sha256 });
  const sigDigest = digest(manifest), submission = sigDigest.slice(0, 24);
  return { source, manifest, sigDigest, submission };
}

function filing(db, row) {
  const { pr, head, handle, userId, receivedAt: filedAt, path, gitBlob, sha256 } = row;
  const now = new Date().toISOString();
  requireThat(Number.isSafeInteger(pr) && pr > 0 && typeof head === "string" && OID.test(head) &&
    typeof filedAt === "string" && Number.isFinite(Date.parse(filedAt)) &&
    new Date(filedAt).toISOString() === filedAt && filedAt <= now, "invalid_filing");
  account(db, handle, userId);
  const old = db.prepare(`SELECT i.head,p.user_id FROM hz_imports i JOIN hz_pending p USING(seq)
    WHERE i.pr=? LIMIT 1`).get(pr);
  requireThat(!old || (old.head === head && old.user_id === userId), "pr_changed");

  const { source, manifest, sigDigest, submission } = provenance(row);
  const last = db.prepare("SELECT seq,entry_hash,received_at FROM sub_receipts ORDER BY seq DESC LIMIT 1").get();
  const seq = (last?.seq ?? 0) + 1, prevHash = last?.entry_hash ?? "0".repeat(64);
  const receivedAt = last?.received_at > now ? last.received_at : now;
  const entryHash = digest(receiptLine({ seq, receivedAt, handle, path, gitBlob, sha256, submission, sigDigest, prevHash }));
  // Use the original time in rate-limit windows. Importing the backlog must
  // not spend the contributor's current hourly submission allowance.
  db.prepare(`INSERT INTO sub_submissions(id,handle,received_at,agent,model,manifest,signature,key_type,
    files,accepted,state,rejected) VALUES (?,?,?,'','',?,'',?,1,1,'live','[]')`)
    .run(submission, handle, filedAt, manifest, source);
  db.prepare(`INSERT INTO sub_receipts(seq,received_at,handle,path,git_blob,sha256,submission,sig_digest,prev_hash,entry_hash)
    VALUES(?,?,?,?,?,?,?,?,?,?)`).run(seq, receivedAt, handle, path, gitBlob, sha256, submission, sigDigest, prevHash, entryHash);
  db.prepare("INSERT INTO hz_imports(seq,pr,head,path,filed_at) VALUES(?,?,?,?,?)").run(seq, pr, head, path, filedAt);
  db.prepare("INSERT INTO sub_queue(seq,submission,state,updated_at) VALUES(?,?,'queued',?)").run(seq, submission, receivedAt);
  requireThat(db.prepare("UPDATE hz_pending SET filed_at=?,site_rank=0 WHERE seq=? AND user_id=?").run(filedAt, seq, userId).changes);
  claimImports(db, seq);
}

// Compare all PR import windows to one newly certified, complete export.
// Preserve the full-precision ordering encoded by the exporter within each millisecond.
export function coverage(db, file, expected) {
  requireThat(!db.isTransaction && db.prepare("PRAGMA query_only").get().query_only === 1, "need_read_only_copy");
  const fd = openSync(file, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  try {
    db.exec("BEGIN");
    requireThat(setting(db,"pr") && !setting(db,"loading") && !setting(db,"activated") &&
      setting(db,"pool") !== "live", "need_completed_paused_import");
    const lookup = db.prepare(`SELECT i.seq,p.filing_group FROM hz_imports i JOIN hz_pending p USING(seq)
      JOIN sub_receipts r USING(seq) JOIN sub_queue q USING(seq) JOIN sub_submissions s ON s.id=r.submission
      JOIN hz_accounts a ON a.user_id=p.user_id AND a.handle=r.handle
      JOIN sub_blobs b ON b.sha256=r.sha256 AND b.git_blob=r.git_blob
      WHERE i.pr=? AND i.head=? AND i.path=? AND i.filed_at=? AND p.user_id=? AND r.handle=?
        AND r.sha256=? AND r.git_blob=? AND b.content=? AND p.path=i.path AND r.path=i.path
        AND p.filed_at=i.filed_at AND p.site_rank=0 AND q.state='queued' AND q.submission=s.id
        AND s.signature='' AND s.received_at=i.filed_at AND s.handle=r.handle AND b.store='d1'
        AND s.key_type=? AND s.id=? AND s.manifest=? AND r.sig_digest=?`);
    let rows = 0, last = "";
    const order = new Map();
    for (const line of records(fd, expected)) {
      let row;
      try { row = JSON.parse(line); } catch { requireThat(false, "bad_inventory"); }
      const { pr, head, path, receivedAt, userId, handle, sha256, gitBlob, content } = row ?? {};
      requireThat(row?.kind === "pr" && JSON.stringify(row) === line && Number.isSafeInteger(pr) && Number.isSafeInteger(userId) &&
        typeof receivedAt === "string" && receivedAt >= last, "bad_inventory");
      const { source, manifest, sigDigest, submission } = provenance(row);
      const hit = lookup.get(pr, head, path, receivedAt, userId, handle, sha256, gitBlob, content,
        source, submission, manifest, sigDigest);
      requireThat(hit, "missing_or_changed_filing");
      if (last !== receivedAt) order.clear();
      requireThat(hit.seq > (order.get(hit.filing_group) ?? 0), "duplicate_or_reordered_filing");
      order.set(hit.filing_group, hit.seq);
      last = receivedAt;
      rows++;
    }
    requireThat(rows === db.prepare("SELECT count(*) n FROM hz_imports").get().n, "stale_import");
    return { rows, sha256: expected };
  } finally {
    closeSync(fd);
    if (db.isTransaction) db.exec("ROLLBACK");
  }
}

// A redacted roster is sufficient for offline receipt replay. Install the
// guardrails and account IDs in one transaction on a fresh database. The
// constraints also follow SQLite backup copies used by parity.mjs.
function fingerprints(db, file, expected) {
  const fd = openSync(file, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  try {
    return transaction(db, () => {
      requireThat(!db.prepare(`SELECT 1 FROM hz_settings UNION ALL SELECT 1 FROM hz_accounts
        UNION ALL SELECT 1 FROM hz_keys UNION ALL SELECT 1 FROM sub_submissions LIMIT 1`).get(), "need_fresh_rehearsal");
      const handles = new Set(), seen = new Set();
      for (const line of records(fd, expected)) {
        const row = JSON.parse(line);
        requireThat(row?.kind === "fingerprints" && Object.keys(row).length === 4 &&
          Array.isArray(row.fingerprints), "invalid_fingerprint_row");
        account(db, row.handle, row.userId);
        const handle = row.handle.toLowerCase();
        requireThat(!handles.has(handle), "duplicate_account");
        handles.add(handle);
        for (const fp of row.fingerprints) {
          requireThat(typeof fp === "string" && /^SHA256:[A-Za-z0-9+/]{43}$/.test(fp) &&
            Buffer.from(fp.slice(7), "base64").toString("base64") === fp.slice(7) + "=", "invalid_fingerprint");
          requireThat(!seen.has(fp), "duplicate_fingerprint");
          seen.add(fp);
        }
      }
      requireThat(handles.size > 0, "empty_or_short_import");
      db.exec(`
        CREATE TRIGGER rehearsal_no_keys BEFORE INSERT ON hz_keys
          BEGIN SELECT RAISE(ABORT,'rehearsal_only'); END;
        CREATE TRIGGER rehearsal_no_delivery BEFORE UPDATE ON hz_credit
          BEGIN SELECT RAISE(ABORT,'rehearsal_only'); END;`);
      for (const action of ["INSERT", "UPDATE"]) db.exec(`
        CREATE TRIGGER rehearsal_settings_${action} BEFORE ${action} ON hz_settings
          WHEN NEW.k IN ('keys','history','activated','handoff','promoted')
            OR (NEW.k='intake' AND NEW.v='live')
          BEGIN SELECT RAISE(ABORT,'rehearsal_only'); END;`);
      const result = { kind:"fingerprints", rows:handles.size, fingerprints:seen.size, sha256:expected };
      set(db, "fingerprints", expected);
      audit(db, "rehearsal", result);
      return result;
    });
  } finally { closeSync(fd); }
}

// A disputed key stays inactive until one snapshot resolves every claim.
// Missing accounts and failed lookups cannot transfer authority.
function resolveKeyClaims(db, holds, changes, verified) {
  const unresolved = [];
  for (const [hash, { ids, credential }] of holds) {
    if (ids.every(id => verified.has(id))) continue;
    requireThat(changes, "incomplete_key_roster");
    if (!credential) {
      unresolved.push([hash, ids]);
      continue;
    }
    const { user_id } = db.prepare("SELECT user_id FROM hz_keys WHERE credential=?").get(credential);
    const parties = changes.conflicts.get(credential) ?? new Set([user_id]);
    for (const id of ids) parties.add(id);
    changes.conflicts.set(credential, parties);
  }
  for (const [credential, ids] of changes?.conflicts ?? []) {
    unresolved.push([digest(credential), [...ids]]);
    // No prior binding means no claimant can win by appearing first.
    db.prepare(changes.added.has(credential) ? "DELETE FROM hz_keys WHERE credential=?" :
      "UPDATE hz_keys SET type='ssh-held' WHERE credential=? AND type='ssh' AND revoked_at IS NULL").run(credential);
  }
  if (holds.size || unresolved.length) set(db, "ssh_holds", JSON.stringify(unresolved));
  return unresolved.length;
}

// A key snapshot is much smaller than the catalogue. Commit additions,
// removals and its validity window together, including during live refresh.
export function replaceKeyRoster(db, file, expected, refresh = false) {
  requireThat(typeof expected === "string" && SHA.test(expected));
  const fd = openSync(file, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  try {
    return transaction(db, () => {
      requireThat(!setting(db, "fingerprints"), "rehearsal_only");
      requireThat((!setting(db, "loading") || (refresh && importingPRs(db))) && !setting(db, "handoff") && (refresh
        ? setting(db, "keys") : !setting(db, "promoted") && setting(db, "intake") !== "live" &&
          !setting(db, "activated") && setting(db, "pool") !== "live"), "import_closed");
      const now = Date.now(), previous = Number(setting(db, "keys_through") ?? 0);
      const seen = new Set(), verified = new Set();
      const holds = new Map(JSON.parse(setting(db, "ssh_holds") ?? "[]").map(([hash, ids]) => [hash, { ids }]));
      const changes = refresh ? { added: new Set(), conflicts: new Map(), holds } : null;
      let oldest = now, newest = 0, unavailable = 0;
      for (const line of records(fd, expected)) {
        const row = JSON.parse(line);
        requireThat(row?.kind === "keys", "wrong_kind");
        requireThat(Number.isSafeInteger(row.observedAt) && row.observedAt <= now &&
          row.observedAt > now - 600_000, "stale_key_snapshot");
        requireThat(!seen.has(row.userId), "duplicate_account");
        seen.add(row.userId);
        oldest = Math.min(oldest, row.observedAt);
        newest = Math.max(newest, row.observedAt);
        if (row.unavailable === true) {
          requireThat(refresh && row.keys === undefined, "invalid_unavailable_account");
          account(db, row.handle, row.userId);
          unavailable++;
        } else {
          importKeys(db, row, changes);
          verified.add(row.userId);
        }
      }
      requireThat(seen.size > unavailable, "empty_or_short_import");
      requireThat(oldest > previous || setting(db, "keys") === expected, "key_snapshot_rollback");
      // A missing user is not evidence that they removed all their keys.
      const prior = setting(db, "promoted") ?
        "SELECT DISTINCT user_id FROM hz_keys WHERE type='ssh' AND revoked_at IS NULL" : "SELECT user_id FROM hz_accounts";
      for (const { user_id } of db.prepare(prior).iterate())
        requireThat(seen.has(user_id), "incomplete_key_roster");
      const result = { kind:"keys", rows:seen.size, sha256:expected, unavailable };
      const conflicts = resolveKeyClaims(db, holds, changes, verified);
      if (conflicts) result.conflicts = conflicts;
      set(db, "keys", expected);
      set(db, "keys_at", unavailable || result.conflicts ? 0 : oldest);
      set(db, "keys_through", newest);
      audit(db, refresh ? "refresh" : "import", result);
      return result;
    });
  } finally { closeSync(fd); }
}

export async function ingest(db, kind, file, expected) {
  requireThat(typeof expected === "string" && SHA.test(expected));
  if (kind === "fingerprints") return fingerprints(db, file, expected);
  if (kind === "keys") return replaceKeyRoster(db, file, expected);
  requireThat(["catalogue", "pr"].includes(kind));
  const previous = setting(db, kind), complete = previous === expected;
  const resume = Number(setting(db, "loading_rows") ?? 0);
  let rows = 0, batch = [], chars = 0, cursor = resume;
  function barrier() {
    requireThat(!setting(db, "activated") && (kind === "pr" || !setting(db, "intake")) &&
      setting(db, "pool") !== "live", "import_closed");
    requireThat(kind !== "pr" || setting(db, "history"), "history_required");
    const loading = setting(db, "loading");
    requireThat(!loading || (loading === expected && setting(db, "loading_kind") === kind), "resume_original_export");
    requireThat(Number(setting(db, "loading_rows") ?? 0) === cursor && previous === setting(db, kind), "concurrent_import");
  }
  barrier();
  requireThat(kind !== "catalogue" || complete || !previous, "catalogue_already_loaded");
  const fd = openSync(file, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  function flush() {
    transaction(db, () => {
      barrier();
      set(db, "loading", expected);
      set(db, "loading_kind", kind);
      for (const line of batch) {
        const row = JSON.parse(line);
        requireThat(row?.kind === kind, "wrong_kind");
        blob(db, row);
        if (kind === "catalogue") catalogue(db, row);
        else filing(db, row);
      }
      set(db, "loading_rows", rows);
    });
    cursor = rows;
    batch = [];
    chars = 0;
  }
  try {
    // Additional exports must be disjoint. Discover a reopened or edited
    // earlier PR before any new batch commits and pins an impossible resume.
    if (kind === "pr" && previous && !complete && !resume) {
      const known = db.prepare("SELECT 1 FROM hz_imports WHERE pr=? LIMIT 1");
      for (const line of records(fd, expected))
        requireThat(!known.get(JSON.parse(line).pr), "pr_changed");
    }
    for (const line of records(fd, expected)) {
      rows++;
      if (complete || rows <= resume) continue;
      batch.push(line);
      chars += line.length;
      if (batch.length >= 128 || chars >= 8 * BLOCK) flush();
    }
    requireThat(rows >= resume && (rows || kind === "pr"), "empty_or_short_import");
    if (batch.length) flush();
  } finally { closeSync(fd); }
  const result = { kind, rows, sha256: expected };
  if (!complete) transaction(db, () => {
    barrier();
    requireThat(rows === cursor, "incomplete_import");
    set(db, kind, expected);
    db.exec("DELETE FROM hz_settings WHERE k IN ('loading','loading_kind','loading_rows')");
    audit(db, "import", result);
  });
  return result;
}
