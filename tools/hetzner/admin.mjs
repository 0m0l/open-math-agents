/** Local operator commands, deliberately unavailable over HTTP. */
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { audit, digest, manageKeys, open, requireThat, set, setting } from "./store.mjs";
import { coverage, ingest, replaceKeyRoster } from "./import.mjs";
import { register, reviewStatement } from "./pool.mjs";
import { openReader, transaction } from "./sqlite.mjs";
import { checkContinuity } from "./continuity.mjs";
import { checkHolders } from "./provenance.mjs";
import { checkChain, syncHistory } from "./history.mjs";

export function reviews(db, paths) {
  requireThat(paths.length === 2);
  const [maintainer, community] = paths.map(path => JSON.parse(readFileSync(path,"utf8")));
  const map = x => x && typeof x === "object" && !Array.isArray(x);
  requireThat(map(maintainer.flagged) && map(maintainer.confirmed) && map(community) &&
    (community.flagged === undefined || map(community.flagged)), "missing_flags");
  // Match reviewOf in lib/outcome.ts. Maintainer confirmation supersedes
  // a previous community flag, including after a corrected statement.
  const flags = new Set(Object.keys({ ...community.flagged, ...maintainer.flagged })
    .filter(id => !Object.hasOwn(maintainer.confirmed, id)).map(id => "proofs/" + id + ".lean"));
  transaction(db, () => {
    db.exec("DELETE FROM hz_flagged");
    const insert = db.prepare("INSERT INTO hz_flagged VALUES (?)");
    for (const path of flags) insert.run(path);
    set(db, "reviews", digest(JSON.stringify([...flags].sort())));
    audit(db, "reviews", { count: flags.size, checksum: setting(db,"reviews") });
  });
}

function receiptHead(db) {
  return db.prepare(`SELECT seq,entry_hash AS hash,received_at AS receivedAt
    FROM sub_receipts ORDER BY seq DESC LIMIT 1`).get() ?? { seq: 0, hash: "0".repeat(64) };
}

function inspect(path) {
  const db = openReader(path);
  const store = {
    head: () => receiptHead(db),
    receiptHash: seq => db.prepare("SELECT entry_hash FROM sub_receipts WHERE seq=?").get(seq)?.entry_hash,
  };
  return { db, store };
}

export async function verifyHistory({ db, store }, seq, hash) {
  // The writer can append during verification. Pin one read snapshot.
  db.exec("BEGIN");
  try {
    const head = await store.head();
    requireThat(Number.isSafeInteger(seq) && seq >= 0 && head.seq >= seq &&
      (seq === 0 ? hash === "0".repeat(64) : (await store.receiptHash(seq)) === hash), "checkpoint_mismatch");
    const last = checkChain(db);
    requireThat(head.hash === last.hash && !db.prepare("PRAGMA foreign_key_check").get() &&
      db.prepare("PRAGMA quick_check").get().quick_check === "ok", "invalid_database");
    return head;
  } finally { db.exec("ROLLBACK"); }
}

// Emit one compare-and-set statement for the legacy writer. The route switches
// only after the row commits. A new receipt OR a duplicate-only submission since
// the copy makes this a no-op. No time-based assumption about draining requests.
export function fence(db) {
  const { seq, hash } = JSON.parse(setting(db,"history") ?? "{}");
  const revision = Number(setting(db,"history_queue_revision"));
  const count = db.prepare("SELECT count(*) AS n FROM sub_submissions").get().n;
  requireThat(Number.isSafeInteger(seq) && seq >= 0 && /^[a-f0-9]{64}$/.test(hash) &&
    Number.isSafeInteger(revision) && revision >= 0 &&
    setting(db,"handoff") === seq+":"+hash && count === Number(setting(db,"history_count")) &&
    Number.isSafeInteger(Number(setting(db,"history_tail"))) && setting(db,"intake") === "live" && !setting(db,"activated") && !setting(db,"pr") &&
    db.prepare("SELECT coalesce(max(seq),0) AS n FROM sub_receipts").get().n === seq, "unsafe_fence");
  requireContinuity(db);
  return `INSERT INTO sub_meta(k,v) SELECT 'hz_fence','${seq}:${hash}'
    WHERE unixepoch('now','subsec') * 1000 < ${Number(setting(db, "keys_at")) + 600_000}
    AND (SELECT count(*) FROM sub_submissions)=${count}
    AND (SELECT coalesce(max(n),0) FROM hz_tail)=${Number(setting(db,"history_tail"))}
    AND (SELECT v FROM sub_meta WHERE k='hz_queue_revision')='${revision}'
    AND (SELECT coalesce(max(seq),0) FROM sub_receipts)=${seq}
    AND (${seq}=0 OR (SELECT entry_hash FROM sub_receipts WHERE seq=${seq})='${hash}')
    AND NOT EXISTS (SELECT 1 FROM sub_reserve WHERE state='held' AND at>=strftime('%Y-%m-%dT%H:%M:%fZ','now','-5 minutes'))
    AND NOT EXISTS (SELECT 1 FROM sub_meta WHERE k IN ('accept_kill','hz_fence'))
    AND NOT EXISTS (SELECT 1 FROM sub_queue WHERE state='claimed')
    AND (SELECT count(*) FROM sqlite_schema WHERE type='trigger'
      AND name IN ('hz_record','hz_stop_reservations','hz_stop_receipts','hz_stop_queue_insert','hz_queue_update','hz_queue_delete'))=6
    RETURNING v;`;
}

// Any new tail page (including duplicate-only arrivals) or credential
// snapshot invalidates the transition check. Recovery has its own checkpoint.
function identityCheckpoint(db) {
  return digest(JSON.stringify(["history","history_tail","keys"].map(k => setting(db, k))));
}

function freshRoster(db) {
  const age = Date.now() - Number(setting(db, "keys_at"));
  return age >= 0 && age < 600_000;
}

function requireContinuity(db) {
  requireThat(freshRoster(db) && setting(db, "approved_roster") && setting(db, "continuity") === identityCheckpoint(db),
    "identity_continuity_required");
}

export function verifyContinuity(db, file, sha256) {
  return transaction(db, () => {
    requireThat(setting(db, "history") && !setting(db, "promoted") && !setting(db, "handoff") &&
      setting(db, "intake") !== "live" && freshRoster(db), "need_fresh_identity_snapshot");
    const { people, result } = checkContinuity(db, file, sha256);
    if (result.ok) set(db, "approved_roster", JSON.stringify([...people]));
    set(db, "continuity", result.ok ? identityCheckpoint(db) : "");
    audit(db, "continuity", result);
    return result;
  });
}

// An operator supplies the independently witnessed live tip before BEGIN IMMEDIATE.
// verifyHistory allows a prefix. A writer must resume at exactly the witnessed tip.
function requireLiveHead(db, action, args) {
  const [seq, hash] = args;
  const tip = receiptHead(db);
  requireThat(args.length === 2 && Number.isSafeInteger(tip.seq) && tip.seq >= 0 &&
    seq === String(tip.seq) && hash === tip.hash && /^[a-f0-9]{64}$/.test(hash), "live_head_mismatch");
  audit(db, "live_head", { action, seq: tip.seq, hash: tip.hash });
}

// Do the large comparison before taking the write lock. Only the importer can
// append to hz_imports. Activation checks the row count and final import digest
// again under the lock, so a concurrent import cannot slip past the comparison.
function verifyInventory(db, path, sha256) {
  const reader = openReader(db.location());
  try { return coverage(reader, path, sha256); }
  finally { reader.close(); }
}

export function control(db, action, args = []) {
  const inventory = action === "activate" && args.length >= 5 && !setting(db, "activated")
    ? verifyInventory(db, args[3], args[4]) : null;
  return transaction(db, () => {
    const [arg] = args;
    switch (action) {
      case "worker": register(db, JSON.parse(readFileSync(arg, "utf8"))); return;
      case "revoke":
        requireThat(db.prepare("UPDATE hz_workers SET revoked_at=? WHERE worker=? AND revoked_at IS NULL")
          .run(new Date().toISOString(), arg).changes);
        // A replacement fleet must pass activation before it can claim work.
        if (setting(db, "pool") === "live" && !db.prepare("SELECT 1 FROM hz_workers WHERE revoked_at IS NULL").get())
          set(db, "pool", "paused");
        break;
      case "retry":
        requireThat(db.prepare(`UPDATE sub_queue SET state='queued',attempts=0,reason=NULL,updated_at=?
          WHERE seq=? AND state='quarantined' AND seq IN (SELECT seq FROM hz_pending)`)
          .run(new Date().toISOString(), Number(arg)).changes);
        // Imported quarantines released their claims on the old writer.
        db.prepare(`INSERT INTO sub_taken(sha256,path,seq,handle)
          SELECT sha256,path,seq,handle FROM sub_receipts WHERE seq=?
          ON CONFLICT(sha256,path) DO NOTHING`).run(Number(arg));
        // Discard the first vote. Keeping the pin records that this filing
        // must still pass two independent checks, even after another retry.
        db.prepare("UPDATE hz_pending SET ready=0,second=NULL WHERE seq=?").run(Number(arg));
        break;
      case "pause": set(db, "pool", "paused"); break;
      case "stop-intake":
        set(db, "intake", "paused");
        db.exec("DELETE FROM hz_settings WHERE k IN ('handoff','continuity')");
        break;
      case "intake": {
        checkHolders(db);
        const history = JSON.parse(setting(db,"history") ?? "null");
        requireThat(history && history.seq === Number(arg) && history.hash === args[1] &&
          setting(db, "catalogue") && setting(db, "keys") && !setting(db, "loading"), "handoff_incomplete");
        if (setting(db,"promoted")) {
          requireThat(setting(db,"promoted") === history.seq+":"+history.hash, "handoff_incomplete");
          requireLiveHead(db, action, args.slice(2));
        } else {
          requireThat(args.length === 2 && !setting(db,"activated"), "handoff_incomplete");
          requireContinuity(db);
          set(db,"handoff",history.seq+":"+history.hash);
        }
        set(db,"intake","live");
        break;
      }
      case "activate":
        checkHolders(db);
        requireThat(setting(db,"intake") === "live" && !setting(db,"handoff") && setting(db,"pr") && setting(db,"reviews") &&
          !setting(db,"loading") && !db.prepare("SELECT 1 FROM sub_meta WHERE k='accept_kill'").get() &&
          db.prepare(`SELECT count(*) FROM hz_workers WHERE revoked_at IS NULL
            HAVING count(*)>=2 AND count(DISTINCT image)=1`).get() &&
          !db.prepare("SELECT 1 FROM sub_queue WHERE reason='verification disagreement' AND state='quarantined'").get(),
          "activation_blocked");
        // Check the final pending authors under the same write lock as activation.
        // Recovery of a previously activated pool does not repeat the migration.
        if (setting(db, "activated") === "1") {
          requireLiveHead(db, action, args);
        } else {
          // A promoted writer can be backed up during the initial PR import.
          if (db.prepare("SELECT 1 FROM hz_audit WHERE action='backup_paused' LIMIT 1").get())
            requireLiveHead(db, action, args.slice(5));
          else requireThat(args.length === 5, "identity_continuity_required");
          requireThat(inventory && inventory.rows === db.prepare("SELECT count(*) n FROM hz_imports").get().n,
            "need_full_inventory_and_digest");
          const [file, sha256, pr] = args;
          requireThat(setting(db, "promoted") && setting(db, "approved_roster") &&
            pr === setting(db, "pr") && freshRoster(db), "identity_continuity_required");
          const { people, result } = checkContinuity(db, file, sha256);
          const approved = JSON.parse(setting(db, "approved_roster"));
          requireThat(approved.every(([id, handle]) => people.get(id) === handle), "approved_roster_shrank");
          requireThat(result.ok && freshRoster(db), "identity_continuity_required");
          audit(db, "activation_continuity", { ...result, inventory, pr, keys: setting(db, "keys") });
        }
        set(db,"activated","1");
        set(db,"pool","live");
        break;
      default: throw Error("unknown operator action");
    }
    audit(db,action,action === "activate" ? {} : { arg });
  });
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  process.umask(0o077);
  const [path,action,...args] = process.argv.slice(2);
  const readOnly = ["verify","coverage","links","fence","statements","statement-file"].includes(action);
  const svc = readOnly ? inspect(path) : await open(path, action === "init");
  const { db, store } = svc;
  try {
    if (readOnly) requireThat(db.prepare("SELECT 1 FROM sqlite_schema WHERE name='hz_settings'").get(), "initialize_first");
    if (action === "fence") console.log(fence(db));
    else if (action === "statements") {
      for (const row of db.prepare(`SELECT seq,handle,path,sha256 FROM sub_queue
        JOIN sub_receipts USING(seq) WHERE state='review' ORDER BY seq`).iterate())
        console.log(JSON.stringify(row));
    } else if (action === "statement-file") {
      const row = db.prepare(`SELECT r.sha256,b.content FROM sub_queue q JOIN sub_receipts r USING(seq)
        JOIN sub_blobs b USING(sha256) WHERE q.state='review' AND q.seq=?`).get(Number(args[0]));
      requireThat(row && digest(row.content) === row.sha256, "statement_unavailable");
      process.stdout.write(row.content);
    } else if (action === "statement") {
      requireThat(args.length === 5);
      reviewStatement(db, Number(args[0]), ...args.slice(1));
    } else if (action === "key") {
      const [op, handle, id] = args;
      const owner = db.prepare("SELECT user_id AS userId,handle FROM hz_accounts WHERE handle=?").get(handle);
      requireThat(owner, "unknown_account");
      console.log(JSON.stringify(manageKeys(db, { action: op, ...owner, id })));
    } else if (action === "tail") {
      const { syncTail } = await import("./tail.mjs");
      await syncTail(db, ...args);
    } else if (action === "refresh-keys") {
      const result = replaceKeyRoster(db, args[0], args[1], true);
      console.log(JSON.stringify(result));
      if (result.conflicts) process.exitCode = 2;
    } else if (action === "continuity") {
      const result = verifyContinuity(db, ...args);
      console.log(JSON.stringify(result));
      if (!result.ok) process.exitCode = 1;
    } else if (action === "import") {
      console.log(await ingest(db, ...args));
    } else if (action === "history") {
      requireThat(args.length === 2 || args.length === 3 && args[2] === "final");
      await syncHistory(db, args[0], args[1], args[2] === "final");
    } else if (action === "verify") console.log(JSON.stringify(await verifyHistory(svc, Number(args[0]), args[1])));
    else if (action === "reviews") reviews(db, args);
    else if (action === "coverage") {
      requireThat(args.length === 2, "need_full_inventory_and_digest");
      console.log(JSON.stringify(coverage(db, ...args)));
    } else if (action === "links") {
      db.exec("BEGIN");
      requireThat(!setting(db,"loading"), "incomplete_import");
      for (const row of db.prepare("SELECT pr,head,path,seq,filed_at FROM hz_imports ORDER BY pr,path").iterate())
        console.log(JSON.stringify({ ...row, url: "https://lefttosolve.com/r/" + row.seq }));
      db.exec("ROLLBACK");
    } else if (action !== "init") control(db,action,args);
    if (!readOnly && !["key","continuity","refresh-keys"].includes(action)) console.log(JSON.stringify(await store.head()));
  } finally { db.close(); }
}
