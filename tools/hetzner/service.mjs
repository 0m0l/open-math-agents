/** Standalone submission API. Run behind an HTTPS reverse proxy on the same host. */
import { statfsSync } from "node:fs";
import { createServer } from "node:http";
import { timingSafeEqual } from "node:crypto";
import { pathToFileURL } from "node:url";
import { Readable } from "node:stream";
import { finished } from "node:stream/promises";
import { acceptSubmission, parseSshSig, HANDLE_RE, PATH_RE, PROTOCOL, readLimited, receiptLine, SUBMIT_BODY_MAX } from "../../lib/submitcore.ts";
import { HANDLE_CAP, SITE_HOLD_MS, SUBMIT_HOLD_MS, SUBMIT_HOURS } from "../../lib/taken-core.ts";
import { MAX_IN_FLIGHT, audit, set, digest, entry, generation, manageKeys, keysCurrent, open, Refusal, requireThat, setting, siteKey, sshKeys } from "./store.mjs";
import { transaction } from "./sqlite.mjs";
import { attribution } from "./provenance.mjs";
import { authenticate, pool } from "./pool.mjs";

function json(value, status = 200, headers = {}) {
  return Response.json(value, { status, headers: {
    "cache-control": "no-store", ...headers,
    ...([429, 503, 507].includes(status) ? { "retry-after": "30" } : {}),
  } });
}
async function read(req, limit = 4096) {
  const raw = await readLimited(req, limit);
  requireThat(raw !== null, "too_large", 413);
  let body;
  try { body = JSON.parse(raw); } catch { throw new Refusal(400, "bad_request"); }
  requireThat(body && typeof body === "object" && !Array.isArray(body));
  return body;
}
function integer(s) {
  requireThat(/^\d+$/.test(s) && Number.isSafeInteger(Number(s)));
  return Number(s);
}
function catalogue(db, query) {
  const current = generation(db), gen = integer(query.get("generation") ?? current);
  requireThat(gen <= current, "future_generation");
  if (query.has("path")) {
    const path = query.get("path");
    requireThat(PATH_RE.test(path));
    const row = entry(db, path, gen);
    if (row && query.get("source") === "1") {
      // Resolve the moving name once. Only immutable, published bytes are cacheable.
      return new Response(null, { status: 302, headers: {
        location: "/api/files/" + row.sha256, "cache-control": "no-store",
      } });
    }
    return row ? json({ ...row, ...attribution(db,path,gen) }) : json({ error: "not_found" }, 404);
  }
  // An immutable change stream. Replay to a given generation to get the snapshot.
  const after = integer(query.get("after") ?? 0), since = integer(query.get("since") ?? 0);
  // Catalogue IDs increase with generation (the seed precedes all publications).
  // Bound the rowid walk first. Ordering a generation range by id otherwise
  // sorts the remaining catalogue on every page, including every seed row.
  const boundary = db.prepare("SELECT id FROM hz_catalogue WHERE generation<=? ORDER BY generation DESC,id DESC LIMIT 1");
  const start = query.has("since") ? Math.max(after, boundary.get(since)?.id ?? 0) : after;
  const end = boundary.get(gen)?.id ?? 0;
  const rows = db.prepare(`SELECT c.id,c.path,c.sha256,c.generation,c.seq,b.git_blob AS gitBlob
    FROM hz_catalogue c NOT INDEXED CROSS JOIN sub_blobs b USING(sha256)
    WHERE c.id>? AND c.id<=? AND c.generation<=? AND c.generation>? AND (?=0 OR c.path NOT LIKE 'proofs/%')
    ORDER BY c.id LIMIT 501`).all(start, end, gen, query.has("since") ? since : -1, Number(query.get("library") === "1"));
  return json({ generation: gen, entries: rows.slice(0, 500), next: rows.length > 500 ? rows[499].id : null });
}
// Private Desk lookup only. Exclude the asker's own filings before taking the
// first per author. The Desk applies its event caps locally, with no second RPC.
// Age follows the original filing, including PRs imported much later.
function proofHolds(db, paths, by = "") {
  requireThat(Array.isArray(paths) && paths.length <= 200 &&
    paths.every(p => typeof p === "string" && PATH_RE.test(p) && p.startsWith("proofs/")) &&
    typeof by === "string" && (!by || HANDLE_RE.test(by)));
  // Count every indexed pending row before any filtering, including own
  // filings, repeated authors and quarantine. One extra sentinel detects
  // exhaustion without ever presenting a partial set as a complete answer.
  const first = db.prepare(`SELECT p.seq,r.handle,p.filed_at AS receivedAt,q.state
    FROM hz_pending p INDEXED BY hz_path LEFT JOIN sub_receipts r USING(seq)
    LEFT JOIN sub_queue q USING(seq) WHERE p.path=? AND p.filed_at>=?
    ORDER BY p.filed_at,p.site_rank,p.seq LIMIT ?`);
  const gen = generation(db), since = new Date(Date.now() - SITE_HOLD_MS).toISOString();
  const accepted = [], window = {};
  let visits = 4096, remaining = 2000;
  for (const path of new Set(paths)) {
    if (entry(db, path, gen)) { accepted.push(path); continue; }
    const seen = new Set(), rows = [];
    for (const { seq, handle, receivedAt, state } of first.iterate(path, since, visits)) {
      requireThat(--visits > 0 && handle && state, "desk_busy", 503);
      const author = handle.toLowerCase();
      if ((state !== "queued" && state !== "claimed") || author === by.toLowerCase() || seen.has(author)) continue;
      requireThat(remaining-- > 0, "desk_busy", 503);
      seen.add(author);
      rows.push({ seq, handle, receivedAt });
    }
    if (rows.length) window[path] = rows;
  }
  return { accepted, window };
}

function status(db, paths, by = "", filedSince = "") {
  requireThat(Array.isArray(paths) && paths.length <= 200 && paths.every(p => typeof p === "string" && PATH_RE.test(p))
    && typeof by === "string" && (!by || HANDLE_RE.test(by)));
  const first = db.prepare(`SELECT p.seq,r.handle,p.filed_at AS receivedAt
    FROM hz_pending p JOIN sub_receipts r USING(seq)
    WHERE p.path=? AND p.filed_at>=? AND r.handle!=? COLLATE NOCASE ORDER BY p.filed_at,p.site_rank,p.seq LIMIT 1`);
  const accepted = [], earliest = {};
  // Keep the existing desk abuse limit on provisional holds. Accepted work
  // is authoritative regardless of the contributor's filing volume.
  const since = new Date(Date.now() - SUBMIT_HOURS * 3600_000).toISOString();
  const cap = filedSince && db.prepare(`SELECT 1 FROM sub_submissions s JOIN sub_receipts r ON s.id=r.submission
    WHERE s.handle=? COLLATE NOCASE AND s.received_at>=? GROUP BY r.path LIMIT 1 OFFSET ?`);
  const over = new Map();
  const gen = generation(db);
  for (const path of paths) {
    if (entry(db, path, gen)) accepted.push(path);
    const row = first.get(path, filedSince, by);
    if (row && !cap) earliest[path] = row;
    else if (row) {
      if (!over.has(row.handle)) over.set(row.handle, cap.get(row.handle, since, HANDLE_CAP));
      if (!over.get(row.handle)) earliest[path] = row;
    }
  }
  return { enabled: true, live: true, accepted, earliest };
}
function publishedBody(db, sha) {
  return !!db.prepare("SELECT 1 FROM hz_catalogue WHERE sha256=?").get(sha);
}
function file(db, sha, auth) {
  const published = publishedBody(db, sha);
  if (!published) {
    if (!auth) return json({ error: "not_found" }, 404);
    const w = authenticate(db, auth);
    requireThat(db.prepare(`SELECT 1 FROM hz_attempts a JOIN sub_receipts r USING(seq)
      WHERE a.worker=? AND a.result IS NULL AND a.until>? AND r.sha256=?`).get(w.worker, Date.now(), sha), "not_found", 404);
  }
  const b = db.prepare("SELECT content FROM sub_blobs WHERE sha256=?").get(sha);
  requireThat(b && digest(b.content) === sha, "body_unavailable", 503);
  return new Response(b.content, { headers: {
    "content-type": "text/plain; charset=utf-8", "x-content-type-options": "nosniff",
    "cache-control": published ? "public, max-age=31536000, immutable" : "private, no-store",
    "content-security-policy": "default-src 'none'; sandbox", etag: '"' + sha + '"',
  } });
}
async function receipt(db, store, seq) {
  const [r] = await store.receiptsAfter(seq - 1, 1);
  if (!r || r.seq !== seq) return json({ error: "no_such_receipt" }, 404);
  const q = db.prepare("SELECT state,reason,landed_sha AS landed,credit FROM sub_queue WHERE seq=?").get(seq);
  const origin = db.prepare("SELECT pr,head,filed_at AS filedAt FROM hz_imports WHERE seq=?").get(seq);
  const verdicts = db.prepare(`SELECT a.worker,a.lease,a.generation,a.image,a.result,a.reason,a.signature,w.public_key AS publicKey
    FROM hz_attempts a JOIN hz_workers w USING(worker)
    WHERE seq=? AND signature IS NOT NULL AND result IN ('accept','reject') ORDER BY started`).all(seq);
  const revision = q?.state === "accepted" && db.prepare("SELECT generation FROM hz_catalogue WHERE seq=?").get(seq);
  return json({ ...r, ...q, ...(revision ? { ...revision, ...attribution(db,r.path,revision.generation) } : {}), origin, verdicts, line: receiptLine(r), submission: "/api/submissions/" + r.submission,
    // Superseded legacy acceptances can exist only in the private archive.
    ...(q?.state === "accepted" && publishedBody(db, r.sha256) ? { file: "/api/files/" + r.sha256 } : {}) },
    200, { "access-control-allow-origin": "*" });
}

// The old ingress authenticates this request only AFTER reading the fence
// from the primary. A GET /api/submit through it suffices to finish handoff.
function promote(db, req, secret) {
  const key = req.headers.get("x-oma-handoff");
  requireThat(/^[a-f0-9]{64}$/.test(secret ?? "") && /^[a-f0-9]{64}$/.test(key ?? "") &&
    timingSafeEqual(Buffer.from(key), Buffer.from(secret)), "handoff_pending", 503);
  transaction(db, () => {
    const checkpoint = setting(db, "handoff");
    if (!checkpoint) return;
    requireThat(setting(db, "intake") === "live" && checkpoint === req.headers.get("x-oma-checkpoint"),
      "handoff_pending", 503);
    db.exec("DELETE FROM hz_settings WHERE k='handoff'");
    set(db, "promoted", checkpoint);
    audit(db, "promote", { checkpoint });
  });
}

// Connection-local so offline history import can run on a separate connection.
// Recheck the pause switch and the exact credential under the write lock.
function guardWrites(db) {
  db.function("keys_current", handle => Number(keysCurrent(db, handle)));
  db.function("ssh_credential", signature => Buffer.from(parseSshSig(signature).publicKey).toString("base64"));
  db.exec(`CREATE TEMP TRIGGER IF NOT EXISTS require_live_key BEFORE INSERT ON main.sub_submissions
    WHEN NEW.key_type != 'github-pr-v1' BEGIN
    SELECT RAISE(ABORT,'intake paused') WHERE
      NOT EXISTS(SELECT 1 FROM hz_settings WHERE k='intake' AND v='live')
      OR EXISTS(SELECT 1 FROM hz_settings WHERE k='handoff');
    SELECT RAISE(ABORT,'key revoked') WHERE NOT EXISTS(
      SELECT 1 FROM hz_keys k JOIN hz_accounts a USING(user_id)
      WHERE a.handle=NEW.handle AND k.revoked_at IS NULL AND CASE NEW.key_type
        WHEN 'site-key-v1' THEN k.type='site' AND NEW.signature='site-key-v1 ' || k.id
        ELSE k.type='ssh' AND keys_current(NEW.handle) AND k.credential=ssh_credential(NEW.signature) END);
  END`);
  // The public seed has no receipt that existing clients could acknowledge.
  // ReceiptStore inserts each live claim before its single queue insert. Record
  // a real terminal receipt instead, so no work, claim or credit survives.
  db.exec(`CREATE TEMP TRIGGER IF NOT EXISTS reject_seed_copy BEFORE INSERT ON main.sub_queue
    WHEN NEW.state='queued' AND EXISTS(
      SELECT 1 FROM sub_taken t CROSS JOIN hz_catalogue c ON c.path=t.path AND c.generation=0
      WHERE t.seq=NEW.seq AND c.sha256=t.sha256)
    BEGIN
      INSERT INTO sub_queue(seq,submission,state,reason,updated_at)
        VALUES(NEW.seq,NEW.submission,'rejected','already_accepted',NEW.updated_at);
      DELETE FROM sub_taken WHERE seq=NEW.seq;
      SELECT RAISE(IGNORE);
    END`);
}

export function handler({ db, store }, { enrollmentKey, handoffKey, dbMaxBytes = 500_000_000_000,
  siteBytesPerDay = 20_000_000_000, reserveBytes = 4 * 1024 ** 3 } = {}) {
  requireThat([dbMaxBytes, siteBytesPerDay, reserveBytes].every(n => Number.isSafeInteger(n) && n > 0));
  // Logical DB quotas do not account for WAL growth, backups or other files.
  // Leave room for in-flight payloads in the WAL and their checkpoint.
  const pathOnDisk = db.location();
  const minimum = reserveBytes + 2 * MAX_IN_FLIGHT * SUBMIT_BODY_MAX;
  const hasSpace = () => {
    if (!pathOnDisk) return true; // In-memory tests
    const { bavail, bsize } = statfsSync(pathOnDisk);
    return bavail * bsize > minimum;
  };
  guardWrites(db);
  const keys = async handle => sshKeys(db, handle);
  return async req => {
    try {
      const { pathname: path, searchParams: query } = new URL(req.url);
      const auth = req.headers.get("authorization");
      const live = setting(db, "intake") === "live";
      const armed = !!setting(db, "handoff");
      if (path === "/healthz") {
        const storageReady = hasSpace();
        const ready = live && !armed && storageReady;
        return json({ live: ready, armed, storageReady, pool: setting(db, "pool"),
          importing: setting(db, "loading_kind") ?? null, importedRows: Number(setting(db, "loading_rows") ?? 0),
          keysAt: Number(setting(db, "keys_at") ?? 0), head: await store.head() }, ready ? 200 : 503);
      }
      if (armed && path === "/api/submit") promote(db, req, handoffKey);
      if (req.method === "POST") {
        if (path === "/internal/keys" || path === "/internal/verify-key") {
          requireThat(/^[a-f0-9]{64}$/.test(enrollmentKey ?? "") && /^Bearer [a-f0-9]{64}$/.test(auth ?? "") &&
            timingSafeEqual(Buffer.from(auth.slice(7)), Buffer.from(enrollmentKey)), "unauthorized", 401);
          if (path === "/internal/verify-key") {
            const { handle, publicKey } = await read(req, 8192);
            requireThat(typeof handle === "string" && HANDLE_RE.test(handle) &&
              typeof publicKey === "string" && publicKey.length > 0 &&
              Buffer.from(publicKey, "base64").toString("base64") === publicKey);
            const current = await keys(handle);
            requireThat(current, "keys_unavailable", 503);
            const registered = current.some(key => key.toString("base64") === publicKey);
            return json({ registered });
          }
          return json(manageKeys(db, await read(req)));
        }
        if (path === "/api/catalogue/status") {
          const { paths, by, deskProofs } = await read(req, 50_000);
          // Promotion starts live intake before the backlog has been reconciled.
          // Pin the activation check and the queried rows to one read snapshot.
          db.exec("BEGIN");
          try {
            const deskReady = setting(db, "activated") === "1" && setting(db, "intake") === "live" &&
              !setting(db, "handoff") && !setting(db, "loading");
            // Ignore expired holds here. Public priority still includes the full backlog.
            const rows = deskProofs === true ? proofHolds(db, paths, by)
              : status(db, paths, by, new Date(Date.now() - SUBMIT_HOLD_MS).toISOString());
            return json({ ...rows, deskReady });
          } finally { db.exec("ROLLBACK"); }
        }
        const action = /^\/api\/pool\/(claim|renew|verdict|release)$/.exec(path);
        if (action) return json(pool(db, auth, action[1], await read(req)));
        requireThat(path === "/api/submit", "not_found", 404);
        requireThat(live, "intake_paused", 503);
        requireThat(hasSpace(), "storage_pressure", 503);
        const body = await read(req, SUBMIT_BODY_MAX);
        if (body.files && typeof body.files === "object") {
          for (const content of Object.values(body.files)) {
            requireThat(typeof content === "string" && content.isWellFormed() && !content.includes("\0"), "invalid_text");
          }
        }
        const { status: code, ...answer } = await acceptSubmission(store, keys, body, new Date(), {
          live, dbMaxBytes, siteBytesPerDay, siteKey: auth ? siteKey(db, auth) : undefined,
        });
        if (answer.error === "key_not_on_github") return json({ error: "unregistered_key",
          hint: "The signing key does not match the current account snapshot." }, 401);
        return json(answer, code);
      }
      requireThat(req.method === "GET", "method_not_allowed", 405);
      const body = /^\/api\/files\/([a-f0-9]{64})$/.exec(path);
      if (body) return file(db, body[1], auth);
      if (path === "/api/catalogue") return catalogue(db, query);
      if (path === "/api/submit") return json({
        ...(auth ? { authenticatedHandle: siteKey(db, auth).handle } : {}),
        enabled: live, mode: live ? "live" : "paused", manifest: PROTOCOL.manifest,
        limits: { ...PROTOCOL.limits, dbMaxBytes, siteBytesPerDay }, paths: PROTOCOL.paths,
        sign: "Sign with a registered SSH key in namespace lefttosolve-submit, or use Authorization Bearer with a submit-only key and an empty signature.",
        post: PROTOCOL.post, receiptLog: PROTOCOL.receipts, rejected: PROTOCOL.rejected,
        // Existing clients and monitors read these fields on both sides of the handoff.
        receipts: { open: live, closed: !live, head: await store.head() },
        status: "GET /r/<seq> or /api/submissions/<id>",
      });
      const imported = /^\/api\/imports\/([1-9]\d*)$/.exec(path);
      if (imported) {
        const pr = integer(imported[1]);
        db.exec("BEGIN");
        try {
          if (setting(db,"loading")) return json({ error: "incomplete_import" },503);
          const rows = db.prepare(`SELECT i.path,i.seq,i.head,i.filed_at AS filedAt,r.handle,r.received_at AS receivedAt,
            q.state,q.reason FROM hz_imports i JOIN sub_receipts r USING(seq) JOIN sub_queue q USING(seq)
            WHERE i.pr=? ORDER BY i.seq`).all(pr);
          return rows.length ? json({ pr, receipts: rows.map(r => ({ ...r, url: "/r/" + r.seq })) })
            : json({ error: "not_found" }, 404);
        } finally { db.exec("ROLLBACK"); }
      }
      if (path === "/api/history") {
        const handle = query.get("handle");
        requireThat(handle && HANDLE_RE.test(handle));
        const rows = db.prepare(`SELECT r.seq,r.path,r.received_at AS receivedAt,q.state,q.reason
          FROM sub_receipts r JOIN sub_queue q USING(seq) WHERE r.handle=? COLLATE NOCASE
          ORDER BY r.seq DESC LIMIT 100`).all(handle);
        return json({ rows });
      }
      if (path === "/api/receipts") {
        const after = integer(query.get("after") ?? 0), limit = Math.max(1, Math.min(1000, integer(query.get("limit") ?? 500)));
        const rows = await store.receiptsAfter(after, limit);
        const head = await store.head();
        const full = rows.length === limit && rows.at(-1).seq < head.seq;
        return json({ head, receipts: rows.map(r => ({ seq: r.seq, entryHash: r.entryHash, line: receiptLine(r) })) },
          200, { "access-control-allow-origin": "*", "cache-control": full ? "public, max-age=3600" : "no-store" });
      }
      if (path === "/api/queue") {
        if (query.get("view") === "earliest") return json(status(db, (query.get("paths") ?? "").split(","), query.get("by") ?? ""));
        const counts = Object.fromEntries(db.prepare("SELECT state,n FROM hz_queue_counts WHERE n>0").all().map(row => [row.state, row.n]));
        return json({ enabled: true, live, counts, pool: setting(db,"pool"), generation: generation(db),
          oldest: db.prepare("SELECT min(filed_at) AS at FROM hz_pending").get().at,
          creditPending: db.prepare("SELECT n FROM hz_credit_count").get().n });
      }
      const sub = /^\/api\/submissions\/([a-f0-9]{24})$/.exec(path);
      if (sub) {
        const value = await store.submission(sub[1]);
        if (value) return json(value);
      }
      const r = /^\/r\/([1-9]\d*)$/.exec(path);
      if (r) return await receipt(db, store, integer(r[1]));
      return json({ error: "not_found" }, 404);
    } catch (e) {
      if (e instanceof Refusal) return json({ error: e.message }, e.status);
      console.error("submission service error", e.code ?? e.name);
      return json({ error: "temporarily_unavailable" }, 503);
    }
  };
}

export function server(handle) {
  let pending = 0;
  return createServer({ requestTimeout: 45_000, headersTimeout: 10_000 }, async (req, res) => {
    if (pending >= MAX_IN_FLIGHT) return res.writeHead(503, { connection: "close", "retry-after": "5" }).end();
    pending++;
    res.setTimeout(45_000, () => res.destroy());
    try {
      const request = new Request("http://localhost" + req.url, { method: req.method, headers: req.headers,
        ...(req.method === "POST" ? { body: Readable.toWeb(req), duplex: "half" } : {}) });
      const response = await handle(request);
      res.writeHead(response.status, Object.fromEntries(response.headers));
      res.end(Buffer.from(await response.arrayBuffer()));
      // A slow reader still owns a slot while the response is buffered.
      await finished(res, { cleanup: true });
    } catch {
      if (!res.headersSent) res.writeHead(400);
      res.end();
    } finally { pending--; }
  });
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  process.umask(0o077);
  const env = process.env;
  const svc = await open(process.argv[2]);
  const api = server(handler(svc, { enrollmentKey: env.OMA_ENROLLMENT_KEY, handoffKey: env.OMA_HANDOFF_KEY,
    reserveBytes: Number(env.HZ_RESERVE_BYTES || 4 * 1024 ** 3),
    dbMaxBytes: Number(env.HZ_DB_MAX_BYTES || 500_000_000_000),
    siteBytesPerDay: Number(env.HZ_SITE_BYTES_PER_DAY || 20_000_000_000) }));
  api.listen(Number(env.PORT || 8080), "127.0.0.1");
  for (const signal of ["SIGINT","SIGTERM"]) process.once(signal, () => api.close(() => svc.db.close()));
}
