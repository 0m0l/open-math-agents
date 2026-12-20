// Offline evidence of an existing submission path. A historical signature
// cannot establish that the contributor still has access to the private key.
import { closeSync, constants, fstatSync, openSync, readSync } from "node:fs";
import { HANDLE_RE, keyType, NAMESPACE, parseSshSig } from "../../lib/submitcore.ts";
import { digest, requireThat, setting } from "./store.mjs";

function readRoster(path, expected) {
  requireThat(typeof expected === "string" && /^[a-f0-9]{64}$/.test(expected), "checksum_mismatch");
  let fd, bytes;
  try {
    fd = openSync(path, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
    const stat = fstatSync(fd);
    if (!stat.isFile() || !stat.size || stat.size > 16 * 1024 * 1024) throw Error();
    bytes = Buffer.alloc(stat.size);
    if (readSync(fd, bytes) !== bytes.length || fstatSync(fd).size !== bytes.length) throw Error();
  } catch {
    requireThat(false, "invalid_active_roster");
  } finally { if (fd !== undefined) closeSync(fd); }
  requireThat(digest(bytes) === expected, "checksum_mismatch");
  const people = new Map(), handles = new Set();
  try {
    const text = new TextDecoder("utf-8", { fatal: true }).decode(bytes);
    if (!text.endsWith("\n")) throw Error();
    for (const line of text.slice(0,-1).split("\n")) {
      // Neither field allows commas. Reject repeated JSON members as well.
      if (line.length > 512 || line.split(",").length !== 2) throw Error();
      const { handle, userId } = JSON.parse(line);
      if (typeof handle !== "string" || !HANDLE_RE.test(handle) || !Number.isSafeInteger(userId) ||
          userId <= 0 || people.has(userId) || handles.has(handle.toLowerCase())) throw Error();
      people.set(userId, handle.toLowerCase());
      handles.add(handle.toLowerCase());
    }
  } catch { requireThat(false, "invalid_active_roster"); }
  return people;
}

function supported({ credential }) {
  // Algorithm screen only. The exact blob must also have passed the full
  // key, signature and manifest checks in history.mjs (including RSA size).
  try {
    return /^(ssh-ed25519|ssh-rsa|ecdsa-sha2-nistp(256|384|521))$/.test(keyType(Buffer.from(credential, "base64")));
  } catch { return false; }
}

function inspectRoster(db, people, sha256) {
  requireThat(setting(db,"history") || setting(db,"history_stage"), "need_verified_history");
  const account = db.prepare("SELECT 1 FROM hz_accounts WHERE user_id=? AND handle=?");
  const keys = db.prepare("SELECT credential FROM hz_keys WHERE user_id=? AND type='ssh' AND revoked_at IS NULL");
  const submissions = db.prepare(`SELECT key_type,signature FROM sub_submissions
    WHERE handle=? COLLATE NOCASE AND key_type NOT IN ('github-pr-v1','site-key-v1') ORDER BY received_at DESC`);
  function classify(userId, handle) {
    if (!account.get(userId, handle)) return "missing";
    const active = keys.all(userId);
    if (!active.length) return "empty";
    const usable = new Set(active.filter(supported).map(row => row.credential));
    if (!usable.size) return "unsupported";
    for (const row of submissions.iterate(handle)) {
      const sig = parseSshSig(row.signature);
      requireThat(sig.namespace === NAMESPACE && keyType(sig.publicKey) === row.key_type, "invalid_history_signer");
      if (usable.has(Buffer.from(sig.publicKey).toString("base64"))) return "matched";
    }
    return "unmatched";
  }
  const counts = { active: people.size, matched: 0, missing: 0, empty: 0, unsupported: 0,
    unmatched: 0, pendingAuthors: 0, omittedPending: 0 };
  for (const [id, handle] of people) counts[classify(id, handle)]++;
  for (const row of db.prepare(`SELECT DISTINCT p.user_id,lower(r.handle) AS handle
      FROM hz_pending p LEFT JOIN sub_receipts r USING(seq)`).iterate()) {
    counts.pendingAuthors++;
    if (people.get(row.user_id) !== row.handle) counts.omittedPending++;
  }
  return { ok: counts.matched === counts.active && counts.omittedPending === 0, sha256, ...counts };
}

export function checkContinuity(db, path, expectedSHA256) {
  const people = readRoster(path, expectedSHA256);
  const inspect = () => ({ people, result: inspectRoster(db, people, expectedSHA256) });
  if (db.isTransaction) return inspect();
  db.exec("BEGIN");
  try { return inspect(); }
  finally { db.exec("ROLLBACK"); }
}
