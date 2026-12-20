// Offline rollout gate. All input databases are read-only. Only a fresh
// private copy may be served to the trial workers.
import { verify } from "node:crypto";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { join } from "node:path";
import { backup, DatabaseSync } from "node:sqlite";
import { pathToFileURL } from "node:url";
import { HANDLE_RE, PATH_RE } from "../../lib/submitcore.ts";
import { signingBytes } from "./pool.mjs";
import { transaction } from "./sqlite.mjs";
import { requireThat, set, setting } from "./store.mjs";

const hash = value => typeof value === "string" && /^[a-f0-9]{64}$/.test(value);
const phaseOK = phase => phase === "replay" || phase === "shadow";
const decision = result => result === "accept" || result === "reject";
const identity = ["phase", "seq", "path", "sha256", "catalogue"];

function index(rows) {
  const map = new Map();
  for (const row of rows) {
    requireThat(phaseOK(row?.phase) && Number.isSafeInteger(row.seq) && row.seq > 0 &&
      typeof row.path === "string" && PATH_RE.test(row.path) && hash(row.sha256) && hash(row.catalogue),
      "bad_identity");
    requireThat(!map.has(row.seq), "duplicate_receipt");
    map.set(row.seq, row);
  }
  return map;
}

export function compare(legacy, hetzner, reviews = []) {
  const old = index(legacy), current = index(hetzner), notes = index(reviews);
  const added = new Set(), failures = new Set(), differences = [], durations = [];
  const counts = { replay: { files: 0, differences: 0 }, shadow: { files: 0, differences: 0 } };
  requireThat(old.size === current.size, "unequal_coverage");
  for (const [seq, row] of old) {
    const next = current.get(seq);
    requireThat(identity.every(k => next?.[k] === row[k]), "input_mismatch_" + seq);
    requireThat(decision(row.result) && decision(next.result), "undecided_" + seq);
    const { phase, path, sha256, catalogue } = row;
    if (phase === "shadow") {
      requireThat(Number.isSafeInteger(next.elapsedMs) && next.elapsedMs >= 0, "missing_timing_" + seq);
      durations.push(next.elapsedMs);
    }
    const key = phase + "/" + path;
    if (next.result === "reject") requireThat(next.credit === null, "credit_on_rejection");
    else if (next.credit === "added") {
      requireThat(!added.has(key), "duplicate_first_credit");
      added.add(key);
    } else requireThat(next.credit === "modified" && path.startsWith("proofs/"), "bad_credit");
    counts[phase].files++;
    if (row.result === next.result) continue;
    counts[phase].differences++;
    const difference = { phase, seq, path, sha256, catalogue, legacy: row.result, hetzner: next.result };
    const note = notes.get(seq);
    if (note) {
      requireThat(Object.keys(difference).every(k => note[k] === difference[k]) &&
        [note.reviewer, note.reason].every(s => typeof s === "string" && s.trim()), "invalid_review_" + seq);
      notes.delete(seq);
    } else failures.add("unreviewed_difference");
    if (next.result === "accept") failures.add("wrong_acceptance");
    differences.push({ ...difference, reviewed: !!note });
  }
  requireThat(notes.size === 0, "stale_review");
  if (counts.replay.files < 5000) failures.add("short_replay");
  if (counts.replay.differences) failures.add("replay_mismatch");
  if (counts.shadow.files < 20000) failures.add("short_shadow");
  if (counts.shadow.differences * 1000 > counts.shadow.files) failures.add("shadow_below_99.9_percent");
  durations.sort((a, b) => a - b);
  counts.shadow.p95Ms = durations[Math.ceil(durations.length * 0.95) - 1] ?? null;
  if (counts.shadow.p95Ms >= 900_000) failures.add("slow_shadow");
  return { pass: !failures.size, ...counts, failures: [...failures], differences };
}

function cohort(db, phase, first, last) {
  requireThat(phaseOK(phase) && Number.isSafeInteger(first) && Number.isSafeInteger(last) &&
    first > 0 && last >= first, "bad_range");
  const rows = db.prepare(`SELECT r.seq,r.path,r.sha256,r.handle,q.state,q.reason,q.credit,q.updated_at
    FROM sub_receipts r JOIN sub_queue q ON r.seq=q.seq AND r.submission=q.submission
    JOIN sub_submissions s ON s.id=r.submission WHERE s.state='live'
    AND r.seq BETWEEN ? AND ? ORDER BY r.seq`).all(first, last);
  requireThat(rows.length === last - first + 1, "incomplete_range");
  return rows;
}

function legacyDecision(row) {
  if (["landed", "accepted"].includes(row.state)) return "accept";
  requireThat(row.state === "rejected", "undecided_" + row.seq);
  return "reject";
}

export async function prepare(source, directory, phase, first, last) {
  const dir = mkdtempSync(join(directory, "parity-")), copy = join(dir, "trial.sqlite");
  try {
    const original = new DatabaseSync(source, { readOnly: true });
    try { await backup(original, copy, { rate: 512 }); } finally { original.close(); }
    const db = new DatabaseSync(copy);
    try {
      transaction(db, () => {
        requireThat(setting(db, "history_stage") && hash(setting(db, "catalogue")) && setting(db, "reviews") &&
          !["loading", "activated", "intake", "history", "parity"].some(k => setting(db, k)) &&
          !db.prepare(`SELECT 1 FROM hz_attempts UNION ALL SELECT 1 FROM hz_credit
            UNION ALL SELECT 1 FROM hz_catalogue WHERE generation<>0 LIMIT 1`).get(), "need_offline_stage");
        for (const row of cohort(db, phase, first, last)) {
          if (phase === "replay") legacyDecision(row);
          else requireThat(row.state === "queued", "shadow_requires_queued_" + row.seq);
        }
        // Never allow enrolment credentials, live intake or a credit sender
        // in a trial. Keep only the selected receipts eligible for claims.
        db.exec(`DELETE FROM hz_workers; DELETE FROM hz_keys; DELETE FROM hz_pending;
          DELETE FROM sub_taken; DELETE FROM sub_queue;
          CREATE TRIGGER parity_no_intake BEFORE INSERT ON hz_settings
            WHEN NEW.k='intake' AND NEW.v='live' BEGIN SELECT RAISE(ABORT,'trial'); END;
          CREATE TRIGGER parity_no_reopen BEFORE UPDATE ON hz_settings
            WHEN NEW.k='intake' AND NEW.v='live' BEGIN SELECT RAISE(ABORT,'trial'); END;
          CREATE TRIGGER parity_no_delivery BEFORE UPDATE ON hz_credit
            BEGIN SELECT RAISE(ABORT,'trial'); END;`);
        if (phase === "replay") {
          // Each historical check sees precisely generation zero. Keep the
          // resulting publication evidence apart from the frozen inputs.
          db.exec(`CREATE TABLE parity_publications(seq INTEGER PRIMARY KEY,path TEXT,sha256 TEXT,generation INTEGER);
            CREATE TRIGGER parity_freeze AFTER INSERT ON hz_catalogue BEGIN
              INSERT INTO parity_publications VALUES(NEW.seq,NEW.path,NEW.sha256,NEW.generation);
              DELETE FROM hz_catalogue WHERE id=NEW.id;
            END;`);
        }
        db.prepare(`INSERT INTO sub_queue(seq,submission,state,updated_at)
          SELECT seq,submission,'queued',received_at FROM sub_receipts WHERE seq BETWEEN ? AND ?`).run(first, last);
        set(db, "parity", JSON.stringify({ phase, first, last }));
        set(db, "pool", "live");
        set(db, "intake", "paused");
      });
    } finally { db.close(); }
    return copy;
  } catch (error) {
    rmSync(dir, { recursive: true, force: true });
    throw error;
  }
}

function evidence(db, phase) {
  // A recheck invalidates the earlier sign-off. Scan once per export, keeping
  // the latest operation rather than searching the audit log for each row.
  const reviews = new Map();
  for (const { detail } of db.prepare("SELECT detail FROM hz_audit WHERE action='statement_review' ORDER BY id").iterate()) {
    const note = JSON.parse(detail);
    reviews.set(note.seq, note);
  }
  const attempts = db.prepare(`SELECT a.*,w.public_key,w.image AS registered_image,
    (SELECT min(started) FROM hz_attempts WHERE seq=a.seq) AS first_claim
    FROM hz_attempts a JOIN hz_workers w USING(worker)
    WHERE a.seq=? ORDER BY a.rowid DESC LIMIT 1`);
  const published = db.prepare(`SELECT p.*,c.status,c.user_id,c.delivered_at,c.attempts,a.handle,
    EXISTS(SELECT 1 FROM hz_catalogue h WHERE h.path=p.path AND h.generation<p.generation) AS prior
    FROM ${phase === "replay" ? "parity_publications" : "hz_catalogue"} p
    LEFT JOIN hz_credit c USING(seq) LEFT JOIN hz_accounts a USING(user_id) WHERE p.seq=?`);
  const credit = db.prepare("SELECT 1 FROM hz_credit WHERE seq=?");
  return row => {
    const vote = attempts.get(row.seq);
    requireThat(vote && decision(vote.result) && vote.image === vote.registered_image &&
      (phase !== "replay" || vote.generation === 0) &&
      verify(null, signingBytes({ ...vote, path: row.path, sha256: row.sha256 }, vote.result, vote.reason),
        vote.public_key, Buffer.from(vote.signature ?? "", "base64")), "bad_verdict_" + row.seq);
    const elapsedMs = Date.parse(row.updated_at) - vote.first_claim;
    requireThat(Number.isSafeInteger(elapsedMs) && elapsedMs >= 0, "bad_timing_" + row.seq);
    const statement = row.path.startsWith("statements/");
    const declined = row.state === "rejected" && row.reason === "translation declined by reviewer";
    if (declined || (statement && row.state === "accepted")) {
      const review = reviews.get(row.seq);
      requireThat(statement && vote.result === "accept" && review?.sha256 === row.sha256 &&
        review.decision === (declined ? "reject" : "approve") &&
        typeof review.reviewer === "string" && HANDLE_RE.test(review.reviewer) &&
        review.reviewer.toLowerCase() !== row.handle.toLowerCase() &&
        typeof review.reference === "string" && review.reference.trim(), "bad_statement_review_" + row.seq);
    }
    const p = published.get(row.seq);
    if (row.state === "accepted") {
      requireThat(vote.result === "accept" && p?.path === row.path && p.sha256 === row.sha256 &&
        row.credit === "owed" && p.handle?.toLowerCase() === row.handle.toLowerCase() &&
        p.status === (p.prior ? "modified" : "added") && p.delivered_at === null && p.attempts === 0,
        "bad_publication_" + row.seq);
      return { result: "accept", credit: p.status, elapsedMs };
    }
    requireThat(row.state === "rejected" && !p && !row.credit && !credit.get(row.seq) &&
      (vote.result === "reject" || declined || ["already_accepted", "too_many_reductions"].includes(row.reason)),
      "bad_rejection_" + row.seq);
    return { result: "reject", credit: null, elapsedMs };
  };
}

// Read the entire range under one snapshot. Do not output a partial file
// when a claim, missing signature, or failed credit check blocks export.
export function results(file, legacy = null) {
  const db = new DatabaseSync(file, { readOnly: true });
  try {
    db.exec("BEGIN");
    const { phase, first, last } = legacy ?? JSON.parse(setting(db, "parity") ?? "{}");
    const catalogue = legacy ? legacy.catalogue : setting(db, "catalogue");
    requireThat(hash(catalogue), "invalid_catalogue");
    const rows = cohort(db, phase, first, last);
    if (!legacy) requireThat(setting(db, "intake") === "paused" && setting(db, "pool") !== "halted" &&
      !db.prepare("SELECT 1 FROM hz_pending LIMIT 1").get(), "trial_incomplete");
    const verdict = legacy ? row => ({ result: legacyDecision(row) }) : evidence(db, phase);
    return rows.map(row => ({ phase, seq: row.seq, path: row.path, sha256: row.sha256, catalogue, ...verdict(row) }));
  } finally { db.close(); }
}

function read(file) {
  return readFileSync(file, "utf8").split(/\r?\n/).filter(Boolean).map(line => JSON.parse(line));
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  process.umask(0o077);
  try {
    const [action, ...args] = process.argv.slice(2);
    const [file, phase, first, last, catalogue] = args;
    if (action === "compare" && [2,3].includes(args.length)) {
      const report = compare(...args.map(read));
      console.log(JSON.stringify(report));
      if (!report.pass) process.exitCode = 1;
    } else if (action === "prepare" && args.length === 5) {
      const [source, directory, mode, start, end] = args;
      console.log(await prepare(source, directory, mode, Number(start), Number(end)));
    } else if (action === "legacy" && args.length === 5 || action === "hetzner" && args.length === 1) {
      const legacy = action === "legacy" ? { phase, first: Number(first), last: Number(last), catalogue } : null;
      for (const row of results(file, legacy)) console.log(JSON.stringify(row));
    } else throw Error("see docs/hetzner-parity.md for command arguments");
  } catch (error) {
    console.error(error.message);
    process.exitCode = 2;
  }
}
