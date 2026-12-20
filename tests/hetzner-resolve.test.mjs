import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { generateKeyPairSync, sign } from "node:crypto";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";
import { gitBlobId } from "../lib/submitcore.ts";
import { control } from "../tools/hetzner/admin.mjs";
import { ingest } from "../tools/hetzner/import.mjs";
import { pool, register, signingBytes } from "../tools/hetzner/pool.mjs";
import { inspect, resolveTimeout } from "../tools/hetzner/resolve.mjs";
import { digest, open, random, set } from "../tools/hetzner/store.mjs";

const timeout = "resource_limit:lean_timeout", incident = "OPS-401";

async function setup(t) {
  const dir = mkdtempSync(join(tmpdir(), "oma-resolution-")), file = join(dir, "test.db");
  const { db, store } = await open(file, true);
  t.after(() => { db.close(); rmSync(dir, { recursive: true, force: true }); });
  // Two legacy submissions may have identical bytes. Rejecting the earlier one
  // must transfer its duplicate claim to the next filing and preserve priority.
  const content = "import Mathlib\n", gitBlob = await gitBlobId(Buffer.from(content));
  const data = [1, 2].map(pr => JSON.stringify({
    kind: "pr", handle: "sam" + pr, userId: pr, pr, head: "b".repeat(40),
    path: "proofs/a.lean", receivedAt: "2024-01-01T10:00:00.000Z", gitBlob, sha256: digest(content), content,
  }) + "\n").join("");
  const input = join(dir, "prs.ndjson");
  writeFileSync(input, data);
  set(db, "history", JSON.stringify(await store.head()));
  await ingest(db, "pr", input, digest(data));
  set(db, "pool", "live");
  const image = "sha256:" + random(32);
  let at = Date.now() - 86_400_000;
  function worker(name) {
    const { publicKey, privateKey } = generateKeyPairSync("ed25519");
    const token = random(32);
    register(db, { worker: name, tokenHash: digest(token), slots: 1, image,
      publicKey: publicKey.export({ type: "spki", format: "pem" }) });
    const run = (action, data, time) => pool(db, "Bearer " + token, action, data, time, () => true);
    return (reason = timeout, elapsed = true, result = "fault") => {
      const { job } = run("claim", {}, at);
      if (!job) return null;
      const { seq, lease } = job;
      if (elapsed) {
        for (const ms of [480_000, 960_000, 1440_000]) run("renew", { seq, lease }, at + ms);
        at += 1800_000;
      }
      const signature = sign(null, signingBytes(job, result, reason), privateKey).toString("base64");
      run("verdict", { seq, lease, result, reason, signature }, at);
      at += 600_000;
      return seq;
    };
  }
  const a = worker("hz1"), b = worker("hz2");
  const state = () => db.prepare("SELECT state FROM sub_queue WHERE seq=1").get().state;
  const retry = () => control(db, "retry", ["1"]);
  const cli = (...args) => JSON.parse(execFileSync(process.execPath, ["--experimental-strip-types", "--no-warnings",
    fileURLToPath(new URL("../tools/hetzner/resolve.mjs", import.meta.url)), file, ...args], { encoding: "utf8" }));
  return { db, store, state, a, b, retry, worker, cli };
}

test("operator inspection and rejection are bound to reviewed evidence and the audit is atomic", async t => {
  const { db, store, state, a, b, cli } = await setup(t);
  const head = await store.head();
  for (const report of [a, b, a, b, a]) assert.equal(report(), 1);
  assert.equal(state(), "quarantined");
  assert.equal(b(), null);
  const facts = cli("inspect", "1");
  assert.equal(facts.checks.length, 5);
  assert.throws(() => resolveTimeout(db, 1, facts.fingerprint, ""), /incident_required/);
  assert.throws(() => resolveTimeout(db, 1, random(32), incident), /evidence_changed/);
  db.exec("CREATE TEMP TRIGGER broken BEFORE INSERT ON hz_audit BEGIN SELECT RAISE(ABORT,'audit failure'); END");
  assert.throws(() => resolveTimeout(db, 1, facts.fingerprint, incident), /audit failure/);
  assert.equal(state(), "quarantined");
  assert.equal(db.prepare("SELECT seq FROM sub_taken").get().seq, 1);
  db.exec("DROP TRIGGER broken");
  assert.equal(cli("reject-timeout", "1", facts.fingerprint, incident).state, "rejected");
  assert.equal(state(), "rejected");
  const audit = JSON.parse(db.prepare("SELECT detail FROM hz_audit WHERE action='reject-timeout'").get().detail);
  assert.equal(audit.incident, incident);
  assert.ok(audit.operator);
  assert.deepEqual(audit.checks, facts.checks);
  assert.equal(db.prepare("SELECT seq FROM sub_taken").get().seq, 2);
  assert.equal(db.prepare("SELECT count(*) n FROM hz_credit").get().n, 0);
  assert.deepEqual(await store.head(), head);
  assert.throws(() => resolveTimeout(db, 1, facts.fingerprint, incident), /not_a_timeout/);
  assert.equal(b(), 2);
});

test("a single worker, premature report, mixed faults or images cannot resolve a filing", async t => {
  const { db, a, b, worker, retry, state } = await setup(t);
  a();
  assert.throws(() => inspect(db, 1), /not_a_timeout/);
  for (let i=0; i<4; i++) a();
  assert.throws(() => inspect(db, 1), /independent_verification_required/);
  const c = worker("hz3");
  // Simulate evidence from a legacy pool that allowed mixed builds.
  db.prepare("UPDATE hz_workers SET image=? WHERE worker='hz3'").run("sha256:" + random(32));
  for (const suspect of [() => a(timeout, false), () => a("checker infrastructure failure"), c]) {
    retry();
    for (const report of [a, b, suspect, b, a]) report();
    assert.throws(() => inspect(db, 1), /inconsistent_evidence/);
    assert.equal(state(), "quarantined");
  }
});

test("operator cannot use stale evidence, revoked workers, altered signatures or a stopped pool", async t => {
  const { db, state, a, b, retry } = await setup(t);
  for (const report of [a, b, a, b, a]) report();
  const prior = inspect(db, 1);
  retry();
  for (const report of [a, b, a, b, a]) report();
  assert.throws(() => resolveTimeout(db, 1, prior.fingerprint, incident), /evidence_changed/);
  const { fingerprint } = inspect(db, 1);
  const apply = () => resolveTimeout(db, 1, fingerprint, incident);
  set(db, "pool", "halted");
  assert.throws(apply, /pool_stopped/);
  set(db, "pool", "live");
  control(db, "revoke", ["hz2"]);
  assert.throws(apply, /inconsistent_evidence/);
  db.exec("UPDATE hz_attempts SET signature='corrupt' WHERE worker='hz1'");
  assert.throws(apply, /bad_signature/);
  assert.equal(state(), "quarantined");
});

test("even five signed timeouts cannot override an earlier approval", async t => {
  const { db, a, b, worker } = await setup(t);
  const c = worker("hz3");
  a("accepted", false, "accept");
  for (const report of [b, c, b, c, b]) report();
  assert.throws(() => inspect(db, 1), /not_a_timeout/);
});
