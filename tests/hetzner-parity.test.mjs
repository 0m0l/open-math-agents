import { test } from "node:test";
import assert from "node:assert/strict";
import { generateKeyPairSync, sign } from "node:crypto";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { spawnSync } from "node:child_process";
import { account, digest, open, set, setting } from "../tools/hetzner/store.mjs";
import { pool, register, reviewStatement, signingBytes } from "../tools/hetzner/pool.mjs";
import { compare, prepare, results } from "../tools/hetzner/parity.mjs";

const catalogue = "a".repeat(64);
function legacy(seq) {
  return { phase: seq <= 5000 ? "replay" : "shadow", seq, path: "proofs/P" + seq + ".lean",
    sha256: digest(String(seq)), catalogue, result: "accept" };
}
const expected = Array.from({ length: 25000 }, (_, i) => legacy(i + 1));
const observed = expected.map(row => ({ ...row, credit: "added", elapsedMs: 2000 }));
const reject = row => ({ ...row, result: "reject", credit: null });
const review = ({ result, ...row }) => ({ ...row, legacy: result, hetzner: "reject", reviewer: "operator", reason: "incumbent race investigated" });

test("fixed minimums and exact 99.9% integer boundary, with independent review", () => {
  assert.equal(compare(expected, observed).pass, true);
  assert.deepEqual(compare(expected.slice(1, -1), observed.slice(1, -1)).failures, ["short_replay", "short_shadow"]);
  const trial = [...observed];
  for (let i = 5000; i < 5020; i++) trial[i] = reject(trial[i]);
  assert.deepEqual(compare(expected, trial).failures, ["unreviewed_difference"]);
  const notes = expected.slice(5000, 5020).map(review);
  assert.equal(compare(expected, trial, notes).pass, true);
  trial[5020] = reject(trial[5020]);
  assert.deepEqual(compare(expected, trial, [...notes, review(expected[5020])]).failures, ["shadow_below_99.9_percent"]);
});

test("reviews cannot override a replay difference or an unsafe approval", () => {
  const x = expected[0], y = observed[0];
  assert.ok(compare([x], [reject(y)], [review(x)]).failures.includes("replay_mismatch"));
  const z = expected.at(-1);
  const note = { ...review(z), legacy: "reject", hetzner: "accept" };
  assert.ok(compare([reject(z)], [observed.at(-1)], [note]).failures.includes("wrong_acceptance"));
  assert.throws(() => compare([x], [reject(y)], [{ ...review(x), reason: " " }]), /invalid_review/);
  assert.throws(() => compare([x], [reject(y)], [{ ...review(x), catalogue: digest("other") }]), /invalid_review/);
  assert.throws(() => compare([x], [y], [review(x)]), /stale_review/);
});

test("the 95th percentile includes retries and must be strictly below 15 minutes", () => {
  const rows = expected.slice(-20);
  const trial = observed.slice(-20);
  trial[0] = { ...trial[0], elapsedMs: 950000 };
  assert.equal(compare(rows, trial).shadow.p95Ms, 2000);
  trial[1] = { ...trial[1], elapsedMs: 900000 };
  assert.ok(compare(rows, trial).failures.includes("slow_shadow"));
  trial[1] = { ...trial[1], elapsedMs: null };
  assert.throws(() => compare(rows, trial), /missing_timing/);
});

test("coverage, identity, terminal states and credit must all line up", () => {
  const [x, x2] = expected, [y, y2] = observed;
  assert.throws(() => compare([x], []), /unequal_coverage/);
  assert.throws(() => compare([x, x], [y, y]), /duplicate_receipt/);
  for (const change of [{ phase: "shadow" }, { seq: 2 }, { path: x2.path }, { sha256: x2.sha256 }, { catalogue: x2.sha256 }]) {
    assert.throws(() => compare([x], [{ ...y, ...change }]), /input_mismatch/);
  }
  assert.throws(() => compare([x], [{ ...y, result: "quarantined" }]), /undecided/);
  assert.throws(() => compare([x], [{ ...y, result: "reject" }]), /credit_on_rejection/);
  assert.throws(() => compare([x], [{ ...y, credit: null }]), /bad_credit/);
  assert.throws(() => compare([x, { ...x2, path: x.path }], [y, { ...y2, path: x.path }]), /duplicate_first_credit/);
});

function directory(t) {
  const dir = mkdtempSync(join(tmpdir(), "parity-test-"));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}

test("NDJSON gate reports insufficient evidence separately from malformed input", t => {
  const dir = directory(t);
  const files = [join(dir,"old"),join(dir,"new")];
  const run = () => spawnSync(process.execPath, ["--experimental-strip-types", "tools/hetzner/parity.mjs", "compare", ...files], { encoding: "utf8" });
  writeFileSync(files[0], JSON.stringify(expected[0]) + "\n");
  writeFileSync(files[1], JSON.stringify(observed[0]) + "\n");
  const report = run();
  assert.equal(report.status, 1, report.stderr);
  assert.equal(JSON.parse(report.stdout).pass, false);
  writeFileSync(files[1], "{");
  assert.equal(run().status, 2);
});

for (const phase of ["replay", "shadow"]) test(phase + " uses fresh scratch workers and signed decisions, never touching the source", async t => {
  const dir = directory(t), source = join(dir, "stage.sqlite");
  const { db: stage } = await open(source, true);
  t.after(() => stage.close());
  account(stage, "sam", 7);
  set(stage, "history_stage", "{}");
  set(stage, "catalogue", catalogue);
  set(stage, "reviews", digest("[]"));
  stage.exec("INSERT INTO sub_submissions VALUES('s','sam','','','','','','ssh',4,4,'live','[]')");
  for (const { seq, path: proof, sha256 } of expected.slice(0, 4)) {
    const path = seq <= 2 ? proof : proof.replace("proofs/", "statements/");
    stage.prepare("INSERT INTO sub_receipts VALUES(?,'','sam',?,'',?,'s','','','')").run(seq,path,sha256);
    stage.prepare("INSERT INTO sub_blobs(sha256,git_blob,size,content) VALUES(?,'',1,?)").run(sha256,String(seq));
    stage.prepare("INSERT INTO sub_queue(seq,submission,state,updated_at) VALUES(?,'s',?,'')")
      .run(seq, phase === "shadow" ? "queued" : seq % 2 ? "landed" : "rejected");
  }
  const opts = { phase, first: 1, last: 4, catalogue };
  await assert.rejects(prepare(source, dir, phase, 1, 5), /incomplete_range/);
  const scratch = await prepare(source, dir, phase, 1, 4);
  assert.equal(setting(stage, "pool"), undefined);
  const { db } = await open(scratch);
  t.after(() => db.close());
  assert.equal(setting(db, "intake"), "paused");
  assert.throws(() => set(db, "intake", "live"), /trial/);
  assert.throws(() => db.exec("UPDATE hz_settings SET v='live' WHERE k='intake'"), /trial/);
  assert.throws(() => results(scratch), /trial_incomplete/);
  const { publicKey, privateKey } = generateKeyPairSync("ed25519");
  const token = "z".repeat(48);
  register(db, { worker: "trial", tokenHash: digest(token), slots: 1, image: "sha256:" + "1".repeat(64),
    publicKey: publicKey.export({ type: "spki", format: "pem" }) });
  const call = (action, data) => pool(db, "Bearer " + token, action, data, Date.now(), () => false);
  for (const result of ["accept", "reject", "accept", "accept"]) {
    const { job } = call("claim", {});
    assert.equal(job.generation, phase === "replay" ? 0 : [0,1,1,2][job.seq-1]);
    call("verdict", { seq: job.seq, lease: job.lease, result, reason: "ok",
      signature: sign(null, signingBytes(job, result, "ok"), privateKey).toString("base64") });
    if (job.seq > 2) {
      assert.throws(() => results(scratch), /trial_incomplete/);
      reviewStatement(db, job.seq, job.sha256, job.seq === 3 ? "approve" : "reject", "Alex", "review-19");
    }
  }
  assert.equal(stage.prepare("SELECT count(*) n FROM hz_attempts").get().n, 0);
  assert.throws(() => db.exec("UPDATE hz_credit SET attempts=1"), /trial/);
  const rows = results(scratch);
  assert.deepEqual(rows.map(row => row.credit), ["added", null, "added", null]);
  assert.ok(rows.every(row => row.elapsedMs >= 0));
  if (phase === "replay") assert.deepEqual(compare(results(source, opts), rows).differences, []);
  else assert.throws(() => results(source, opts), /undecided/);
  db.exec("CREATE TEMP TABLE saved_reviews AS SELECT * FROM hz_audit WHERE action='statement_review'");
  for (const sql of [
    "DELETE FROM hz_audit WHERE action='statement_review'",
    "UPDATE hz_audit SET detail=json_set(detail,'$.decision','approve') WHERE action='statement_review'",
    "UPDATE hz_audit SET detail=json_set(detail,'$.sha256','tampered') WHERE action='statement_review'",
    "UPDATE hz_audit SET detail=json_set(detail,'$.reviewer','SAM') WHERE action='statement_review'",
    "UPDATE sub_queue SET reason='translation declined by reviewer' WHERE seq=2",
  ]) {
    db.exec(sql);
    assert.throws(() => results(scratch), /bad_statement_review/);
    db.exec("INSERT OR REPLACE INTO hz_audit SELECT * FROM saved_reviews; UPDATE sub_queue SET reason='ok' WHERE seq=2");
  }
  db.exec("UPDATE hz_attempts SET reason='tampered' WHERE seq=1");
  assert.throws(() => results(scratch), /bad_verdict/);
});
