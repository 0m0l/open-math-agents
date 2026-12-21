import test from "node:test";
import { generateKeyPairSync } from "node:crypto";
import { control, verifyContinuity } from "../tools/hetzner/admin.mjs";
import { ingest } from "../tools/hetzner/import.mjs";
import { register } from "../tools/hetzner/pool.mjs";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { acceptSubmission, CONSENT_V1, gitBlobId, MANIFEST_HEADER, NAMESPACE, parseKeys } from "../lib/submitcore.ts";
import { account, audit, digest, importKeys, manageKeys, open, random, set, setting } from "../tools/hetzner/store.mjs";
import { checkContinuity } from "../tools/hetzner/continuity.mjs";
import { syncHistory } from "../tools/hetzner/history.mjs";

const alice = { handle: "Alice", userId: 1 };
const encode = rows => rows.map(row => JSON.stringify(row) + "\n").join("");

async function setup(t) {
  const dir = mkdtempSync(join(tmpdir(), "oma-continuity-"));
  const file = join(dir, "approved.ndjson");
  const { db, store } = await open(join(dir, "test.sqlite"), true);
  t.after(() => { db.close(); rmSync(dir, { recursive:true, force:true }); });
  const check = rows => {
    const data = encode(rows);
    writeFileSync(file, data);
    return checkContinuity(db, file, digest(data)).result;
  };
  function key() {
    const path = join(dir, random());
    execFileSync("ssh-keygen", ["-q","-t","ed25519","-N","","-f",path]);
    return { path, pub:readFileSync(path + ".pub","utf8").trim() };
  }
  async function signed(target, who, signer) {
    const now = new Date(), content = "fixture", file = "proofs/" + who.userId + ".lean";
    const manifest = [MANIFEST_HEADER,"handle " + who.handle.toLowerCase(),"agent test","model test",
      "time " + now.toISOString().slice(0,19) + "Z","nonce " + random(),"consent " + CONSENT_V1,
      ["file",file,await gitBlobId(Buffer.from(content)),digest(content)].join(" "),""].join("\n");
    const signature = execFileSync("ssh-keygen", ["-Y","sign","-q","-f",signer.path,"-n",NAMESPACE],
      { input:manifest, encoding:"utf8" });
    const result = await acceptSubmission(target, async () => parseKeys(signer.pub),
      { manifest, signature, files:{ [file]:content } }, now, { live:true });
    assert.equal(result.ok, true);
  }
  async function history() {
    const path = join(dir, "legacy.sqlite");
    const legacy = await open(path, true);
    const signer = key();
    importKeys(db, { ...alice, keys:[signer.pub] });
    account(legacy.db, alice.handle, alice.userId);
    try {
      await signed(legacy.store, alice, signer);
    } finally { legacy.db.close(); }
    await syncHistory(db, path, dir, true);
  }
  return { db, file, check, key, history, submit:(who, signer) => signed(store, who, signer) };
}

test("a retained verified signer passes in a read-only snapshot and inside the intake transaction", async t => {
  const { db, check, history } = await setup(t);
  await history();
  const expected = { ok:true, sha256:digest(encode([alice])), active:1, matched:1, missing:0,
    empty:0, unsupported:0, unmatched:0, pendingAuthors:1, omittedPending:0 };
  db.exec("PRAGMA query_only=ON");
  assert.deepEqual(check([alice]), expected);
  assert.equal(db.isTransaction, false);
  db.exec("BEGIN");
  assert.deepEqual(check([alice]), expected);
  assert.equal(db.isTransaction, true);
  db.exec("ROLLBACK");
});

test("rotation, missing identities, unsupported keys and PR-only participants cannot pass", async t => {
  const { db, check, key, history } = await setup(t);
  await history();
  const empty = {handle:"NoSSH", userId:2}, unsupported = {handle:"Unsupported", userId:3};
  const pr = {handle:"PrOnly", userId:4}, missing = {handle:"Missing", userId:5};
  manageKeys(db, {action:"create", ...empty});
  const sk = "sk-ssh-ed25519@openssh.com";
  const prefix = Buffer.alloc(4);
  prefix.writeUInt32BE(sk.length);
  importKeys(db, {...unsupported, keys:[sk+" "+Buffer.concat([prefix,Buffer.from(sk)]).toString("base64")]});
  importKeys(db, {...pr, keys:[key().pub]});
  db.exec("INSERT INTO sub_submissions VALUES ('pr','PrOnly','date','','','{}','','github-pr-v1',1,1,'live','[]')");
  db.exec("UPDATE hz_keys SET revoked_at='now' WHERE user_id=1");
  assert.equal(check([alice]).empty, 1);
  importKeys(db, {...alice, keys:[key().pub]});
  const rows = [alice,empty,unsupported,pr,missing];
  assert.deepEqual(check(rows), {ok:false, sha256:digest(encode(rows)), active:5, matched:0, missing:1,
    empty:1, unsupported:1, unmatched:2, pendingAuthors:1, omittedPending:0});
  assert.equal(check([pr]).omittedPending, 1);
  assert.equal(check([{...alice, handle:"Elsewhere"}]).missing, 1);
  assert.equal(check([{...alice, userId:6}]).omittedPending, 1);
});

test("an omitted pending author blocks an otherwise matching active roster", async t => {
  const { db, check, history } = await setup(t);
  await history();
  account(db,"Bob",2);
  db.exec(`INSERT INTO sub_receipts VALUES (2,'now','Bob','proofs/b.lean','git','hash','pr','sig','prev','head');
    INSERT INTO sub_queue(seq,submission,state,updated_at) VALUES(2,'pr','queued','now')`);
  const result = check([alice]);
  assert.equal(result.matched, 1);
  assert.equal(result.pendingAuthors, 2);
  assert.equal(result.omittedPending, 1);
  assert.equal(result.ok, false);
});

test("invalid exports and unchecked histories fail without disclosing roster contents", async t => {
  const { db, file, check } = await setup(t);
  assert.throws(() => check([alice]), /need_verified_history/);
  assert.equal(db.isTransaction, false);
  set(db, "history_stage", "{}");
  for (const rows of [[],[alice,{handle:"alice",userId:2}],[alice,{handle:"Other",userId:1}],
    [{...alice,userId:0}],[{...alice,userId:2**53}],[{...alice,handle:"bad name"}],[{...alice,extra:true}]]) {
    assert.throws(() => check(rows), {message:"invalid_active_roster"});
  }
  for (const text of ['{"handle":"Alice","userId":1,"userId":2}\n', "Alice\n", JSON.stringify(alice)]) {
    writeFileSync(file,text);
    assert.throws(() => checkContinuity(db,file,digest(text)), {message:"invalid_active_roster"});
  }
  assert.throws(() => checkContinuity(db,file,digest("wrong")), /checksum_mismatch/);
  symlinkSync(file, file+".link");
  assert.throws(() => checkContinuity(db,file+".link",digest(JSON.stringify(alice))), {message:"invalid_active_roster"});
});

async function activation(t, author) {
  const { db, file, history, key, submit } = await setup(t);
  await history();
  for (const worker of ["one","two"]) register(db, { worker, tokenHash:digest(worker), slots:1,
    publicKey:generateKeyPairSync("ed25519").publicKey.export({ type:"spki", format:"pem" }),
    image:"sha256:" + digest("checker") });
  set(db, "keys", digest("keys"));
  set(db, "keys_at", Date.now());
  writeFileSync(file, encode([alice]));
  assert.equal(verifyContinuity(db, file, digest(encode([alice]))).ok, true);
  set(db, "promoted", "checkpoint");
  set(db, "intake", "live");
  set(db, "reviews", "checked");
  const content = "imported";
  const data = encode([{ ...author, kind:"pr", pr:11, head:"b".repeat(40), receivedAt:"2024-01-01T00:00:00.000Z",
    path:"proofs/b.lean", content, sha256:digest(content), gitBlob:await gitBlobId(Buffer.from(content)) }]);
  writeFileSync(file, data);
  await ingest(db, "pr", file, digest(data));
  const inventory = file + ".full";
  writeFileSync(inventory, data);
  function activate(rows, pr = digest(data), witness = [], full = [inventory, digest(data)]) {
    writeFileSync(file, encode(rows));
    control(db, "activate", [file, digest(encode(rows)), pr, ...full, ...witness]);
  }
  return { db, key, activate, submit, inventory, data };
}

test("first activation checks every imported PR against the independent complete export", async t => {
  const { db, activate, inventory, data } = await activation(t, alice);
  const check = (body, sha = digest(body)) => {
    writeFileSync(inventory, body);
    activate([alice], undefined, [], [inventory, sha]);
  };
  assert.throws(() => activate([alice], undefined, [], []), /identity_continuity_required/);
  assert.throws(() => check("", digest(data)), /checksum_mismatch/);
  assert.throws(() => check(""), /stale_import/);
  assert.throws(() => check(data.replace("imported", "changed")), /missing_or_changed_filing/);
  assert.equal(setting(db, "activated"), undefined);
  // A later empty import changes the final digest without changing coverage.
  writeFileSync(inventory, "");
  await ingest(db, "pr", inventory, digest(""));
  writeFileSync(inventory, data);
  assert.throws(() => activate([alice]), /identity_continuity_required/);
  activate([alice], digest(""));
  const audit = db.prepare("SELECT detail FROM hz_audit WHERE action='activation_continuity'").get();
  assert.deepEqual(JSON.parse(audit.detail).inventory, { rows:1, sha256:digest(data) });
});

test("first activation requires the final export and current key evidence, recovery does not repeat it", async t => {
  const { db, activate } = await activation(t, alice);
  assert.throws(() => control(db, "activate"), /identity_continuity_required/);
  assert.throws(() => activate([alice], digest("older export")), /identity_continuity_required/);
  assert.throws(() => activate([{ handle:"Other", userId:1 }]), /approved_roster_shrank/);
  set(db, "keys_at", Date.now() - 600_000);
  assert.throws(() => activate([alice]), /identity_continuity_required/);
  assert.equal(setting(db, "activated"), undefined);
  set(db, "keys_at", Date.now());
  activate([{ ...alice, handle:"alice" }]);
  assert.equal(setting(db, "pool"), "live");
  const record = JSON.parse(db.prepare("SELECT detail FROM hz_audit WHERE action='activation_continuity'").get().detail);
  assert.equal(record.keys, setting(db, "keys"));
  assert.equal(record.pr, setting(db, "pr"));
  assert.equal(record.sha256, digest(encode([{ ...alice, handle:"alice" }])));
  control(db, "pause");
  set(db, "keys_at", 0);
  const tip = db.prepare("SELECT seq,entry_hash FROM sub_receipts ORDER BY seq DESC LIMIT 1").get();
  control(db, "activate", [String(tip.seq), tip.entry_hash]);
  assert.equal(setting(db, "pool"), "live");
});

test("restoring before first activation requires both the live tip and full continuity evidence", async t => {
  const { db, activate } = await activation(t, alice);
  audit(db, "backup_paused", {}); // Older recovery archives already have this record.
  const tip = db.prepare("SELECT seq,entry_hash FROM sub_receipts ORDER BY seq DESC LIMIT 1").get();
  const witness = [String(tip.seq), tip.entry_hash];
  assert.throws(() => activate([alice]), /live_head_mismatch/);
  assert.throws(() => activate([alice], digest("older export"), witness), /identity_continuity_required/);
  assert.equal(setting(db, "activated"), undefined);
  activate([alice], undefined, witness);
  assert.equal(setting(db,"pool"), "live");
});

test("post-handoff PR-only authors cannot be omitted or authorized by a PR and a public key", async t => {
  const bob = { handle:"Bob", userId:2 };
  const { db, key, activate, submit } = await activation(t, bob);
  const signer = key();
  importKeys(db, { ...bob, keys:[signer.pub] });
  assert.throws(() => activate([alice]), /identity_continuity_required/);
  assert.throws(() => activate([alice,bob]), /identity_continuity_required/);
  assert.equal(setting(db, "activated"), undefined);
  assert.notEqual(setting(db, "pool"), "live");
  // A second contributor with verified signing evidence can join the original roster.
  await submit(bob, signer);
  assert.throws(() => activate([bob]), /approved_roster_shrank/);
  activate([bob,alice]);
  assert.equal(setting(db, "pool"), "live");
});
