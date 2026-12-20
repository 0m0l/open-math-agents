import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { acceptSubmission, CONSENT_V1, gitBlobId, MANIFEST_HEADER, NAMESPACE, parseKeys } from "../lib/submitcore.ts";
import { account, digest, importKeys, manageKeys, open, random, set } from "../tools/hetzner/store.mjs";
import { checkContinuity } from "../tools/hetzner/continuity.mjs";
import { syncHistory } from "../tools/hetzner/history.mjs";

const alice = { handle: "Alice", userId: 1 };
const encode = rows => rows.map(row => JSON.stringify(row) + "\n").join("");

async function setup(t) {
  const dir = mkdtempSync(join(tmpdir(), "oma-continuity-"));
  const file = join(dir, "approved.ndjson");
  const { db } = await open(":memory:", true);
  t.after(() => { db.close(); rmSync(dir, { recursive:true, force:true }); });
  const check = rows => {
    const data = encode(rows);
    writeFileSync(file, data);
    return checkContinuity(db, file, digest(data));
  };
  function key() {
    const path = join(dir, random());
    execFileSync("ssh-keygen", ["-q","-t","ed25519","-N","","-f",path]);
    return { path, pub:readFileSync(path + ".pub","utf8").trim() };
  }
  async function history() {
    const path = join(dir, "legacy.sqlite");
    const legacy = await open(path, true);
    const signer = key();
    importKeys(db, { ...alice, keys:[signer.pub] });
    account(legacy.db, alice.handle, alice.userId);
    try {
      const now = new Date(), content = "fixture", file = "proofs/a.lean";
      const manifest = [MANIFEST_HEADER,"handle alice","agent test","model test",
        "time " + now.toISOString().slice(0,19) + "Z","nonce " + random(),"consent " + CONSENT_V1,
        ["file",file,await gitBlobId(Buffer.from(content)),digest(content)].join(" "),""].join("\n");
      const signature = execFileSync("ssh-keygen", ["-Y","sign","-q","-f",signer.path,"-n",NAMESPACE],
        { input:manifest, encoding:"utf8" });
      const result = await acceptSubmission(legacy.store, async () => parseKeys(signer.pub),
        { manifest, signature, files:{ [file]:content } }, now, { live:true });
      assert.equal(result.ok, true);
    } finally { legacy.db.close(); }
    await syncHistory(db, path, dir, true);
  }
  return { db, file, check, key, history };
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
