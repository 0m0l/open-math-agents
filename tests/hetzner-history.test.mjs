import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { generateKeyPairSync, sign } from "node:crypto";
import { handler } from "../tools/hetzner/service.mjs";
import { pool, register, signingBytes } from "../tools/hetzner/pool.mjs";
import { DatabaseSync } from "node:sqlite";
import { acceptSubmission, CONSENT_V1, gitBlobId, MANIFEST_HEADER, NAMESPACE, parseKeys } from "../lib/submitcore.ts";
import { D1SubmitStore } from "../lib/submitstore.ts";
import { d1 } from "../tools/hetzner/sqlite.mjs";
import { importKeys, account, digest, manageKeys, open, random, set, setting } from "../tools/hetzner/store.mjs";
import { control, fence, verifyContinuity } from "../tools/hetzner/admin.mjs";
import { syncTail, tailQuery } from "../tools/hetzner/tail.mjs";
import { ingest } from "../tools/hetzner/import.mjs";
import { prepare } from "../tools/hetzner/parity.mjs";
import { syncHistory } from "../tools/hetzner/history.mjs";

async function setup(t) {
  const dir = mkdtempSync(join(tmpdir(), "oma-history-"));
  const file = join(dir, "snapshot #1.sqlite");
  const source = new DatabaseSync(file);
  const oldStore = new D1SubmitStore(d1(source));
  await oldStore.init();
  const { db, store } = await open(":memory:", true);
  t.after(() => { db.close(); source.close(); rmSync(dir, { force: true, recursive: true }); });
  const key = join(dir, "key");
  execFileSync("ssh-keygen", ["-q", "-t", "ed25519", "-N", "", "-f", key]);
  const keys = parseKeys(readFileSync(key + ".pub", "utf8"));
  account(db, "Alice", 19);
  async function submit(content, live = true) {
    const path = "proofs/a.lean";
    const now = new Date();
    const manifest = [MANIFEST_HEADER, "handle alice", "agent bot", "model test",
      "time " + now.toISOString().replace(/\.\d+Z$/, "Z"), "nonce " + random(), "consent " + CONSENT_V1,
      `file ${path} ${await gitBlobId(Buffer.from(content))} ${digest(content)}`, ""].join("\n");
    const signature = execFileSync("ssh-keygen", ["-Y", "sign", "-q", "-f", key, "-n", NAMESPACE],
      { input: manifest, encoding: "utf8" });
    const result = await acceptSubmission(oldStore, async () => keys, { manifest, signature, files: { [path]: content } }, now, { live });
    assert.equal(result.ok, true, JSON.stringify(result));
    return result;
  }
  function startLog() { source.exec(readFileSync(new URL("../tools/hetzner/prepare.sql", import.meta.url), "utf8")); }
  return { db, dir, file, source, oldStore, submit, store, startLog, tail: () => syncTail(db, file, dir), sync: (final = false) => syncHistory(db, file, dir, final) };
}

test("copies real signed history including shadows, duplicates, hydrated objects and mutable legacy decisions", async t => {
  const { db, dir, source, submit, store, sync } = await setup(t);
  await submit("shadow", false);
  const text = "theorem π : True := by trivial\r\n";
  const first = await submit(text);
  await submit(text); // An already-received submission still owns a nonce.
  source.prepare("UPDATE sub_blobs SET store='hf',content='' WHERE sha256=?").run(digest(text));
  writeFileSync(join(dir, digest(text)), text);
  const before = await sync();
  assert.equal(before.hash, first.receipts[0].entryHash);
  assert.equal(before.seq, 2);
  assert.equal(setting(db, "history"), undefined);
  assert.equal(db.prepare("SELECT count(*) n FROM sub_nonces").get().n, 3);
  assert.equal(db.prepare("SELECT count(*) n FROM sub_submissions").get().n, 3);
  assert.equal(db.prepare("SELECT count(*) n FROM hz_pending").get().n, 1);
  assert.equal(db.prepare("SELECT user_id FROM hz_pending").get().user_id, 19);
  assert.equal(db.prepare("SELECT content FROM sub_blobs WHERE sha256=?").get(digest(text)).content, text);
  assert.equal(source.prepare("SELECT store FROM sub_blobs WHERE sha256=?").get(digest(text)).store, "hf");
  rmSync(join(dir, digest(text)));
  source.exec("UPDATE sub_queue SET state='landed',credit='ok',landed_sha='abc'");
  assert.deepEqual(await sync(), before); // No new receipts, changed queue.
  assert.equal(db.prepare("SELECT count(*) n FROM hz_pending").get().n, 0);
  const last = await submit("next");
  const end = await sync(true);
  assert.equal(end.seq, 3);
  assert.equal(end.hash, last.receipts[0].entryHash);
  assert.equal(JSON.parse(setting(db, "history")).hash, end.hash);
  assert.equal((await store.head()).hash, end.hash);
  assert.equal(db.prepare("SELECT seq FROM hz_pending").get().seq, 3);
  assert.equal(db.prepare("SELECT count(*) n FROM hz_credit").get().n, 0);
  await assert.rejects(sync(true), /history_closed/);
});

test("a released duplicate keeps both receipts, filing priority and the legacy holder", async t => {
  const { db, source, oldStore, submit, sync } = await setup(t);
  await submit("same");
  source.exec("UPDATE sub_queue SET state='quarantined'; DELETE FROM sub_taken");
  await submit("same");
  assert.deepEqual(await oldStore.releaseQuarantine(1, new Date()), [1]);
  const holder = () => db.prepare("SELECT seq FROM sub_taken").get().seq;
  await sync();
  assert.equal(holder(), 2);
  assert.deepEqual(db.prepare("SELECT seq,is_head FROM hz_pending ORDER BY seq").all().map(r => [r.seq,r.is_head]),
    [[1,1],[2,0]]);
  source.exec("DROP TABLE sub_taken");
  await sync();
  assert.equal(holder(), 1);
  source.exec("UPDATE sub_queue SET state='landed',credit='ok' WHERE seq=2");
  await sync(true);
  assert.equal(holder(), 2);
  assert.equal(db.prepare("SELECT count(*) n FROM sub_receipts").get().n, 2);
});

test("retry restores a migrated quarantine claim only if nobody took the bytes meanwhile", async t => {
  const { db, source, submit, store, sync } = await setup(t);
  await submit("free");
  await submit("retaken");
  source.exec("UPDATE sub_queue SET state='quarantined'; DELETE FROM sub_taken");
  await submit("retaken");
  await sync(true);
  const claims = () => store.firstReceipts(["free","retaken"].map(s => ({sha256:digest(s), path:"proofs/a.lean"})),
    {handle:"alice", live:true});
  assert.equal((await claims()).size, 1);
  control(db, "retry", ["1"]);
  control(db, "retry", ["2"]);
  assert.deepEqual(Array.from((await claims()).values(), r => r.seq).sort(), [1,3]);
});

test("incomplete or modified bodies, symlinks, manifests, chain and unknown accounts fail closed", async t => {
  const { db, dir, source, submit, store, sync } = await setup(t);
  await submit("alpha");
  const asset = join(dir, digest("alpha"));
  source.exec("UPDATE sub_blobs SET store='hf',content=''");
  await assert.rejects(sync(), /ENOENT/);
  symlinkSync(join(dir, "key"), asset);
  await assert.rejects(sync(), /ELOOP/);
  rmSync(asset);
  writeFileSync(asset, "omega");
  await assert.rejects(sync(), /bad_body/);
  writeFileSync(asset, "alpha");
  db.exec("DELETE FROM hz_accounts");
  await assert.rejects(sync(), /unresolved_accounts/);
  account(db, "alice", 19);
  source.exec("UPDATE sub_submissions SET manifest=replace(manifest,'agent bot','agent rot'),agent='rot'");
  await assert.rejects(sync(), /bad_submission/);
  source.exec("UPDATE sub_receipts SET prev_hash='wrong'");
  await assert.rejects(sync(), /invalid_receipt_chain/);
  assert.equal((await store.head()).seq, 0);
  assert.equal(setting(db, "history"), undefined);
});

test("the final barrier refuses live work, unsettled credit or an attempt to lose staged receipts", async t => {
  const { db, source, submit, store, sync } = await setup(t);
  await submit("a");
  source.exec("UPDATE sub_queue SET state='claimed'");
  await sync();
  await assert.rejects(sync(true), /legacy_claim/);
  source.exec("UPDATE sub_queue SET state='landed',credit='owed'");
  await assert.rejects(sync(true), /legacy_credit_unpaid/);
  source.exec("UPDATE sub_queue SET credit='ok'; UPDATE sub_reserve SET state='held'");
  await assert.rejects(sync(true), /legacy_submission_in_flight/);
  source.exec("UPDATE sub_reserve SET state='done'; DELETE FROM sub_queue; DELETE FROM sub_receipts; DELETE FROM sub_submissions; DELETE FROM sub_nonces");
  await assert.rejects(sync(true), /history_diverged/);
  assert.equal((await store.head()).seq, 1);
  assert.equal(setting(db, "history"), undefined);
});

test("the final check includes bodies copied during warm-up", async t => {
  const { db, submit, sync } = await setup(t);
  await submit("before");
  await sync();
  db.exec("UPDATE sub_blobs SET content='broken'");
  await assert.rejects(sync(true), /bad_staged_body/);
  assert.equal(setting(db, "history"), undefined);
});

test("repeatable tail preserves zero-receipt submissions, original reservations, shadow work, blobs and queue order", async t => {
  const { db, dir, source, submit, store, sync, startLog, tail } = await setup(t);
  await submit("before logging");
  startLog();
  await submit("logged before final");
  await sync();
  const prior = await sync(true);
  assert.equal(setting(db, "history_stage"), undefined);
  assert.equal(setting(db, "history_tail"), "1");
  const dup = await submit("before logging");
  assert.equal(dup.receipts.length, 0);
  assert.deepEqual(await tail(), { ...prior, tail: 2, submissions: 3 });
  assert.equal((await store.submission(dup.submission)).receipts.length, 0);
  await submit("same bytes as shadow", false);
  await submit("same bytes as shadow");
  const next = await submit("external π");
  source.prepare("UPDATE sub_blobs SET store='hf',content='' WHERE sha256=?").run(digest("external π"));
  writeFileSync(join(dir, digest("external π")), "external π");
  const end = { seq: 5, hash: next.receipts[0].entryHash, tail: 5, submissions: 6 };
  assert.deepEqual(await tail(), end);
  rmSync(join(dir, digest("external π")));
  assert.deepEqual(await tail(), end);
  assert.equal((await store.head()).hash, end.hash);
  assert.equal(db.prepare("SELECT count(*) n FROM hz_pending").get().n, 4);
  for (const table of ["sub_submissions", "sub_nonces", "sub_receipts", "sub_taken", "sub_reserve", "sub_reserve_hours", "sub_queue"]) {
    const rows = connection => connection.prepare("SELECT * FROM " + table + " ORDER BY 1,2").all();
    assert.deepEqual(rows(db), rows(source), table);
  }
  assert.equal(db.prepare("SELECT content FROM sub_blobs WHERE sha256=?").get(digest("external π")).content, "external π");
});

test("tail collisions require matching claims and preserve permanent receipts", async t => {
  for (const permanent of [false, true]) {
    const { db, dir, source, submit, oldStore, sync, startLog, tail } = await setup(t);
    await submit("duplicate");
    source.exec("UPDATE sub_queue SET state='quarantined'; DELETE FROM sub_taken");
    await submit("duplicate");
    await oldStore.releaseQuarantine(1, new Date());
    source.exec("UPDATE sub_queue SET state='rejected' WHERE seq=2; DELETE FROM sub_taken");
    if (permanent) source.exec("UPDATE sub_queue SET state='landed',credit='ok' WHERE seq=1");
    startLog();
    await sync(true);
    await submit("duplicate");
    const page = join(dir, "page.json");
    const rows = source.prepare(tailQuery(db)).all();
    const load = data => {
      writeFileSync(page, JSON.stringify(data));
      return syncTail(db, page, dir);
    };
    await assert.rejects(load(rows.filter(r => r.kind !== "sub_taken")), /unverified_tail_claim/);
    await assert.rejects(load([...rows, rows.find(r => r.kind === "sub_taken")]), /unverified_tail_claim/);
    db.exec("UPDATE sub_taken SET handle='other'");
    await assert.rejects(tail(), /unverified_tail_claim/);
    db.exec("UPDATE sub_taken SET handle='alice'");
    assert.equal(db.prepare("SELECT count(*) n FROM sub_receipts").get().n, 2);
    assert.equal((await (permanent ? tail() : load(rows))).seq, 3);
    assert.equal(db.prepare("SELECT seq FROM sub_taken").get().seq, permanent ? 1 : 3);
    assert.equal(db.prepare("SELECT seq FROM hz_pending WHERE is_head=1").get().seq, permanent ? 3 : 1);
  }
});

test("incremental snapshot works without settled rows and bad signature, object, chain or log rolls back the entire tail", async t => {
  const { db, source, submit, store, sync, startLog, tail } = await setup(t);
  startLog();
  await submit("first");
  const prior = await sync(true);
  await submit("second");
  await submit("third");
  // Simulate a projected export, not queue mutations on the live source.
  source.exec(`DROP TRIGGER hz_queue_delete; DROP TRIGGER hz_queue_update;
    DELETE FROM sub_queue WHERE seq=1;
    DELETE FROM sub_nonces WHERE nonce=(SELECT substr(manifest,instr(manifest,'nonce ')+6,32)
      FROM sub_submissions WHERE id=(SELECT submission FROM sub_receipts WHERE seq=1));
    DELETE FROM sub_submissions WHERE id=(SELECT submission FROM sub_receipts WHERE seq=1);
    DELETE FROM sub_receipts WHERE seq=1; DELETE FROM hz_tail WHERE n=1`);
  async function fails(sql, reason) {
    const saved = source.prepare("SELECT count(*) n FROM hz_tail").get().n;
    source.exec(sql);
    await assert.rejects(tail(), reason);
    assert.equal((await store.head()).hash, prior.hash);
    assert.equal(setting(db, "history_tail"), "1");
    assert.equal(db.prepare("SELECT count(*) n FROM sub_nonces").get().n, 1);
    assert.equal(source.prepare("SELECT count(*) n FROM hz_tail").get().n, saved);
  }
  await fails("UPDATE sub_queue SET state='claimed' WHERE seq=3", /legacy_claim/);
  await fails("UPDATE sub_queue SET state='landed' WHERE seq=3", /invalid_tail_queue/);
  await fails("UPDATE sub_queue SET state='queued'; UPDATE sub_blobs SET content='other' WHERE content='third'", /bad_body/);
  await fails("UPDATE sub_blobs SET content='third' WHERE content='other'; UPDATE sub_receipts SET prev_hash='bad' WHERE seq=3", /invalid_receipt_chain/);
  source.exec("UPDATE sub_receipts SET prev_hash=(SELECT entry_hash FROM sub_receipts WHERE seq=2) WHERE seq=3");
  await fails("UPDATE hz_tail SET n=4 WHERE n=3", /tail_gap/);
  await fails("UPDATE hz_tail SET n=3 WHERE n=4; UPDATE sub_submissions SET agent='other',manifest=replace(manifest,'agent bot','agent other')", /bad_submission/);
  source.exec("UPDATE sub_submissions SET agent='bot',manifest=replace(manifest,'agent other','agent bot')");
  assert.equal((await tail()).seq, 3);
  assert.equal(db.prepare("SELECT count(*) n FROM hz_pending").get().n, 3);
});

test("no tail upload before final or after local writes, including local submissions with no receipts", async t => {
  const { db, source, submit, sync, startLog, tail } = await setup(t);
  startLog();
  await submit("one");
  await assert.rejects(tail(), /tail_closed/);
  await sync(true);
  await submit("one");
  source.exec("DELETE FROM hz_tail WHERE n=2");
  await assert.rejects(tail(), /unlogged_submission/);
  db.exec("INSERT INTO sub_submissions VALUES ('local','alice','now','','','','','',0,0,'live','[]')");
  await assert.rejects(tail(), /local_writes/);
});

test("the read-only delta export includes zero-file arrivals, waits for frozen lanes and paginates safely", async t => {
  const { db, dir, source, submit, sync, startLog } = await setup(t);
  const page = join(dir, "page.json");
  startLog();
  await submit("first");
  await sync(true);
  await submit("first");
  await submit("second");
  await submit("third");
  function rows() { return source.prepare(tailQuery(db)).all(); }
  function load(results) {
    writeFileSync(page, JSON.stringify([{ results }]));
    return syncTail(db, page, dir);
  }
  source.exec("SAVEPOINT claimed; UPDATE sub_queue SET state='claimed' WHERE seq=1");
  await assert.rejects(load(rows()), /wrong_tail_page/);
  source.exec("ROLLBACK TO claimed; RELEASE claimed");
  const first = rows();
  await assert.rejects(load(first.filter(row => row.kind !== "sub_meta")), /legacy_queue_changed/);
  await assert.rejects(load(first.filter(row => row.kind !== "hz_tail")), /tail_gap/);
  await assert.rejects(load(first.filter(row => row.kind !== "sub_nonces")), /bad_submission/);
  const end = await load(first);
  assert.equal(end.submissions, 3);
  assert.equal(end.seq, 2);
  assert.deepEqual(await load(first), end);
  assert.equal((await load(rows())).seq, 3);
  assert.equal((await load(rows())).submissions, 4);
  await assert.rejects(load(first), /wrong_tail_page/);
});

function confirmSigner(db, dir, seq, hash) {
  const identity = { handle: "Alice", userId: 19 };
  const roster = join(dir, "active.ndjson"), data = JSON.stringify(identity) + "\n";
  writeFileSync(roster, data);
  importKeys(db, { ...identity, keys: [readFileSync(join(dir, "key.pub"), "utf8").trim()] });
  set(db, "keys_at", Date.now());
  const arm = () => control(db, "intake", [String(seq), hash]);
  assert.throws(arm, /identity_continuity_required/);
  assert.equal(verifyContinuity(db, roster, digest(data)).ok, true);
  arm();
}

test("the legacy writer switches only after both a duplicate and a real filing reach the target", async t => {
  const { db, dir, source, submit, sync, startLog, tail } = await setup(t);
  startLog();
  await submit("first");
  const ready = ({ seq, hash }) => {
    confirmSigner(db, dir, seq, hash);
    return source.prepare(fence(db));
  };
  set(db, "catalogue", "ready");
  set(db, "keys", "ready");
  const stale = ready(await sync(true));
  await submit("first");
  assert.equal(stale.get(), undefined);
  await assert.rejects(tail(), /tail_closed/);
  control(db, "stop-intake");
  const next = ready(await tail());
  await submit("next");
  assert.equal(next.get(), undefined);
  control(db, "stop-intake");
  const end = await tail();
  const done = ready(end);
  assert.equal(done.get().v, end.seq + ":" + end.hash);
  assert.equal(done.get(), undefined);
  assert.throws(() => source.exec("INSERT INTO sub_reserve VALUES ('x','y','alice','now',1,'held')"), /writer retired/);
  assert.throws(() => source.exec("UPDATE sub_queue SET state='claimed'"), /writer retired/);
  assert.throws(() => source.exec("DELETE FROM sub_queue"), /writer retired/);
  assert.throws(() => source.exec("INSERT INTO sub_queue(seq,submission,state,updated_at) VALUES (9,'s','queued','now')"), /writer retired/);
});

test("a late legacy verdict or deletion invalidates the snapshot, both tail formats and the fence", async t => {
  for (const change of [
    "UPDATE sub_queue SET state='claimed'; UPDATE sub_queue SET state='landed',credit='owed'",
    "UPDATE sub_queue SET state='rejected'",
    "DELETE FROM sub_queue",
  ]) {
    const { db, dir, source, submit, sync, startLog, tail } = await setup(t);
    startLog();
    await submit("first");
    source.exec("UPDATE sub_queue SET attempts=1");
    startLog(); // Installing the migration again must preserve the counter.
    set(db, "catalogue", "ready");
    set(db, "keys", "ready");
    const { seq, hash } = await sync(true);
    assert.equal(setting(db, "history_queue_revision"), "1");
    await tail();
    const page = join(dir, "page.json");
    confirmSigner(db, dir, seq, hash);
    const sql = fence(db);
    source.exec(change);
    assert.equal(source.prepare(sql).get(), undefined);
    control(db, "stop-intake");
    await assert.rejects(tail(), /legacy_queue_changed/);
    writeFileSync(page, JSON.stringify(source.prepare(tailQuery(db)).all()));
    await assert.rejects(syncTail(db, page, dir), /legacy_queue_changed/);
    assert.equal(db.prepare("SELECT state FROM sub_queue").get().state, "queued");
  }
});

test("the source cannot alias a file-backed destination", async t => {
  const { dir } = await setup(t);
  const local = join(dir, "writer.sqlite"), alias = join(dir, "alias.sqlite");
  const { db } = await open(local, true);
  try {
    symlinkSync(local, alias);
    await assert.rejects(syncHistory(db, alias, dir, true), /invalid_history_source/);
    await assert.rejects(syncTail(db, alias, dir), /invalid_history_source/);
  } finally { db.close(); }
});

test("a terminal refusal survives cutover with no award while all retryable credit blocks it", async t => {
  const { db, source, submit, sync } = await setup(t);
  await submit("legacy");
  source.exec("UPDATE sub_queue SET state='landed'");
  for (const credit of [null, "owed", "held", "withheld"]) {
    source.prepare("UPDATE sub_queue SET credit=?").run(credit);
    await assert.rejects(sync(true), /legacy_credit_unpaid/);
  }
  source.exec("UPDATE sub_queue SET credit='refused'");
  await sync(true);
  assert.equal(db.prepare("SELECT credit FROM sub_queue").get().credit, "refused");
  assert.equal(db.prepare("SELECT count(*) n FROM hz_credit").get().n, 0);
  assert.equal(db.prepare("SELECT count(*) n FROM hz_pending").get().n, 0);
});

test("fingerprint stage verifies signed submissions and permits parity but never live intake", async t => {
  const { dir, file, submit, source } = await setup(t);
  const first = await submit("alpha");
  const stage = join(dir, "stage.sqlite"), roster = join(dir, "accounts.ndjson");
  const { db } = await open(stage, true);
  t.after(() => db.close());
  // An owner may have rotated away the original signing key.
  const owner = {handle:"Alice", userId:19};
  const data = JSON.stringify({...owner, kind:"fingerprints", fingerprints:[]})+"\n";
  writeFileSync(roster, data);
  await ingest(db, "fingerprints", roster, digest(data));
  source.exec("UPDATE sub_submissions SET agent='tampered'");
  await assert.rejects(syncHistory(db, file, dir), /bad_submission/);
  source.exec("UPDATE sub_submissions SET agent='bot'");
  const head = await syncHistory(db, file, dir);
  assert.equal(head.hash, first.receipts[0].entryHash);
  assert.equal(db.prepare("SELECT user_id FROM hz_pending").get().user_id, 19);
  await assert.rejects(syncHistory(db, file, dir, true), /rehearsal_only/);
  set(db, "catalogue", digest("seed"));
  set(db, "reviews", digest("flags"));
  const trial = new DatabaseSync(await prepare(stage, dir, "shadow", 1, 1));
  t.after(() => trial.close());
  for (const copy of [db, trial]) {
    assert.equal(setting(copy, "fingerprints"), digest(data));
    assert.throws(() => manageKeys(copy, {...owner, action:"create"}), /rehearsal_only/);
    assert.equal(copy.prepare("SELECT count(*) n FROM hz_keys").get().n, 0);
    assert.throws(() => set(copy, "history", JSON.stringify(head)), /rehearsal_only/);
    assert.throws(() => set(copy, "intake", "live"), /rehearsal_only|trial/);
    set(copy, "intake", "paused");
    assert.throws(() => copy.exec("UPDATE hz_settings SET v='live' WHERE k='intake'"), /rehearsal_only|trial/);
    copy.exec("INSERT INTO hz_credit(seq,user_id,status,filed_at,created_at) VALUES(1,19,'added','then','now')");
    assert.throws(() => copy.exec("UPDATE hz_credit SET attempts=1"), /rehearsal_only|trial/);
  }
});

test("a PR wins an equal-time site tie, and its rejection releases the site receipt", async t => {
  for (const accept of [true,false]) {
    const { db, dir, store, submit, sync } = await setup(t);
    const content = "theorem tie : True := by trivial\n";
    await submit(content);
    await sync(true);
    const [site] = await store.receiptsAfter(0, 1);
    const pr = { kind:"pr", pr:91, head:"b".repeat(40), handle:"Bob", userId:20,
      receivedAt:site.receivedAt, path:site.path, gitBlob:site.gitBlob, sha256:site.sha256, content };
    const file = join(dir, "pr.ndjson"), data = JSON.stringify(pr) + "\n";
    writeFileSync(file, data);
    await ingest(db, "pr", file, digest(data));
    const api = handler({ db, store });
    const first = async () => (await (await api(new Request(
      "https://site.test/api/queue?view=earliest&paths=" + site.path))).json()).earliest[site.path]?.seq;
    const owner = () => db.prepare("SELECT seq FROM sub_taken").get().seq;
    const { privateKey, publicKey } = generateKeyPairSync("ed25519");
    const token = random(32), auth = "Bearer " + token;
    register(db, { worker:"fixture", slots:1, tokenHash:digest(token), image:"sha256:" + random(32),
      publicKey:publicKey.export({ type:"spki", format:"pem" }) });
    set(db, "pool", "live");
    for (const seq of [2,1]) {
      assert.equal(await first(), seq);
      assert.equal(owner(), accept ? 2 : seq);
      const { job } = pool(db, auth, "claim", {});
      assert.equal(job.seq, seq);
      const result = seq === 2 && !accept ? "reject" : "accept", reason = "fixture";
      const signature = sign(null, signingBytes(job, result, reason), privateKey).toString("base64");
      pool(db, auth, "verdict", { seq, lease:job.lease, result, reason, signature }, Date.now(), () => false);
    }
    assert.equal(owner(), accept ? 2 : 1);
    assert.deepEqual(db.prepare("SELECT seq,user_id,filed_at FROM hz_credit").all()
      .map(row => [row.seq,row.user_id,row.filed_at]), [[accept ? 2 : 1,accept ? 20 : 19,site.receivedAt]]);
    assert.deepEqual((await store.receiptsAfter(0, 1))[0], site);
  }
});
