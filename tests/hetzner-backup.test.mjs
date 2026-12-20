import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { generateKeyPairSync } from "node:crypto";
import { existsSync, mkdtempSync, readFileSync, readdirSync, rmSync, statSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { CONSENT_V1, gitBlobId, MANIFEST_HEADER } from "../lib/submitcore.ts";
import { control } from "../tools/hetzner/admin.mjs";
import { createBackup, restoreBackup } from "../tools/hetzner/backup.mjs";
import { authenticate, pool, register } from "../tools/hetzner/pool.mjs";
import { handler } from "../tools/hetzner/service.mjs";
import { digest, manageKeys, open, random, set, setting } from "../tools/hetzner/store.mjs";

async function setup(t) {
  const dir = mkdtempSync(join(tmpdir(), "hz-backup-")), file = join(dir, "writer.sqlite");
  const svc = await open(file, true), { db, store } = svc;
  t.after(() => { db.close(); rmSync(dir, { recursive: true, force: true }); });
  const api = handler(svc);
  const migration = await store.head();
  set(db, "history", JSON.stringify(migration));
  set(db, "promoted", "0:" + migration.hash);
  for (const k of ["keys", "catalogue", "reviews", "pr"]) set(db, k, "done");
  const auth = random(32);
  for (const worker of ["one","two"]) {
    register(db, { worker, tokenHash: digest(worker === "one" ? auth : random()), slots: 2,
      publicKey: generateKeyPairSync("ed25519").publicKey.export({ type: "spki", format: "pem" }),
      image: "sha256:" + digest("test") });
  }
  control(db, "intake", ["0", migration.hash, "0", migration.hash]);
  set(db, "activated", "1"); // Existing deployment, resuming after a pause.
  control(db, "activate", ["0", migration.hash]);
  const { token } = manageKeys(db, { action: "create", handle: "sam", userId: 7 });
  const path = "proofs/a.lean", text = "theorem π := True\n";
  const manifest = [MANIFEST_HEADER, "handle sam", "agent agent", "model model",
    "time "+new Date().toISOString().slice(0,19)+"Z", "nonce "+random(), "consent "+CONSENT_V1,
    ["file",path,await gitBlobId(Buffer.from(text)),digest(text)].join(" "), ""].join("\n");
  const post = () => api(new Request("https://site.test/api/submit", { method:"POST",
    headers: { authorization: "Bearer " + token }, body: JSON.stringify({ manifest, signature:"", files:{ [path]: text } }) }));
  assert.equal((await post()).status,200);
  const lease = pool(db, "Bearer " + auth, "claim", {}).job;
  const archive = join(dir, "snapshot.gz"), output = join(dir, "restored.sqlite");
  const { seq, hash } = await store.head();
  const create = () => createBackup(file, archive);
  const restore = (sum, n = seq, h = hash) => restoreBackup(archive, output, sum, n, h);
  return { dir, db, file, archive, output, create, restore, seq, hash, migration, lease, auth };
}

test("online WAL backup captures only committed rows and restores paused under a fresh lease", async t => {
  const { db, archive, output, create, restore, seq, hash, migration, lease, auth } = await setup(t);
  db.exec("BEGIN IMMEDIATE");
  set(db, "uncommitted", "true");
  const record = await create();
  db.exec("ROLLBACK");
  assert.deepEqual(record, { seq, hash, sha256: digest(readFileSync(archive)) });
  assert.equal(statSync(archive).mode & 0o777, 0o600);
  assert.equal(setting(db, "pool"), "live");
  assert.equal(setting(db, "intake"), "live");
  assert.equal(db.prepare("SELECT claim FROM sub_queue").get().claim, lease.lease);
  const result = await restore(record.sha256);
  assert.deepEqual(result, { seq, hash, intake: "paused", pool: "paused", migration });
  assert.equal(statSync(output).mode & 0o777, 0o600);
  const loaded = await open(output);
  try {
    assert.equal(setting(loaded.db, "uncommitted"), undefined);
    assert.equal((await handler(loaded)(new Request("https://site.test/healthz"))).status, 503);
    assert.equal(loaded.db.prepare("SELECT state FROM sub_queue").get().state, "queued");
    assert.throws(() => control(loaded.db, "activate"), /activation_blocked/);
    const checkpoint = ["0", migration.hash], witness = [String(seq), hash];
    for (const bad of [[], checkpoint, [String(seq+1), hash], [String(seq), digest("fork")], ["01", hash]]) {
      assert.throws(() => control(loaded.db, "intake", [...checkpoint, ...bad]), /live_head_mismatch/);
      assert.equal(setting(loaded.db, "intake"), "paused");
    }
    assert.throws(() => control(loaded.db, "intake", [...witness, ...witness]), /handoff_incomplete/);
    control(loaded.db, "intake", [...checkpoint, ...witness]);
    for (const bad of [[], checkpoint, [String(seq+1), hash], [String(seq), digest("fork")]]) {
      assert.throws(() => control(loaded.db, "activate", bad), /live_head_mismatch/);
      assert.equal(setting(loaded.db, "pool"), "paused");
    }
    control(loaded.db, "activate", witness);
    assert.throws(() => pool(loaded.db, "Bearer " + auth, "renew", lease), /stale_claim/);
    const fresh = pool(loaded.db, "Bearer " + auth, "claim", {}).job;
    assert.equal(fresh.seq, lease.seq);
    assert.notEqual(fresh.lease, lease.lease);
  } finally { loaded.db.close(); }
});

test("the final archive preserves revocations even when the receipt log is unchanged", async t => {
  const { db, dir, file, output, create, restore, auth } = await setup(t);
  const old = await create();
  control(db, "pause");
  control(db, "stop-intake");
  const account = { handle: "sam", userId: 7 };
  const keys = db => manageKeys(db, { ...account, action: "list" }).keys;
  manageKeys(db, { ...account, action: "revoke", id: keys(db)[0].id });
  control(db, "revoke", ["one"]);

  const archive = join(dir, "final.gz");
  const final = await createBackup(file, archive);
  assert.equal(final.seq, old.seq);
  assert.equal(final.hash, old.hash);
  await assert.rejects(restore(final.sha256), /archive_mismatch/);
  await restoreBackup(archive, output, final.sha256, final.seq, final.hash);
  const copy = await open(output);
  try {
    assert.equal(keys(copy.db).length, 0);
    assert.throws(() => authenticate(copy.db, "Bearer " + auth), /unauthorized/);
  } finally { copy.db.close(); }
});

test("CLI cannot reopen a promoted copy using an older prefix or a prior verification", async t => {
  const { create, restore, output, migration, seq, hash } = await setup(t);
  await restore((await create()).sha256);
  const old = ["0", migration.hash], tip = [String(seq), hash];
  const run = (...args) => spawnSync(process.execPath, ["--experimental-strip-types", "tools/hetzner/admin.mjs",
    output, ...args], { encoding:"utf8" });
  assert.equal(run("verify", ...old).status, 0); // A historical prefix verifies but cannot authorize serving.
  assert.match(run("intake", ...old).stderr, /live_head_mismatch/);
  assert.equal(run("intake", ...old, ...tip).status, 0);
  assert.match(run("activate").stderr, /live_head_mismatch/);
  assert.match(run("activate", String(seq+1), digest("later")).stderr, /live_head_mismatch/);
  assert.equal(run("stop-intake").status, 0);
  assert.match(run("intake", ...old, ...old).stderr, /live_head_mismatch/);
  assert.equal(run("intake", ...old, ...tip).status, 0);
  assert.equal(run("activate", ...tip).status, 0);
});

test("restore releases held bytes from hourly quotas and preserves committed bytes", async t => {
  const { db, output, create, restore } = await setup(t);
  const totals = connection => connection.prepare("SELECT hour,bytes FROM sub_reserve_hours ORDER BY hour").all();
  const committed = totals(db);
  assert.equal(committed.length, 1);
  db.exec(`INSERT INTO sub_reserve SELECT 'pending','token',handle,at,100,'held' FROM sub_reserve WHERE state='done';
    UPDATE sub_reserve_hours SET bytes=bytes+100`);
  const { sha256 } = await create();
  await restore(sha256);
  const loaded = await open(output);
  try {
    assert.equal(loaded.db.prepare("SELECT count(*) n FROM sub_reserve WHERE state='held'").get().n, 0);
    assert.deepEqual(totals(loaded.db), committed);
    assert.equal(totals(db)[0].bytes, committed[0].bytes + 100);
  } finally { loaded.db.close(); }
});

test("rejects overwrites, leftover sidecars and a mismatched independently saved head", async t => {
  const { dir, file, archive, output, create, restore, seq } = await setup(t);
  const { sha256 } = await create();
  await assert.rejects(create(), /destination_in_use/);
  await assert.rejects(restoreBackup(archive, file, sha256, seq, "bad"), /destination_in_use/);
  await assert.rejects(restore(sha256, seq+1), /checkpoint_mismatch/);
  await assert.rejects(restore(sha256, seq, "a".repeat(64)), /checkpoint_mismatch/);
  await assert.rejects(restore(digest("different")), /archive_mismatch/);
  assert.equal(existsSync(output), false);
  writeFileSync(output + "-wal", "old");
  await assert.rejects(restore(sha256), /destination_in_use/);
  assert.equal(readdirSync(dir).some(f => f.startsWith(".hz-backup-")), false);
});

test("incomplete handoff, damaged bodies and chain corruption never publish an archive", async t => {
  const { db, create, archive } = await setup(t);
  set(db, "loading", "pr");
  await assert.rejects(create(), /handoff_incomplete/);
  db.exec("DELETE FROM hz_settings WHERE k='loading'; UPDATE sub_blobs SET content='other'");
  await assert.rejects(create(), /bad_body/);
  db.exec("UPDATE sub_receipts SET handle='other'");
  await assert.rejects(create(), /invalid_receipt_chain/);
  assert.equal(existsSync(archive), false);
});

test("CLI verify cannot initialize a missing path or modify a paused recovery image", async t => {
  const { db, file, dir, output, create, restore, seq, hash } = await setup(t);
  const check = (file, expected) => spawnSync(process.execPath, ["tools/hetzner/admin.mjs",
    file, "verify", String(seq), expected], { encoding:"utf8" });
  db.exec("BEGIN IMMEDIATE");
  try {
    db.exec("UPDATE sub_receipts SET handle='uncommitted'");
    assert.equal(check(file, hash).status, 0);
  } finally { db.exec("ROLLBACK"); }
  await restore((await create()).sha256);
  const before = digest(readFileSync(output));
  const result = check(output, hash);
  assert.equal(result.status, 0, result.stderr);
  assert.equal(JSON.parse(result.stdout).hash, hash);
  assert.equal(digest(readFileSync(output)), before);
  assert.match(check(output, digest("different")).stderr, /checkpoint_mismatch/);
  assert.equal(digest(readFileSync(output)), before);
  for (const action of ["verify","coverage","links","statements","statement-file","fence"]) {
    const missing = join(dir, "absent.sqlite");
    const result = spawnSync(process.execPath, ["tools/hetzner/admin.mjs", missing, action]);
    assert.notEqual(result.status, 0);
    assert.equal(existsSync(missing), false, action);
  }
});
