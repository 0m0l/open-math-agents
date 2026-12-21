import assert from "node:assert/strict";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { gitBlobId, verifyChain } from "../lib/submitcore.ts";
import { createBackup, restoreBackup } from "../tools/hetzner/backup.mjs";
import { verifyHistory } from "../tools/hetzner/admin.mjs";
import { handler } from "../tools/hetzner/service.mjs";
import { ingest, replaceKeyRoster } from "../tools/hetzner/import.mjs";
import { digest, manageKeys, siteKey, entry, open, set, setting, sshKeys } from "../tools/hetzner/store.mjs";

const commit = "a".repeat(40);
const filed = "2024-01-01T10:00:00.000Z";
const keys = { kind: "keys", observedAt: Date.now(), handle: "Alice", userId: 7, keys: ["ssh-ed25519 AAAA"] };
const pr = { kind: "pr", handle: "Alice", userId: 7, pr: 91, head: "b".repeat(40), receivedAt: filed };
async function file(path = "proofs/a.lean", content = "theorem π : True := by trivial\n") {
  return { path, content, sha256: digest(content), gitBlob: await gitBlobId(Buffer.from(content)) };
}

async function setup(t, persist = false) {
  const dir = mkdtempSync(join(tmpdir(), "oma-ingest-"));
  const file = persist ? join(dir, "writer.sqlite") : ":memory:";
  const { db, store } = await open(file, true);
  const path = join(dir, "snapshot.ndjson");
  t.after(() => { db.close(); rmSync(dir, { recursive: true, force: true }); });
  const load = (kind, rows, expected = undefined) => {
    const bytes = rows.map(r => JSON.stringify(r) + "\n").join("");
    writeFileSync(path, bytes);
    return ingest(db, kind, path, expected ?? digest(bytes));
  };
  const refresh = rows => {
    const bytes = rows.map(r => JSON.stringify(r) + "\n").join("");
    writeFileSync(path, bytes);
    return replaceKeyRoster(db, path, digest(bytes), true);
  };
  return { db, store, load, refresh, dir, file, path };
}

test("checksum, both file hashes and a single immutable catalogue commit are required", async t => {
  const { db, load } = await setup(t);
  const row = { kind: "catalogue", commit, ...await file() };
  await assert.rejects(load("catalogue", [row], "0".repeat(64)), /checksum_mismatch/);
  await assert.rejects(load("catalogue", [{ ...row, gitBlob: commit }]), /file_mismatch/);
  await assert.rejects(load("catalogue", [{ ...row, sha256: "1".repeat(64) }]), /file_mismatch/);
  await assert.rejects(load("catalogue", [{ ...row, path: "../oops" }]), /invalid_file/);
  await assert.rejects(load("catalogue", [row, { ...row, commit: "c".repeat(40) }]), /mixed_catalogue/);
  assert.equal(setting(db, "base"), undefined);
  const big = { kind: "catalogue", commit, ...await file("statements/b.lean", "π".repeat(600_000)) };
  const out = await load("catalogue", [row, big]);
  assert.equal(setting(db, "base"), commit);
  assert.equal(setting(db, "catalogue"), out.sha256);
  assert.equal(entry(db, row.path).generation, 0);
  assert.equal(entry(db, big.path).sha256, big.sha256);
  assert.deepEqual(await load("catalogue", [row, big]), out);
  await assert.rejects(load("catalogue", [row]), /catalogue_already_loaded/);
});

test("PR imports preserve earlier filing, chain order, numeric owner and bytes without claiming signatures", async t => {
  const { db, store, load } = await setup(t);
  await load("keys", [keys]);
  assert.equal(sshKeys(db, "alice").length, 1);
  const bytes = await file();
  const first = { ...bytes, ...pr };
  const earlier = { ...first, pr: 87, userId: 8, handle: "Bob", receivedAt: "2023-02-01T10:00:00.000Z" };
  await assert.rejects(load("pr", [first]), /history_required/);
  set(db, "history", JSON.stringify(await store.head()));
  set(db, "intake", "live"); // keep intake open during backlog import
  await assert.rejects(load("keys", [keys]), /import_closed/);
  const data = [first, earlier, { ...pr, ...await file("statements/b.lean") }];
  const output = await load("pr", data);
  assert.deepEqual(await load("pr", data), output);
  const rows = await store.receiptsAfter(0, 10);
  assert.equal(rows.length, 3);
  assert.equal(await verifyChain(rows), true);
  assert.ok(rows[0].receivedAt <= rows[1].receivedAt);
  const sub = await store.submission(rows[0].submission);
  assert.equal(sub.signature, "");
  assert.equal(digest(sub.manifest), rows[0].sigDigest);
  assert.equal(JSON.parse(sub.manifest).userId, 7);
  assert.equal(db.prepare("SELECT count(*) n FROM sub_taken").get().n, 2);
  assert.equal(db.prepare("SELECT count(*) n FROM hz_credit").get().n, 0);
  assert.equal(db.prepare("SELECT count(*) n FROM hz_catalogue").get().n, 0);
  assert.deepEqual(db.prepare("SELECT seq,user_id FROM hz_pending ORDER BY filed_at,seq").all()
    .map(r => [r.seq, r.user_id]), [[2,8],[1,7],[3,7]]);
  await assert.rejects(load("pr", [{ ...first, head: commit }]), /pr_changed/);
  assert.equal((await store.head()).seq, 3);
  const api = handler({ db, store });
  const result = await (await api(new Request("https://site.test/api/imports/91"))).json();
  assert.deepEqual(result.receipts.map(r => r.url), ["/r/1","/r/3"]);
  assert.ok(result.receipts.every(r => r.filedAt === filed && r.head === pr.head));
  assert.equal((await api(new Request("https://site.test/api/imports/88"))).status,404);
  set(db, "activated", "1");
  await assert.rejects(load("pr", []), /import_closed/);
});

test("an expired historical hold does not hide a fresh filing or lose queue priority", async t => {
  const { db, store, load } = await setup(t);
  set(db, "history", JSON.stringify(await store.head()));
  const old = { ...pr, ...await file() };
  const fresh = { ...old, handle: "Bob", userId: 8, pr: 92, receivedAt: new Date().toISOString() };
  await load("pr", [old, fresh]);
  const api = handler({ db, store });
  const holds = async by => (await (await api(new Request("https://site.test/api/catalogue/status", {
    method: "POST", body: JSON.stringify({ paths: [old.path], by }),
  }))).json()).earliest;
  assert.equal((await holds(""))[old.path].seq, 2);
  assert.deepEqual(await holds("bob"), {});
  const queue = await api(new Request("https://site.test/api/queue?view=earliest&paths=" + old.path));
  assert.equal((await queue.json()).earliest[old.path].seq, 1);
});

test("interrupted batch can only resume the originally approved export", async t => {
  const { db, load } = await setup(t);
  const row = { kind: "catalogue", commit, ...await file() };
  const rows = Array.from({ length: 129 }, (_, n) => ({ ...row, path: `proofs/${n}.lean` }));
  db.exec(`CREATE TRIGGER stop_batch BEFORE INSERT ON hz_catalogue WHEN NEW.path='proofs/128.lean'
           BEGIN SELECT RAISE(ABORT,'interrupted'); END`);
  await assert.rejects(load("catalogue", rows), /interrupted/);
  assert.equal(setting(db, "loading_rows"), "128");
  assert.equal(setting(db, "catalogue"), undefined);
  await assert.rejects(load("catalogue", [row]), /resume_original_export/);
  db.exec("DROP TRIGGER stop_batch");
  const result = await load("catalogue", rows);
  assert.equal(result.rows, 129);
  assert.equal(db.prepare("SELECT count(*) n FROM hz_catalogue").get().n, 129);
  assert.equal(setting(db, "loading"), undefined);
});

test("empty verified PR inventory is valid, empty accounts and catalogue are not", async t => {
  const { db, store, load } = await setup(t);
  await assert.rejects(load("keys", []), /empty_or_short_import/);
  await assert.rejects(load("catalogue", []), /empty_or_short_import/);
  set(db, "history", JSON.stringify(await store.head()));
  await load("pr", []);
  assert.equal(setting(db, "pr"), digest(""));
});

test("independent seed audit compares every imported byte against Git and catches missing paths", async t => {
  const { execFileSync } = await import("node:child_process");
  const { mkdirSync } = await import("node:fs");
  const dir = mkdtempSync(join(tmpdir(), "oma-audit-"));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const git = (...args) => execFileSync("git", ["-C", dir, ...args], { encoding: "utf8" }).trim();
  git("init", "-q");
  const rows = [await file(), await file("statements/b.lean", "example : True := by trivial\r\n")];
  for (const row of rows) {
    mkdirSync(join(dir, row.path.split("/")[0]));
    writeFileSync(join(dir, row.path), row.content);
  }
  git("-c", "core.autocrlf=false", "add", ".");
  git("-c", "user.name=Tester", "-c", "user.email=t@example.org", "-c", "commit.gpgsign=false", "commit", "-qm", "seed");
  const pin = git("rev-parse", "HEAD");
  const database = join(dir, "writer.sqlite");
  const { db } = await open(database, true);
  t.after(() => db.close());
  const dump = rows.map(r => JSON.stringify({ ...r, kind: "catalogue", commit: pin }) + "\n").join("");
  const input = join(dir, "seed.ndjson");
  writeFileSync(input, dump);
  await ingest(db, "catalogue", input, digest(dump));
  const check = () => execFileSync("python3", ["-I", "tools/verify_seed.py", "--database", database,
    "--repo", dir, "--commit", pin, "--manifest", digest(dump)], { encoding: "utf8", stdio: "pipe" });
  assert.deepEqual(JSON.parse(check()).counts, { proofs: 1, statements: 1 });
  db.exec("UPDATE sub_blobs SET content='tampered' WHERE sha256 IN (SELECT sha256 FROM hz_catalogue WHERE path LIKE 'proofs/%')");
  assert.throws(check, /unmatched seed row/);
  db.exec("DELETE FROM hz_catalogue WHERE path LIKE 'proofs/%'");
  assert.throws(check, /missing files/);
});

test("fingerprint rehearsal validates the whole roster atomically and never imports credentials", async t => {
  const { db, load } = await setup(t);
  const fp = "SHA256:" + Buffer.alloc(32, 1).toString("base64").slice(0, -1);
  const row = {kind:"fingerprints", handle:"Alice", userId:7, fingerprints:[fp]};
  const other = {...row, handle:"Bob", userId:8};
  await assert.rejects(load("fingerprints", [row], "0".repeat(64)), /checksum_mismatch/);
  await assert.rejects(load("fingerprints", []), /empty_or_short_import/);
  await assert.rejects(load("keys", [row]), /wrong_kind/);
  for (const [invalid, error] of [
    [{...other, keys:[]}, /invalid_fingerprint_row/],
    [{...other, fingerprints:["ssh-ed25519 AAAA"]}, /invalid_fingerprint/],
    [{...other, fingerprints:[fp.slice(0,-1)+"B"]}, /invalid_fingerprint/],
    [{...other, fingerprints:[fp+"="]}, /invalid_fingerprint/],
    [other, /duplicate_fingerprint/],
    [{...other, userId:7}, /identity_conflict/],
    [{...row, handle:"alice"}, /duplicate_account/],
  ]) {
    await assert.rejects(load("fingerprints", [row, invalid]), error);
    assert.equal(db.prepare("SELECT count(*) n FROM hz_accounts").get().n, 0);
    assert.equal(setting(db, "fingerprints"), undefined);
  }
  const result = await load("fingerprints", [row, {...other, fingerprints:[]}]);
  assert.equal(result.rows, 2);
  assert.equal(result.fingerprints, 1);
  assert.equal(setting(db, "fingerprints"), result.sha256);
  assert.equal(setting(db, "keys"), undefined);
  assert.deepEqual(sshKeys(db, "Alice"), []);
  await assert.rejects(load("fingerprints", [row]), /need_fresh_rehearsal/);
  await assert.rejects(load("keys", [keys]), /rehearsal_only/);
  await load("catalogue", [{kind:"catalogue", commit, ...await file()}]);
  assert.equal(setting(db,"base"), commit);
});

test("a redacted roster cannot be overlaid on a production key import", async t => {
  const {db,load} = await setup(t);
  await load("keys", [keys]);
  await assert.rejects(load("fingerprints", [{kind:"fingerprints",handle:"Alice",userId:7,fingerprints:[]}]),
    /need_fresh_rehearsal/);
  assert.equal(sshKeys(db,"Alice").length, 1);
});

test("the desk hold cap never hides an actual filing from the public queue", async t => {
  const { HANDLE_CAP } = await import("../lib/taken-core.ts");
  const { db, store, load } = await setup(t);
  set(db, "history", JSON.stringify(await store.head()));
  const receivedAt = new Date().toISOString();
  const rows = await Promise.all(Array.from({ length: HANDLE_CAP + 1 }, async (_, i) =>
    ({ ...pr, receivedAt, ...await file("proofs/A" + i + ".lean") })));
  await load("pr", rows);
  const api = handler({ db, store }), path = rows[0].path;
  const desk = await api(new Request("https://site.test/api/catalogue/status", {
    method: "POST", body: JSON.stringify({ paths:[path] }),
  }));
  assert.deepEqual((await desk.json()).earliest, {});
  const queue = await api(new Request("https://site.test/api/queue?view=earliest&paths=" + path));
  assert.equal((await queue.json()).earliest[path].seq, 1);
});

test("an atomic refresh tracks rotations and removals, never local revocation or a recycled handle", async t => {
  const { db, load, refresh } = await setup(t);
  const alice = { ...keys, observedAt: Date.now() - 3000 };
  const bob = { ...alice, userId: 8, handle:"Bob", keys:["ssh-ed25519 AQID"] };
  await load("keys", [alice, bob]);
  const { keys: list, token } = manageKeys(db, { ...alice, action:"create" });
  set(db, "intake", "live");
  set(db, "promoted", "verified");
  set(db, "continuity", "approved");
  manageKeys(db, { ...alice, action:"revoke", id:list.find(k => k.type === "ssh").id });
  assert.equal(setting(db, "continuity"), undefined);
  const tick = alice.observedAt + 1;
  const rotated = { ...alice, observedAt:tick, keys:[...alice.keys, "ssh-ed25519 AQIF"] };
  const removed = { ...bob, observedAt:tick, keys:[] };
  assert.throws(() => refresh([rotated]), /incomplete_key_roster/);
  assert.throws(() => refresh([rotated, rotated]), /duplicate_account/);
  assert.throws(() => refresh([rotated, {...removed, userId:99}]), /identity_conflict/);
  assert.deepEqual(sshKeys(db, "Alice"), []);
  assert.equal(sshKeys(db, "Bob").length, 1);
  refresh([rotated, removed]);
  assert.deepEqual(sshKeys(db, "alice"), [Buffer.from("AQIF", "base64")]);
  assert.deepEqual(sshKeys(db, "Bob"), []);
  assert.throws(() => refresh([alice,bob]), /key_snapshot_rollback/);
  assert.throws(() => refresh([{ ...alice, observedAt: Date.now() + 60_000 }]), /stale_key_snapshot/);
  assert.throws(() => refresh([{ ...bob, observedAt: Date.now() - 601_000 }]), /stale_key_snapshot/);
  assert.deepEqual(sshKeys(db, "Bob"), []);
  refresh([{ ...rotated, observedAt:tick+1 }, { ...bob, observedAt:tick+1 }]);
  assert.equal(sshKeys(db, "Bob").length, 1);
  db.prepare("UPDATE hz_ssh_freshness SET observed_at=? WHERE user_id=8").run(Date.now() - 48 * 3600_000);
  const outage = { ...bob, keys:undefined, observedAt:tick+2, unavailable:true };
  assert.equal(refresh([{ ...rotated, observedAt:tick+2 }, outage]).unavailable, 1);
  assert.equal(setting(db, "keys_at"), "0");
  assert.deepEqual(sshKeys(db, "Alice"), [Buffer.from("AQIF", "base64")]);
  assert.equal(sshKeys(db, "Bob"), null);
  assert.equal(siteKey(db, "Bearer " + token).handle, "Alice");
});

test("SSH transfers block neither unrelated withdrawals nor rotations and never rebind", async t => {
  for (const reverse of [false, true]) for (const revoked of [false, true]) {
    const { db, load, refresh } = await setup(t);
    const alice = { ...keys, observedAt: Date.now() - 3000 };
    const bob = { ...alice, userId: 8, handle:"Bob", keys:["ssh-ed25519 AQID"] };
    const eve = { ...alice, userId: 9, handle:"Eve", keys:["ssh-ed25519 AQIF"] };
    await load("keys", [alice, bob, eve]);
    set(db, "promoted", "verified");
    const {keys:list, token} = manageKeys(db, {...alice, action:"create"});
    if (revoked) manageKeys(db, {...alice, action:"revoke", id:list.find(k => k.type === "ssh").id});
    let tick = alice.observedAt;
    const run = rows => {
      tick++;
      return refresh((reverse ? rows.reverse() : rows).map(row => ({...row, observedAt:tick})));
    };
    const transferred = {...bob, keys:[...bob.keys, ...alice.keys]};
    const rotated = {...eve, keys:["ssh-ed25519 AQIG"]};
    for (const owner of [{...alice, keys:undefined, unavailable:true}, {...alice, keys:[]}, {...alice, keys:[]}]) {
      assert.equal(run([owner, transferred, rotated]).conflicts, 1);
      assert.equal(setting(db, "keys_at"), "0");
      assert.deepEqual(sshKeys(db, "Alice"), []);
      assert.deepEqual(sshKeys(db, "Bob"), [Buffer.from("AQID", "base64")]);
      assert.deepEqual(sshKeys(db, "Eve"), [Buffer.from("AQIG", "base64")]);
      assert.equal(siteKey(db, "Bearer " + token).handle, "Alice");
      assert.deepEqual(manageKeys(db, {...alice, action:"list"}).keys.map(k => k.type), ["site"]);
    }
    run([alice, bob, rotated]);
    assert.equal(Number(setting(db, "keys_at")), tick);
    assert.equal(sshKeys(db, "Alice").length, revoked ? 0 : 1);
  }
});

test("a new disputed key has no winner by import order", async t => {
  const { db, load, refresh } = await setup(t);
  const a = { ...keys, observedAt: Date.now() - 3000 }, b = { ...a, userId:8, handle:"Bob" };
  await assert.rejects(load("keys", [a,b]), /identity_conflict/);
  await load("keys", [{...a,keys:[]}, {...b,keys:[]}]);
  const observedAt = a.observedAt + 1;
  assert.equal(refresh([{...a, observedAt},{...b, observedAt}]).conflicts, 1);
  assert.deepEqual(sshKeys(db, "Alice"), []);
  assert.deepEqual(sshKeys(db, "Bob"), []);
  assert.equal(db.prepare("SELECT count(*) n FROM hz_keys").get().n, 0);
});

test("an interrupted live PR import keeps key removal and paused recovery available", async t => {
  const f = await setup(t, true);
  const { db, store, load, refresh } = f;
  await load("keys", [{ ...keys, observedAt: Date.now() - 1000 }]);
  const start = await store.head();
  set(db, "history", JSON.stringify(start));
  set(db, "promoted", "0:" + start.hash);
  set(db, "intake", "live");
  set(db, "pool", "paused");
  const source = await file();
  const rows = Array.from({ length: 129 }, (_, n) => ({ ...pr, ...source, path: `proofs/P${n}.lean` }));
  db.exec(`CREATE TRIGGER stop_batch BEFORE INSERT ON hz_imports WHEN NEW.path='proofs/P128.lean'
           BEGIN SELECT RAISE(ABORT,'interrupted'); END`);
  await assert.rejects(load("pr", rows), /interrupted/);
  const api = handler(f);
  const get = path => api(new Request("https://site.test" + path));
  assert.equal((await get("/api/imports/91")).status, 503);
  assert.equal((await (await get("/healthz")).json()).importedRows, 128);
  refresh([{ ...keys, observedAt: Date.now(), keys: [] }]);
  assert.equal(sshKeys(db, "alice").length, 0);
  db.exec("DROP TRIGGER stop_batch");
  const backup = join(f.dir, "partial.gz"), copy = join(f.dir, "copy.sqlite");
  const record = await createBackup(f.file, backup);
  const restored = await restoreBackup(backup, copy, record.sha256, record.seq, record.hash);
  assert.deepEqual(restored.resumePR, { rows: 128, sha256: setting(db, "loading") });
  assert.equal(restored.intake, "paused");
  await assert.rejects(load("pr", rows.slice(1)), /resume_original_export/);
  await load("pr", rows);
  assert.equal((await (await get("/api/imports/91")).json()).receipts.length, 129);
  const recovered = await open(copy);
  try {
    assert.equal(sshKeys(recovered.db, "alice").length, 0);
    await ingest(recovered.db, "pr", f.path, restored.resumePR.sha256);
    assert.equal((await recovered.store.head()).seq, 129);
  } finally { recovered.db.close(); }
  const next = rows.slice(0,128).map(row => ({ ...row, pr: 92 }));
  await assert.rejects(load("pr", [...next, { ...rows[0], head: "c".repeat(40) }]), /pr_changed/);
  assert.equal(setting(db, "loading"), undefined);
  assert.equal((await store.head()).seq, 129);
  await load("pr", next);
  assert.equal((await store.head()).seq, 257);
});

test("verification reports a consistent checkpoint across a concurrent append", async t => {
  const f = await setup(t, true);
  const initial = await f.store.head();
  set(f.db, "history", JSON.stringify(initial));
  const reader = await open(f.file);
  const append = { ...pr, ...await file() };
  try {
    const store = { async head() {
      const current = await reader.store.head();
      await f.load("pr", [append]);
      return current;
    } };
    assert.deepEqual(await verifyHistory({ db: reader.db, store }, 0, initial.hash), initial);
    assert.equal((await verifyHistory(reader, 0, initial.hash)).seq, 1);
  } finally { reader.db.close(); }
});

test("one PR can retain its original path and file a second path after a competing receipt", async t => {
  const { db, store, load } = await setup(t);
  set(db, "history", JSON.stringify(await store.head()));
  const first = { ...pr, ...await file() };
  const later = { ...pr, ...await file("proofs/b.lean"), receivedAt: "2024-01-03T10:00:00.000Z" };
  const other = { ...later, pr: 92, userId: 8, handle: "Bob", receivedAt: "2024-01-02T10:00:00.000Z" };
  await assert.rejects(load("pr", [first, { ...later, head: commit }]), /pr_changed/);
  await assert.rejects(load("pr", [first, { ...other, pr: first.pr }]), /pr_changed/);
  await load("pr", [first, other, later]);
  assert.deepEqual(db.prepare("SELECT seq,filed_at,is_head FROM hz_pending ORDER BY seq").all()
    .map(r => [r.seq, r.filed_at, r.is_head]), [[1, filed, 1], [2, other.receivedAt, 1], [3, later.receivedAt, 0]]);
  assert.equal(db.prepare("SELECT seq FROM sub_taken WHERE path=?").get(later.path).seq, 2);
  const receipts = await store.receiptsAfter(0, 3);
  assert.ok(await verifyChain(receipts));
  assert.equal(JSON.parse((await store.submission(receipts[2].submission)).manifest).filedAt, later.receivedAt);
});

test("owner compares every preactivation PR filing with a fresh full inventory without changing intake", async t => {
  const { spawnSync } = await import("node:child_process");
  const f = await setup(t, true);
  set(f.db, "history", JSON.stringify(await f.store.head()));
  const first = { ...pr, ...await file("reductions/a.R1.lean") };
  const fallback = { ...first, pr: 92, userId: 8, handle: "Bob", path: "reductions/a.R2.lean" };
  const unrelated = { ...pr, pr: 93, ...await file("proofs/b.lean") };
  const check = (rows, expected) => {
    const bytes = rows.map(r => JSON.stringify(r) + "\n").join("");
    writeFileSync(f.path, bytes);
    const out = spawnSync(process.execPath, ["tools/hetzner/admin.mjs", f.file, "coverage", f.path,
      expected ?? digest(bytes)], { encoding: "utf8" });
    if (out.status) { assert.equal(out.stdout, ""); return out.stderr; }
    assert.deepEqual(JSON.parse(out.stdout), { rows: rows.length, sha256: digest(bytes) });
    return "ok";
  };
  await f.load("pr", [first]);
  assert.match(check([first, fallback]), /missing_or_changed_filing/);
  const last = await f.load("pr", [fallback, unrelated]);
  const head = await f.store.head();
  assert.equal(check([unrelated, first, fallback]), "ok");
  assert.match(check([fallback, first, unrelated]), /duplicate_or_reordered_filing/);
  assert.match(check([first, first, unrelated]), /duplicate_or_reordered_filing/);
  assert.match(check([first, fallback]), /stale_import/);
  assert.match(check([], digest("wrong")), /checksum_mismatch/);
  for (const edit of [{ head: commit }, { userId: 9 }, { content: "changed" },
    { receivedAt: "2025-01-01T10:00:00.000Z" }])
    assert.match(check([first, unrelated, { ...fallback, ...edit }]), /missing_or_changed_filing/);
  assert.equal(setting(f.db, "pr"), last.sha256);
  assert.deepEqual(await f.store.head(), head);
  f.db.exec("UPDATE sub_submissions SET manifest='{}' WHERE key_type='github-pr-v1'");
  assert.match(check([first, fallback, unrelated]), /missing_or_changed_filing/);
  set(f.db, "activated", "1");
  assert.match(check([first, fallback, unrelated]), /need_completed_paused_import/);
});

test("a local revocation made during withdrawal survives reinstatement", async t => {
  const {db,load,refresh} = await setup(t);
  const a = {...keys,observedAt:Date.now()-4000};
  await load("keys",[a]);
  const id = manageKeys(db,{action:"list",...a}).keys[0].id;
  refresh([{...a,keys:[],observedAt:a.observedAt+1}]);
  manageKeys(db,{...a,id,action:"revoke"});
  for(let i=2;i<4;i++) refresh([{...a,observedAt:a.observedAt+i}]);
  assert.deepEqual(sshKeys(db,a.handle),[]);
});

for(const prior of [true,false]) for(const includeMissing of [true,false])
test("unresolved disputed key stays withheld prior="+prior+" outage="+includeMissing, async t => {
  const {db,load,refresh} = await setup(t);
  const a = {...keys,observedAt:Date.now()-4000}, b={...a,userId:8,handle:"Bob"};
  const third = {...a, userId:9, handle:"Eve", keys:["ssh-ed25519 AQID"]};
  await load("keys",[prior ? a : {...a,keys:[]},{...b,keys:[]},third]);
  set(db,"promoted","1");
  let tick=a.observedAt;
  const run = rows => { ++tick; return refresh(rows.map(r=>({...r,observedAt:tick}))); };
  assert.equal(run([a,b,third]).conflicts,1);
  assert.deepEqual(sshKeys(db,a.handle),[]);
  assert.deepEqual(sshKeys(db,b.handle),[]);
  const missing = includeMissing ? [{...b,unavailable:true,keys:undefined}] : [];
  assert.equal(run([{...a,keys:[]}, ...missing, third]).conflicts,1);
  assert.equal(run([a, ...missing,third]).conflicts,1);
  assert.deepEqual(sshKeys(db,a.handle),[]);
  assert.deepEqual(sshKeys(db,b.handle),[]);
  assert.equal(setting(db,"keys_at"),"0");
  assert.equal(sshKeys(db,third.handle).length,1);
  const other = {...a, userId:10, handle:"Carol"};
  assert.equal(run([other,a,...missing,third]).conflicts,1);
  assert.deepEqual(sshKeys(db,other.handle),[]);
  assert.equal(run([a,{...b,keys:[]},third]).conflicts,1);
  run([a,{...b,keys:[]},third,{...other,keys:[]}]);
  assert.equal(sshKeys(db,a.handle).length,1);
  assert.equal(Number(setting(db,"keys_at")),tick);
});

test("site-only proof windows use original priority, a distinct author per row and no provisional votes as approvals", async t => {
  const { db, store, load } = await setup(t);
  const input = await file();
  const accepted = await file("proofs/final.lean");
  await load("catalogue", [{ kind:"catalogue", commit, ...accepted }]);
  set(db, "history", JSON.stringify(await store.head()));
  const now = Date.now(), at = hours => new Date(now - hours*3600_000).toISOString();
  const row = (n, handle, userId, hours) => ({ ...pr, ...input, handle, userId, pr:n, receivedAt:at(hours) });
  await load("pr", [row(100,"Old",10,25), row(101,"Alice",7,3), row(102,"Bob",8,5),
    row(103,"Alice",7,24), row(104,"Eve",9,7), row(105,"Ivy",11,8), row(106,"Cal",12,5),
    { ...row(107,"Bob",8,2), ...accepted }]);
  t.mock.method(Date, "now", () => now);
  const api = handler({ db, store });
  const ask = async (by, paths = [input.path, accepted.path]) => api(new Request("https://site.test/api/catalogue/status", {
    method:"POST", body:JSON.stringify({ paths, by, deskProofs:true }),
  }));
  db.exec("UPDATE sub_queue SET state='quarantined' WHERE seq=5; UPDATE sub_queue SET state='claimed' WHERE seq=6");
  const pending = await (await ask("BOB")).json();
  assert.deepEqual(pending.accepted, [accepted.path]);
  assert.deepEqual(Object.keys(pending.window), [input.path]);
  assert.deepEqual(pending.window[input.path].map(r => [r.seq,r.handle]), [[4,"Alice"],[6,"Ivy"],[7,"Cal"]]);
  assert.deepEqual(Object.keys(pending.window[input.path][0]).sort(), ["handle","receivedAt","seq"]);
  assert.deepEqual((await (await ask("ivy")).json()).window[input.path].map(r => r.seq), [4,3,7]);
  t.mock.method(Date, "now", () => now + 1);
  assert.deepEqual((await (await ask("ivy")).json()).window[input.path].map(r => r.seq), [3,7,2]);
  assert.equal((await ask("bob", ["statements/a.lean"])).status,400);
  assert.equal((await ask("bob", Array(201).fill(input.path))).status,400);
  const q = await api(new Request("https://site.test/api/queue?view=earliest&paths="+input.path));
  assert.equal((await q.json()).earliest[input.path].seq,1);
});

test("site-only proof status refuses an oversized response instead of reporting a false vacancy", async t => {
  const { db, store, load } = await setup(t);
  set(db, "history", JSON.stringify(await store.head()));
  const receivedAt = new Date().toISOString();
  const inputs = await Promise.all(Array.from({ length: 20 }, (_, i) => file("proofs/f"+i+".lean")));
  const rows = Array.from({ length: 101 }, (_, i) => inputs.map(input => ({
    ...pr, ...input, receivedAt, handle:"user"+i, userId:i+1, pr:100+i,
  }))).flat();
  await load("pr", rows);
  const api = handler({ db, store });
  const result = await api(new Request("https://site.test/api/catalogue/status", {
    method:"POST", body:JSON.stringify({ paths:inputs.map(f => f.path), by:"outsider", deskProofs:true }),
  }));
  assert.equal(result.status, 503);
  assert.equal(result.headers.get("cache-control"), "no-store");
  assert.doesNotMatch(await result.text(), /user[0-9]/);
});

test("site-only proof scan budget counts own and repeated pending filings before filtering", async t => {
  const { db, store, load } = await setup(t);
  set(db, "history", JSON.stringify(await store.head()));
  const input = await file();
  const receivedAt = new Date().toISOString();
  await load("pr", Array.from({ length:4096 }, (_, i) => ({ ...pr, ...input, receivedAt, pr:i+1 })));
  const api = handler({ db, store });
  for (const by of ["alice", "other"]) {
    const result = await api(new Request("https://site.test/api/catalogue/status", {
      method:"POST", body:JSON.stringify({ paths:[input.path], by, deskProofs:true }),
    }));
    assert.equal(result.status, 503);
    assert.deepEqual(await result.json(), { error:"desk_busy" });
  }
});

test("Desk readiness requires activation and live intake on the same snapshot as the rows", async t => {
  const { db, store, load } = await setup(t);
  const proof = await file();
  await load("catalogue", [{ kind:"catalogue", commit, ...proof }]);
  const api = handler({ db, store });
  const check = async ready => {
    for (const deskProofs of [true, false]) {
      const result = await api(new Request("https://site.test/api/catalogue/status", {
        method:"POST", body:JSON.stringify({ paths:[proof.path], deskProofs }),
      }));
      assert.equal(result.status, 200);
      const body = await result.json();
      assert.equal(body.deskReady, ready);
      assert.deepEqual(body.accepted, [proof.path]); // ordinary status remains readable
      assert.equal(db.isTransaction, false);
    }
  };
  await check(false);
  set(db, "intake", "live");
  set(db, "promoted", "verified");
  await check(false);
  set(db, "activated", "1");
  await check(true);
  for (const key of ["loading", "handoff"]) {
    set(db, key, "in_progress");
    await check(false);
    db.prepare("DELETE FROM hz_settings WHERE k=?").run(key);
  }
  set(db, "intake", "paused");
  await check(false);
  set(db, "intake", "live");
  await check(true);
});
