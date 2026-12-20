// Exercise the shipped shell, parser, SSH verifier, SQLite store and HTTP adapters.
// Lean itself is covered separately. The client must never need a git remote here.
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { generateKeyPairSync, sign } from "node:crypto";
import { once } from "node:events";
import { copyFileSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { promisify } from "node:util";
import { handler, server } from "../tools/hetzner/service.mjs";
import { pool, register, signingBytes } from "../tools/hetzner/pool.mjs";
import { digest, importKeys, manageKeys, open, random, set } from "../tools/hetzner/store.mjs";

const run = promisify(execFile);

test("site-only submit recovers committed work and survives credential rotation", async t => {
  const svc = await open(":memory:", true);
  t.after(() => svc.db.close());
  const { db } = svc;
  const user = { handle: "tester", userId: 7 };
  set(db, "intake", "live");
  const { token, keys } = manageKeys(db, { ...user, action: "create" });
  const api = handler(svc);
  let interrupted = false;
  const calls = [];
  const listener = server(async req => {
    const result = await api(req);
    calls.push([req.method, new URL(req.url).pathname, result.status]);
    if (req.method === "POST" && result.ok && !interrupted) {
      // The write committed, but only a gateway error reached the caller.
      interrupted = true;
      return new Response(null, { status: 502 });
    }
    return result;
  });
  try {
    listener.listen(0, "127.0.0.1");
    await once(listener, "listening");
  } catch (e) {
    if (e.code === "EPERM" && !process.env.CI) return t.skip("loopback listeners disabled here");
    throw e;
  }
  t.after(() => listener.close());

  const cwd = mkdtempSync(join(tmpdir(), "oma client "));
  t.after(() => rmSync(cwd, { force: true, recursive: true }));
  const file = p => join(cwd, p);
  for (const dir of ["tools", "proofs"]) mkdirSync(file(dir));
  copyFileSync(new URL("../tools/oma.sh", import.meta.url), file("tools/oma.sh"));
  writeFileSync(file("tools/stub"), `#!/bin/bash
[ -z "$OMA_SITE_KEY$site_key" ] || exit 99
printf '{"file":"%s","verdict":"accepted","reason":"fixture"}' "$1" > "$2"
`, { mode: 0o700 });
  writeFileSync(file("gh"), "#!/bin/sh\ntouch unexpected-gh\nexit 1\n", { mode: 0o700 });
  const base = "http://127.0.0.1:" + listener.address().port;
  const env = {
    PATH: cwd + ":" + process.env.PATH, HOME: cwd, GIT_CONFIG_NOSYSTEM: "1", GIT_ALLOW_PROTOCOL: "file",
    OMA_SITE: base, OMA_CHECK: "tools/stub", OMA_HANDLE: user.handle, OMA_SITE_KEY: token, OMA_TAKEN_CHECK: "0",
    site_key: "an inherited shell variable must not expose the token",
  };
  await run("git", ["init", "-q"], { cwd, env });
  const client = (...args) => run("bash", ["tools/oma.sh", ...args], { cwd, env, timeout: 30_000 });
  delete env.OMA_HANDLE;
  const login = await client("login");
  assert.ok(!JSON.stringify(login).includes(token));
  assert.equal(readFileSync(file(".oma/me"), "utf8").trim(), user.handle);
  env.OMA_HANDLE = "different";
  await assert.rejects(client("login"), e => e.code === 1 && e.stderr.includes("different handle"));
  env.OMA_HANDLE = user.handle;
  calls.length = 0;
  const proof = "theorem α : True := trivial\n";
  writeFileSync(file("proofs/A.lean"), proof);
  const { stdout } = await client("submit", "A");
  const { id } = db.prepare("SELECT id FROM sub_submissions").get();
  assert.deepEqual(calls, [
    ["POST", "/api/submit", 200],
    ["POST", "/api/submit", 409],
    ["GET", "/api/submissions/" + id, 200],
  ]);
  assert.ok(stdout.includes(base + "/r/1"));
  const submission = await (await fetch(base + "/api/submissions/" + id)).json();
  assert.equal(submission.handle, user.handle);
  assert.equal(submission.key_type, "site-key-v1");
  assert.equal(submission.receipts.length, 1);
  assert.equal(submission.receipts[0].sha256, digest(proof));
  assert.ok(!JSON.stringify(submission).includes(token));
  assert.equal(db.prepare("SELECT count(*) n FROM hz_pending").get().n, 1);
  assert.equal((await fetch(base + "/api/files/" + digest(proof))).status, 404);

  // Only a signed acceptance makes the checked bytes fetchable by path.
  const { privateKey, publicKey } = generateKeyPairSync("ed25519");
  const secret = random(32), auth = "Bearer " + secret;
  register(db, { worker: "test", slots: 1, image: "sha256:" + random(32), tokenHash: digest(secret),
    publicKey: publicKey.export({ type: "spki", format: "pem" }) });
  set(db, "pool", "live");
  const { job } = pool(db, auth, "claim", {});
  const signature = sign(null, signingBytes(job, "accept", "fixture"), privateKey).toString("base64");
  pool(db, auth, "verdict", { seq: job.seq, lease: job.lease, result: "accept", reason: "fixture", signature },
    Date.now(), () => false);
  rmSync(file("proofs/A.lean"));
  await client("fetch", "proofs/A.lean");
  assert.equal(readFileSync(file("proofs/A.lean"), "utf8"), proof);
  assert.equal((await (await fetch(base + "/r/1")).json()).state, "accepted");

  // A revoked key cannot enqueue work. Preserve the checked bytes across
  // a changed draft and let a new key recover them with "send".
  manageKeys(db, { ...user, action: "revoke", id: keys[0].id });
  writeFileSync(file("proofs/B.lean"), proof);
  await assert.rejects(client("submit", "B"), e => e.code === 1 && e.stderr.includes("HTTP 401"));
  assert.equal((await svc.store.head()).seq, 1);
  assert.match(readFileSync(file(".oma/batch/sending.tsv"), "utf8"), /proofs\/B\.lean/);
  writeFileSync(file("proofs/B.lean"), "a later draft");
  env.OMA_SITE_KEY = manageKeys(db, { ...user, action: "create" }).token;
  await client("send");
  assert.equal((await (await fetch(base + "/r/2")).json()).sha256, digest(proof));
  assert.equal(existsSync(file(".oma/batch/sending.tsv")), false);

  // The original SSH workflow remains usable with imported keys, offline.
  env.OMA_SSH_KEY = file("signing");
  await run("ssh-keygen", ["-q", "-t", "ed25519", "-N", "", "-f", env.OMA_SSH_KEY], { cwd, env });
  importKeys(db, { ...user, keys: [readFileSync(env.OMA_SSH_KEY + ".pub", "utf8").trim()] });
  // Switching credentials after a maintenance window keeps the manifest.
  set(db, "intake", "paused");
  delete env.OMA_HANDLE;
  writeFileSync(file(".oma/me"), "TesTer\n");
  writeFileSync(file("proofs/C.lean"), proof);
  await assert.rejects(client("submit", "C"), e => e.code === 1 && e.stderr.includes("HTTP 503"));
  const { manifest, nonce } = JSON.parse(readFileSync(file(".oma/batch/site.pending"), "utf8"));
  assert.match(manifest, /handle TesTer/);
  const before = calls.length;
  env.OMA_HANDLE = "different";
  await assert.rejects(client("send"), e => e.stderr.includes("original OMA_SITE and OMA_HANDLE"));
  assert.equal(calls.length, before);
  delete env.OMA_HANDLE;
  await client("login");
  assert.equal(readFileSync(file(".oma/me"), "utf8").trim(), user.handle);
  delete env.OMA_SITE_KEY;
  set(db, "intake", "live");
  assert.match((await client("send")).stdout, /\/r\/3/);
  const original = digest("TesTer " + nonce).slice(0, 24);
  assert.equal(db.prepare("SELECT manifest FROM sub_submissions WHERE id=?").get(original).manifest, manifest);
  assert.ok(calls.some(([method, path]) => method === "GET" && path === "/api/submissions/" + original));
  assert.equal(db.prepare("SELECT count(*) n FROM sub_receipts").get().n, 3);
  assert.equal(existsSync(file("unexpected-gh")), false);

  // A fresh checkout with the original gh account and default key path.
  delete env.OMA_HANDLE;
  delete env.OMA_SSH_KEY;
  rmSync(file(".oma/me"));
  mkdirSync(file(".ssh"));
  copyFileSync(file("signing"), file(".ssh/id_ed25519"));
  copyFileSync(new URL("../tools/oma_identity.py", import.meta.url), file("tools/oma_identity.py"));
  writeFileSync(file("gh"), `#!/bin/sh
[ "$*" = "config get user --host github.com" ] && [ "$GH_PROMPT_DISABLED" = 1 ] || exit 99
echo tester
`);
  writeFileSync(file("proofs/D.lean"), proof);
  assert.match((await client("submit", "D")).stdout, /\/r\/4/);
  assert.deepEqual(calls.at(-1), ["POST", "/api/submit", 200]);
  assert.equal(db.prepare("SELECT handle FROM sub_receipts WHERE seq=4").get().handle, user.handle);
  assert.equal(db.prepare("SELECT key_type FROM sub_submissions WHERE id=(SELECT submission FROM sub_receipts WHERE seq=4)").get().key_type, "ssh-ed25519");
});
