import { test } from "node:test";
import assert from "node:assert/strict";
import { generateKeyPairSync, verify } from "node:crypto";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { CONSENT_V1, gitBlobId, MANIFEST_HEADER } from "../lib/submitcore.ts";
import { handler } from "../tools/hetzner/service.mjs";
import { digest, manageKeys, open, random, set } from "../tools/hetzner/store.mjs";
import { pool, register, signingBytes } from "../tools/hetzner/pool.mjs";

// Exercise the deployed Python/OpenSSL code, including its JSON escaping.
// Hand the throwaway private key to the fixture via stdin, never argv.
function sign(job, result, reason, key) {
  return execFileSync("python3", ["-I", "-c", `
import json, runpy, sys, tempfile
worker = runpy.run_path(sys.argv[1])
job, result, reason, key = json.load(sys.stdin)
worker['validate'](job, 'hz1', job['image'])
with tempfile.NamedTemporaryFile() as secret:
    secret.write(key.encode())
    secret.flush()
    print(worker['sign'](job, result, reason, secret.name))
`, fileURLToPath(new URL("../tools/hetzner_worker.py", import.meta.url))], {
    input: JSON.stringify([job, result, reason, key]), encoding: "utf8", timeout: 10_000,
  }).trim();
}

test("Python signs the exact Node claim and private receipt bytes become public only at acceptance", async t => {
  const service = await open(":memory:", true), { db } = service;
  t.after(() => db.close());
  const { publicKey, privateKey } = generateKeyPairSync("ed25519", {
    publicKeyEncoding: { type: "spki", format: "pem" },
    privateKeyEncoding: { type: "pkcs8", format: "pem" },
  });
  const image = "sha256:" + random(32), secret = random(32), auth = "Bearer " + secret;
  register(db, { worker: "hz1", slots: 1, image, tokenHash: digest(secret), publicKey });
  const { token } = manageKeys(db, { action: "create", userId: 7, handle: "sam" });
  set(db, "intake", "live");
  set(db, "pool", "live");
  const api = handler(service);
  const path = "proofs/a'b.lean", content = "import Mathlib\n-- ✓\n", sha = digest(content);
  const time = new Date().toISOString().slice(0, 19) + "Z";
  const manifest = [MANIFEST_HEADER, "handle sam", "agent test", "model test", "time " + time,
    "nonce " + random(), "consent " + CONSENT_V1,
    `file ${path} ${await gitBlobId(Buffer.from(content))} ${sha}`, ""].join("\n");
  const submit = await api(new Request("https://site.test/api/submit", {
    method: "POST", headers: { authorization: "Bearer " + token },
    body: JSON.stringify({ manifest, signature: "", files: { [path]: content } }),
  }));
  assert.equal(submit.status, 200, await submit.text());
  const file = (headers = {}) => api(new Request("https://site.test/api/files/" + sha, { headers }));
  assert.equal((await file()).status, 404);
  const { job } = pool(db, auth, "claim", {});
  assert.equal(job.path, path);
  assert.equal(job.previousSha256, null);
  assert.equal(await (await file({ authorization: auth })).text(), content);
  const result = "accept", reason = '  kernel ✓\t"∀ n"\n\\ 😀 \u2028 ';
  const signature = sign(job, result, reason, privateKey);
  const valid = bytes => verify(null, bytes, publicKey, Buffer.from(signature, "base64"));
  assert.ok(valid(signingBytes(job, result, reason)));
  for (const field of ["seq", "worker", "lease", "path", "sha256", "generation", "image"]) {
    assert.ok(!valid(signingBytes({ ...job, [field]: "changed" }, result, reason)), field);
  }
  const payload = { seq: job.seq, lease: job.lease, result, reason, signature };
  for (const change of [{ reason: reason.trim() }, { result: "reject" }]) {
    assert.throws(() => pool(db, auth, "verdict", { ...payload, ...change }), /bad_signature/);
  }
  const decide = () => pool(db, auth, "verdict", payload, Date.now(), () => false);
  assert.deepEqual(decide(), { ok: true });
  assert.deepEqual(decide(), { ok: true });
  assert.equal(await (await file()).text(), content);
  assert.equal(db.prepare("SELECT count(*) AS n FROM hz_credit").get().n, 1);
});
