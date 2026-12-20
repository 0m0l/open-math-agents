import "./coordinator-tls.mjs";
// Real signed cookies, account route and coordinator. Replace only the session
// database lookup and the HTTPS transport between the two processes.
import { test } from "node:test";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { registerHooks } from "node:module";
import { newSession } from "../lib/authcore.ts";
import { handler } from "../tools/hetzner/service.mjs";
import { importKeys, open, random, siteKey, sshKeys } from "../tools/hetzner/store.mjs";

registerHooks({
  resolve(specifier, context, next) {
    if (specifier === "server-only" || specifier === "@/lib/db") {
      const stub = specifier === "server-only" ? "" :
        "export const deskOnline = true, deskCall = (...args) => globalThis.__session(...args);";
      return next("data:text/javascript," + encodeURIComponent(stub), context);
    }
    if (specifier.startsWith("@/")) return next(new URL("../" + specifier.slice(2) + ".ts", import.meta.url).href, context);
    return next(specifier, context);
  },
});
const { accountFromCookies, accountFromCookieValue, keyViewer } = await import("../lib/auth.ts");
const { POST } = await import("../app/api/account/keys/route.ts");
const site = "https://lefttosolve.test", origin = "https://intake.test";
const owner = { handle: "Alice", userId: 7 };

async function setup(t) {
  const config = {
    SESSION_SECRET: random(32), OAUTH_GITHUB_CLIENT_ID: "id", OAUTH_GITHUB_CLIENT_SECRET: "secret",
    OMA_HETZNER_ORIGIN: origin, OMA_ENROLLMENT_KEY: random(32),
  };
  for (const [k,v] of Object.entries(config)) {
    const saved = process.env[k];
    t.after(() => { if (saved === undefined) delete process.env[k]; else process.env[k] = saved; });
    process.env[k] = v;
  }
  const session = await newSession(config.SESSION_SECRET);
  const account = { account: "test", github_id: "7", identities: [{ provider:"github", handle:"Alice" }] };
  globalThis.__session = (name, args) => name === "auth_session" && args.id_hash === session.idHash ? account : null;
  t.after(() => { delete globalThis.__session; });
  const svc = await open(":memory:", true);
  t.after(() => svc.db.close());
  const api = handler(svc, { enrollmentKey: config.OMA_ENROLLMENT_KEY });
  const calls = [];
  const transport = t.mock.method(globalThis, "fetch", (url, init) => {
    const req = new Request(url, init);
    calls.push(req);
    return api(req);
  });
  const post = (body, headers = {}) => POST(new Request(site + "/api/account/keys", {
    method: "POST", headers: {
      cookie: session.cookie.split(";")[0], origin: site, "content-type":"application/json", ...headers,
    }, body: JSON.stringify(body),
  }));
  return { db: svc.db, account, calls, transport, post, session };
}

test("the original session survives the identity upgrade and optional key management", async t => {
  const { account, post, session, calls } = await setup(t);
  const header = session.cookie.split(";")[0];
  const value = header.slice(header.indexOf("=") + 1);
  delete account.github_id;
  const before = await accountFromCookieValue(value);
  assert.equal(before.account.account, account.account);
  assert.equal(before.account.githubId, undefined);
  assert.equal((await post({ action:"create" })).status, 403);
  assert.equal(calls.length, 0);
  account.github_id = "7";
  const after = await accountFromCookies(header);
  assert.equal(after.idHash, before.idHash);
  assert.equal(after.account.account, before.account.account);
  assert.equal(after.account.githubId, 7);
  const viewer = await keyViewer(after);
  assert.equal((await post({ action:"list", viewer })).status, 200);
  assert.equal(calls.length, 1);
  assert.equal((await accountFromCookieValue(value)).idHash, before.idHash);
});

test("a stale key-management tab cannot act on a different login or linked identity", async t => {
  const { account, calls, post, session } = await setup(t);
  const current = await accountFromCookies(session.cookie.split(";")[0]);
  const viewer = await keyViewer(current);
  const oldViewer = await keyViewer({ ...current, idHash: random(32) });
  assert.equal((await post({ action:"list", viewer:oldViewer })).status, 409);
  account.github_id = "8";
  for (const action of ["list","create","revoke"]) {
    const response = await post({ action, viewer, ...(action==="revoke" ? { id:random() } : {}) });
    assert.equal(response.status, 409);
    assert.deepEqual(await response.json(), { error:"account_changed" });
  }
  assert.equal(calls.length, 0);
});

test("site and SSH keys are distinguishable, independently revocable and bound to the signed session", async t => {
  const { db, calls, post } = await setup(t);
  const bytes = Buffer.from("sample public key blob");
  importKeys(db, { ...owner, keys: ["ssh-ed25519 " + bytes.toString("base64")] });
  const created = await post({ action:"create", userId:8, handle:"Bob" });
  assert.equal(created.status, 200);
  assert.equal(created.headers.get("cache-control"), "private, no-store");
  const { token, keys } = await created.json();
  assert.equal(calls[0].url, origin + "/internal/keys");
  assert.equal(calls[0].redirect, "error");
  assert.equal(calls[0].headers.has("cookie"), false);
  const ssh = keys.find(k => k.type === "ssh"), issued = keys.find(k => k.type === "site");
  assert.equal(ssh.fingerprint, "SHA256:" + createHash("sha256").update(bytes).digest("base64").replace(/=+$/, ""));
  assert.deepEqual(siteKey(db, "Bearer " + token).handle, owner.handle);
  assert.equal(db.prepare("SELECT count(*) n FROM hz_accounts WHERE user_id=8").get().n, 0);
  assert.deepEqual(await (await post({ action:"list" })).json(), { keys });
  assert.deepEqual(await (await post({ action:"revoke", id:ssh.id })).json(), { keys:[issued] });
  assert.equal(sshKeys(db, owner.handle).length, 0);
  assert.equal((await post({ action:"revoke", id:ssh.id })).status, 404);
  assert.deepEqual(await (await post({ action:"revoke", id:issued.id })).json(), { keys:[] });
  assert.throws(() => siteKey(db,"Bearer " + token), /invalid_site_key/);
});

test("the private key check discloses only membership and observes revocation immediately", async t => {
  const { db, post } = await setup(t);
  const publicKey = Buffer.from("sample public key blob").toString("base64");
  importKeys(db, { ...owner, keys: ["ssh-ed25519 " + publicKey] });
  const lookup = (handle, key = publicKey, secret = process.env.OMA_ENROLLMENT_KEY) =>
    fetch(origin + "/internal/verify-key", { method:"POST", headers:{ authorization:"Bearer " + secret },
      body:JSON.stringify({ handle, publicKey:key }) });
  assert.equal((await lookup("Alice", publicKey, random(32))).status, 401);
  assert.equal((await lookup("Alice", publicKey + " ")).status, 400);
  const good = await lookup("alice");
  assert.equal(good.headers.get("cache-control"), "no-store");
  assert.deepEqual(await good.json(), { registered:true });
  assert.deepEqual(await (await lookup("Bob")).json(), { registered:false });
  const { keys } = await (await post({ action:"list" })).json();
  await post({ action:"revoke", id:keys[0].id });
  assert.deepEqual(await (await lookup("Alice")).json(), { registered:false });
});

test("another account cannot revoke a key or take over a recycled handle", async t => {
  const { db, post, account } = await setup(t);
  const { keys, token } = await (await post({ action:"create" })).json();
  account.github_id = "8";
  assert.equal((await post({ action:"create" })).status,409);
  account.identities[0].handle = "Bob";
  assert.equal((await post({ action:"revoke", id:keys[0].id })).status,404);
  assert.equal(siteKey(db, "Bearer " + token).handle, "Alice");
});

test("cross-site requests, malformed actions and unverified identities never reach enrollment", async t => {
  const { calls, post, account } = await setup(t);
  const create = { action:"create" };
  assert.equal((await post(create, { origin:"https://other.test" })).status,403);
  assert.equal((await post(create, { "sec-fetch-site":"cross-site" })).status,403);
  assert.equal((await post(create, { cookie:"" })).status,401);
  assert.equal((await post(create, { "content-type":"text/plain" })).status,415);
  assert.equal((await post({ action:"revoke", id:"bad" })).status,400);
  assert.equal((await post({ action:"list", extra:"x".repeat(256) })).status,413);
  for (const id of [null, undefined, "1e2", "0", "9999999999999999999"]) {
    account.github_id = id;
    assert.equal((await post(create)).status,403);
  }
  account.github_id = "7";
  account.identities[0].provider = "google";
  assert.equal((await post(create)).status,403);
  for (const bad of ["http://intake.test", origin + "/other", "https://user@intake.test"]) {
    process.env.OMA_HETZNER_ORIGIN = bad;
    assert.equal((await post(create)).status,404);
  }
  assert.equal(calls.length, 0);
});

test("the browser sees only approved metadata and never receives secrets on list or errors", async t => {
  const { post, transport } = await setup(t);
  const key = { id:random(), createdAt:new Date().toISOString(), type:"site" };
  const secret = "lts_" + random(32);
  transport.mock.mockImplementation(() => Response.json({
    keys:[{ ...key, credential:secret, fingerprint:secret }], token:secret,
  }));
  assert.deepEqual(await (await post({ action:"list" })).json(), { keys:[key] });
  transport.mock.mockImplementation(() => Response.json({ keys:[{ ...key, type:"ssh", fingerprint:secret }] }));
  assert.equal((await post({ action:"list" })).status,503);
  transport.mock.mockImplementation(() => new Response(secret, { status:500 }));
  assert.deepEqual(await (await post({ action:"create" })).json(), { error:"unavailable" });
});
