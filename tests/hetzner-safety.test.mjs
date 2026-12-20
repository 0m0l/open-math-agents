import "./coordinator-tls.mjs";
import assert from "node:assert/strict";
import { test } from "node:test";
import { once } from "node:events";
import { createServer } from "node:http";
import { join } from "node:path";
import { tmpdir } from "node:os";
import { mkdtempSync, rmSync, writeFileSync, readFileSync } from "node:fs";
import { generateKeyPairSync, sign } from "node:crypto";
import { submissionIngress, catalogueSource } from "../lib/hetzner.ts";
import { mathSourceUrl } from "../lib/site.ts";
import { CONSENT_V1, gitBlobId, MANIFEST_HEADER } from "../lib/submitcore.ts";
import { d1 } from "../tools/hetzner/sqlite.mjs";
import { control, fence, reviews, verifyHistory } from "../tools/hetzner/admin.mjs";
import { digest, manageKeys, open, random, setting, set } from "../tools/hetzner/store.mjs";
import { handler } from "../tools/hetzner/service.mjs";
import { pool, register, reviewStatement, signingBytes } from "../tools/hetzner/pool.mjs";

async function setup(t) {
  const svc = await open(":memory:", true), { db } = svc;
  t.after(() => db.close());
  const api = handler(svc);
  function worker(name, image = "sha256:" + "1".repeat(64)) {
    const { publicKey, privateKey } = generateKeyPairSync("ed25519");
    const token = random(32), auth = "Bearer " + token;
    register(db, { worker: name, tokenHash: digest(token), slots: 2, image,
      publicKey: publicKey.export({ type: "spki", format: "pem" }) });
    const call = (action, data, at, sample = false) => pool(db, auth, action, data, at, () => sample);
    const claim = at => call("claim", {}, at).job;
    function verdict(job, result, reason = "test", at, sample) {
      const signature = sign(null, signingBytes(job, result, reason), privateKey).toString("base64");
      return call("verdict", { seq: job.seq, lease: job.lease, result, reason, signature }, at, sample);
    }
    return { call, claim, verdict };
  }
  const who = { userId: 7, handle: "sam" };
  const { token } = manageKeys(db, { action: "create", ...who });
  const a = worker("hz1"), b = worker("hz2");
  const head = await svc.store.head();
  set(db, "history", JSON.stringify(head));
  for (const k of ["keys","catalogue","reviews","pr"]) set(db,k,"checked");
  set(db, "promoted", "0:"+head.hash);
  control(db, "intake", ["0",head.hash,"0",head.hash]);
  set(db, "activated", "1"); // Existing deployment, resuming after a pause.
  control(db, "activate", ["0",head.hash]);
  async function submit(path, content = random(), handle = who.handle) {
    const manifest = [MANIFEST_HEADER, "handle "+handle, "agent agent", "model model",
      "time "+new Date().toISOString().slice(0,19)+"Z", "nonce "+random(), "consent "+CONSENT_V1,
      ["file",path,await gitBlobId(Buffer.from(content)),digest(content)].join(" "), ""].join("\n");
    return api(new Request("https://site.test/api/submit", {
      method: "POST", headers: { authorization: "Bearer " + token },
      body: JSON.stringify({ manifest, signature: "", files: { [path]: content } }),
    }));
  }
  return { ...svc, a, b, submit, api, worker };
}

test("checker rotation cannot mix releases across hosts or reactivate with a single identity", async t => {
  const { db, worker } = await setup(t);
  const image = "sha256:" + random(32);
  assert.throws(() => worker("hz3", image), /checker_image_mismatch/);
  control(db, "pause");
  // A pre-upgrade registration must also be caught at activation.
  db.prepare("UPDATE hz_workers SET image=? WHERE worker='hz1'").run(image);
  assert.throws(() => control(db, "activate"), /activation_blocked/);
  control(db, "revoke", ["hz1"]);
  assert.throws(() => worker("hz3", image), /checker_image_mismatch/);
  control(db, "revoke", ["hz2"]);
  worker("hz3", image);
  assert.throws(() => control(db, "activate"), /activation_blocked/);
  worker("hz4", image);
  control(db, "activate", ["0","0".repeat(64)]);
  assert.equal(setting(db, "pool"), "live");
  control(db, "revoke", ["hz3"]);
  control(db, "revoke", ["hz4"]);
  worker("hz5");
  assert.equal(setting(db, "pool"), "paused");
});

test("atomic legacy fence checks reservations, duplicate-only submissions and single writer", async t => {
  const { db } = await open(":memory:", true);
  t.after(() => db.close());
  const zero = "0".repeat(64);
  set(db, "history", JSON.stringify({ seq: 0, hash: zero }));
  set(db, "intake", "live");
  set(db, "handoff", "0:"+zero);
  set(db, "history_count", "0");
  set(db, "history_tail", "0");
  assert.throws(() => fence(db), /unsafe_fence/);
  set(db, "history_queue_revision", "0");
  assert.throws(() => fence(db), /identity_continuity_required/);
  const attest = () => {
    set(db, "approved_roster", JSON.stringify([[7,"sam"]]));
    set(db, "keys_at", Date.now());
    set(db, "continuity", digest(JSON.stringify(["history","history_tail","keys"].map(k => setting(db, k)))));
  };
  attest();
  const sql = fence(db);
  assert.throws(() => db.prepare(sql), /hz_tail/);
  db.exec(readFileSync(new URL("../tools/hetzner/prepare.sql", import.meta.url), "utf8"));
  db.prepare("INSERT INTO sub_reserve VALUES ('key','token','sam',?,50,'held')").run(new Date().toISOString());
  assert.equal(db.prepare(sql).get(), undefined);
  db.exec("DELETE FROM sub_reserve");
  db.exec("INSERT INTO sub_submissions VALUES ('sid','sam','t','','','m','s','ssh',1,0,'live','[]')");
  assert.equal(db.prepare(sql).get(), undefined);
  assert.equal(db.prepare("SELECT id FROM hz_tail").get().id, "sid");
  assert.throws(() => fence(db), /unsafe_fence/);
  set(db, "history_count", "1");
  set(db, "history_tail", "1");
  assert.throws(() => fence(db), /identity_continuity_required/);
  attest();
  const fresh = fence(db);
  assert.equal(db.prepare(fresh).get().v, "0:" + zero);
  assert.equal(db.prepare(fresh).get(), undefined);
  assert.throws(() => db.exec("INSERT INTO sub_reserve VALUES ('k','t','sam','t',1,'held')"), /retired/);
  assert.throws(() => db.exec("INSERT INTO sub_submissions VALUES ('new','sam','t','','','m','s','ssh',1,0,'live','[]')"), /retired/);
});

test("in-flight POST crossing the fence transfers once, only public routes and necessary headers pass through", async t => {
  const { db } = await open(":memory:", true);
  t.after(() => db.close());
  let legacy = 0, calls = 0;
  const binding = { OMA_HANDOFF_ORIGIN: "https://coordinator.test", OMA_HANDOFF_KEY: random(32), SUBMISSIONS: d1(db) };
  t.mock.method(globalThis, "fetch", async (url, init) => {
    calls++;
    assert.equal(url, "https://coordinator.test/api/submit");
    assert.deepEqual(Object.keys(Object.fromEntries(init.headers)).sort(), ["authorization","content-type","x-oma-checkpoint","x-oma-handoff"]);
    assert.equal(init.headers.get("x-oma-checkpoint"), "checkpoint");
    assert.equal(init.headers.get("x-oma-handoff"), binding.OMA_HANDOFF_KEY);
    assert.equal(await new Response(init.body).text(), "payload");
    return Response.json({ ok: true });
  });
  const req = new Request("https://lefttosolve.com/api/submit", {
    method: "POST", body: "payload", headers: { authorization: "Bearer lts_test", cookie: "secret", "x-oma-secret": "private" },
  });
  const result = await submissionIngress(req, binding, async () => {
    legacy++;
    assert.equal(await req.text(), "payload");
    db.exec("INSERT INTO sub_meta VALUES ('hz_fence','checkpoint')");
    throw Error("retired");
  });
  assert.equal(result.status, 200);
  assert.equal(calls, 1);
  assert.equal(legacy, 1);
  for (const path of ["/internal/keys","/api/pool/claim","/api/desk/taken"]) {
    assert.equal((await submissionIngress(new Request("https://site.test"+path), binding, async () => new Response(null,{status:404}))).status,404);
  }
  assert.equal((await submissionIngress(new Request("https://site.test/api/queue",{method:"POST"}),binding,()=>assert.fail())).status,410);
});

test("the receipt fence retires every legacy math credit writer, retaining reads and authenticated projection", async t => {
  const { db } = await open(":memory:", true);
  t.after(() => db.close());
  t.mock.method(globalThis, "fetch", () => assert.fail("credit must never proxy to a submission endpoint"));
  const origin = "https://coordinator.test";
  const binding = { OMA_HANDOFF_ORIGIN: origin, OMA_HANDOFF_KEY: random(32), SUBMISSIONS: d1(db) };
  const writes = ["/api/ledger", "/api/ledger/", "/api/verdict", "/api/verdict/batch"];
  const route = async (config, path, init = { method: "POST" }) =>
    (await submissionIngress(new Request("https://site.test" + path, init), config, async () => new Response())).status;
  for (const path of writes) assert.equal(await route(binding, path), 200);
  db.exec("INSERT INTO sub_meta VALUES ('hz_fence','checkpoint')");
  for (const config of [binding, { OMA_HETZNER_ORIGIN: origin }]) {
    for (const path of writes) assert.equal(await route(config, path), 410);
    assert.equal(await route(config, "/api/ledger?pr=5", { method:"GET" }), 200);
    const projection = { method:"POST", headers:{ "x-lts-credit":"checked by the verdict route" } };
    assert.equal(await route(config, "/api/verdict", projection), 200);
    assert.equal(await route(config, "/api/ledger", projection), 410);
  }
});

test("Fetch passes only a relative, immutable source redirect through the public host", async t => {
  const file = "/api/files/" + digest("published");
  let location = file, status = 302, requests = 0;
  const listener = createServer((_, res) => {
    requests++;
    res.writeHead(status, { location, "set-cookie": "private=value", "cache-control": "public" });
    res.end("upstream body");
  });
  try {
    listener.listen(0, "127.0.0.1");
    await once(listener, "listening");
  } catch (e) {
    if (e.code === "EPERM" && !process.env.CI) return t.skip("loopback listeners disabled here");
    throw e;
  }
  t.after(() => listener.close());
  const local = "http://127.0.0.1:" + listener.address().port;
  const binding = { OMA_HETZNER_ORIGIN: "https://coordinator.test" };
  const realFetch = globalThis.fetch;
  t.mock.method(globalThis, "fetch", (url, init) => {
    const target = new URL(url);
    assert.equal(target.origin, binding.OMA_HETZNER_ORIGIN);
    assert.equal(init.redirect, target.searchParams.has("source") ? "manual" : "error");
    return realFetch(local + target.pathname + target.search, init);
  });
  const read = query => submissionIngress(new Request("https://site.test/api/catalogue?path=proofs/A.lean" + query),
    binding, () => assert.fail("legacy read"));
  await assert.rejects(read(""), TypeError); // Real Fetch rejects 302 in error mode.
  const page = await read("&source=1");
  assert.equal(page.status, 302);
  assert.equal(page.headers.get("location"), file);
  assert.equal(page.headers.get("cache-control"), "no-store");
  assert.equal(page.headers.has("set-cookie"), false);
  assert.equal(await page.text(), "");
  assert.equal(requests, 2);
  for (location of ["https://other.invalid" + file, "//other.invalid" + file, file + "?token=x", "/api/files/bad"]) {
    const invalid = await read("&source=1");
    assert.equal(invalid.status, 502);
    assert.equal(invalid.headers.has("location"), false);
  }
  location = file;
  status = 307;
  assert.equal((await read("&source=1")).status, 502);
});

test("expired leases, wrong host, renewal, revocation and quarantine preserve queue order", async t => {
  const { db, submit, a, b } = await setup(t);
  await submit("proofs/A.lean");
  await submit("proofs/A.lean");
  const job = a.claim();
  assert.equal(b.claim(),null);
  assert.throws(() => b.call("renew", job), /stale_claim/);
  const { until } = a.call("renew",job,job.until - 10);
  assert.ok(until > job.until);
  assert.throws(() => a.verdict(job,"accept","",until), /stale_claim/);
  assert.equal(b.claim(until),null);
  let at = until + 60_000;
  for (let i=0; i<4; i++,at+=600_000) {
    const next = b.claim(at);
    assert.equal(next.seq,job.seq);
    b.verdict(next,"fault","out of memory",at);
  }
  assert.equal(a.claim(at),null);
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq=1").get().state,"quarantined");
  control(db,"retry",["1"]);
  assert.equal(a.claim(at).seq,1);
  control(db,"revoke",["hz1"]);
  assert.throws(() => a.claim(at), /unauthorized/);
});

test("the lease expires while a renewal or verdict waits for the write lock", async t => {
  const { db, submit, a } = await setup(t);
  await submit("proofs/A.lean");
  const job = a.claim();
  t.mock.method(Date, "now", () => db.isTransaction ? job.until : job.until - 1);
  assert.throws(() => a.call("renew", job), /stale_claim/);
  assert.throws(() => a.verdict(job, "accept"), /stale_claim/);
  const attempt = db.prepare("SELECT until,result FROM hz_attempts WHERE lease=?").get(job.lease);
  assert.equal(attempt.until, job.until);
  assert.equal(attempt.result, null);
});

test("second opinion is independent, a disagreement stops decisions and leaves intake live", async t => {
  const { db, submit, a, b } = await setup(t);
  await submit("proofs/A.lean");
  const job = a.claim();
  a.verdict(job,"accept","",Date.now(),true);
  assert.equal(a.claim(),null);
  const next = b.claim();
  assert.equal(next.generation, job.generation);
  b.verdict(next,"reject","guard refused");
  assert.equal(setting(db,"pool"),"halted");
  assert.equal(db.prepare("SELECT count(*) n FROM hz_credit").get().n,0);
  assert.throws(() => a.claim(),/pool_stopped/);
  assert.throws(() => control(db,"activate"),/activation_blocked/);
  assert.equal((await submit("proofs/B.lean")).status,200);
});

test("retry after disagreement requires two fresh approvals even when sampling is off", async t => {
  const { db, submit, a, b } = await setup(t);
  await submit("proofs/A.lean");
  const job = a.claim();
  a.verdict(job, "accept", "initial pass", undefined, true);
  b.verdict(b.claim(), "reject", "guard refused");
  control(db, "retry", [String(job.seq)]);
  const witness = db.prepare("SELECT seq,entry_hash FROM sub_receipts ORDER BY seq DESC LIMIT 1").get();
  control(db, "activate", [String(witness.seq), witness.entry_hash]);
  const fresh = a.claim();
  a.verdict(fresh, "accept");
  assert.equal(db.prepare("SELECT count(*) n FROM hz_credit").get().n, 0);
  assert.equal(a.claim(), null);
  const second = b.claim();
  assert.equal(second.generation, fresh.generation);
  b.verdict(second, "accept");
  assert.equal(db.prepare("SELECT seq FROM hz_credit").get().seq, job.seq);
});

test("key ownership, review hold, dependency wake-up and a pinned catalogue", async t => {
  const svc = await setup(t);
  const { db, submit, a, b, api, store } = svc;
  const path = "statements/A.lean", source = "\uFEFFtheorem main : True := by sorry\n";
  assert.equal((await submit(path,source,"sam2")).status,401);
  assert.throws(() => manageKeys(db,{action:"create",handle:"SAM",userId:8}),/identity_conflict/);
  assert.equal((await submit(path,"bad\0bytes")).status,400);
  await submit("proofs/A.lean");
  const first = a.claim();
  a.verdict(first,"waiting",path);
  assert.equal(b.claim(),null);
  await submit(path,source);
  const statement = a.claim();
  a.verdict(statement,"accept");
  assert.equal(b.claim(),null);
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq=2").get().state,"review");
  assert.equal(db.prepare("SELECT count(*) n FROM hz_credit").get().n,0);
  const approve = (hash, owner) => reviewStatement(db, 2, hash, "approve", owner, "case-1");
  assert.throws(() => approve(digest(source),"SAM"),/invalid_statement_review/);
  assert.throws(() => approve(digest("wrong"),"reader"),/invalid_statement_review/);
  approve(digest(source),"reader");
  assert.throws(() => approve(digest(source),"reader"),/invalid_statement_review/);
  const next = b.claim();
  assert.equal(next.seq,first.seq);
  assert.equal(next.generation,1);
  db.exec("INSERT INTO hz_flagged VALUES ('proofs/A.lean')");
  b.verdict(next,"accept");
  assert.equal(a.claim(),null);
  db.exec("DELETE FROM hz_flagged");
  a.verdict(a.claim(),"accept");
  const head = await store.head();
  assert.equal((await verifyHistory(svc,head.seq,head.hash)).seq,2);
  await assert.rejects(verifyHistory(svc,head.seq,"0".repeat(64)),/checkpoint/);
  process.env.OMA_HETZNER_ORIGIN = "https://coordinator.test";
  t.mock.method(globalThis,"fetch", (url, init) => api(new Request(url,init)));
  assert.equal((await catalogueSource(path)).content,source);
  const publicSource = name => submissionIngress(new Request("https://site.test" + mathSourceUrl(name)),
    { OMA_HETZNER_ORIGIN:process.env.OMA_HETZNER_ORIGIN }, () => assert.fail("legacy read"));
  const page = await publicSource(path);
  assert.equal(page.status, 302);
  assert.equal(page.headers.get("cache-control"), "no-store");
  assert.equal(page.headers.get("location"), "/api/files/" + digest(source));
  assert.equal((await publicSource("proofs/not-published.lean")).status, 404);
  assert.equal((await publicSource("proofs/../../private.lean")).status, 400);
  const prior = await (await fetch("https://coordinator.test/api/catalogue?generation=1")).json();
  assert.deepEqual(prior.entries.map(e => e.path),[path]);
  assert.equal((await fetch("https://coordinator.test/api/catalogue?generation=0&path="+path)).status,404);
  assert.equal((await fetch("https://coordinator.test/api/catalogue?generation=3")).status,400);
  const changed = await (await fetch("https://coordinator.test/api/catalogue?since=1")).json();
  assert.deepEqual(changed.entries.map(e => e.path),["proofs/A.lean"]);
  const receipt = await (await fetch("https://coordinator.test/r/1")).json();
  assert.equal(receipt.state,"accepted");
  assert.equal(receipt.credit,"owed");
  const history = await (await fetch("https://coordinator.test/api/history?handle=SAM")).json();
  assert.deepEqual(history.rows.map(r => [r.seq,r.state]),[[2,"accepted"],[1,"accepted"]]);
  assert.equal((await fetch("https://coordinator.test/api/history")).status,400);
});

test("an append during a checking pause invalidates a prior witness", async t => {
  const { db, submit, store } = await setup(t);
  control(db, "pause");
  const before = await store.head();
  assert.equal((await submit("proofs/A.lean")).status, 200);
  assert.throws(() => control(db, "activate", [String(before.seq), before.hash]), /live_head_mismatch/);
  assert.equal(setting(db, "pool"), "paused");
  const head = await store.head();
  control(db, "activate", [String(head.seq), head.hash]);
  assert.equal(setting(db, "pool"), "live");
});

test("armed writer requires a trusted ingress reading the exact fence before accepting direct requests", async t => {
  const svc = await open(":memory:", true), { db } = svc;
  t.after(() => db.close());
  const secret = random(32), api = handler(svc, { handoffKey: secret });
  const head = await svc.store.head();
  set(db, "history", JSON.stringify(head));
  // This fixture starts immediately after a successful continuity check.
  set(db, "intake", "live");
  set(db, "handoff", "0:" + head.hash);
  const url = "https://coordinator.test/api/submit";
  const request = (key, value) => api(new Request(url, { headers: {
    "x-oma-handoff": key, "x-oma-checkpoint": value,
  }}));
  const checkpoint = "0:" + head.hash;
  assert.equal((await api(new Request(url,{method:"POST",body:"{}"}))).status,503);
  assert.equal((await request(random(32),checkpoint)).status,503);
  assert.equal((await request(secret,"1:"+head.hash)).status,503);
  assert.equal(setting(db,"promoted"),undefined);
  db.prepare("INSERT INTO sub_meta VALUES ('hz_fence',?)").run(checkpoint);
  t.mock.method(globalThis, "fetch", (url, init) => api(new Request(url,init)));
  const response = await submissionIngress(new Request("https://site.test/api/submit", {
    headers: { "x-oma-handoff": random(32) },
  }), { OMA_HANDOFF_KEY:secret, OMA_HANDOFF_ORIGIN:"https://coordinator.test", SUBMISSIONS:d1(db) }, () => assert.fail());
  assert.equal(response.status,200);
  const { receipts } = await response.json();
  assert.deepEqual(receipts.head, head);
  assert.equal(receipts.open, true);
  assert.equal(receipts.closed, false);
  assert.equal(setting(db,"promoted"),checkpoint);
  assert.equal(setting(db,"handoff"),undefined);
  assert.equal((await api(new Request(url))).status,200);
  control(db, "stop-intake");
  const paused = await (await api(new Request(url))).json();
  assert.equal(paused.receipts.open, false);
  assert.equal(paused.receipts.closed, true);
  assert.deepEqual(paused.receipts.head, head);
});

for (const action of ["pause", "revoke"]) test("a concurrent " + action + " vetoes the final receipt transaction", async t => {
  const { db, submit, store } = await setup(t);
  const commit = store.commit.bind(store);
  t.mock.method(store, "commit", (...args) => {
    if (action === "pause") control(db,"stop-intake");
    else db.exec("UPDATE hz_keys SET revoked_at='now'");
    return commit(...args);
  });
  assert.equal((await submit("proofs/A.lean")).status,503);
  assert.equal((await store.head()).seq,0);
  for (const table of ["sub_submissions","sub_nonces","sub_blobs","hz_pending"])
    assert.equal(db.prepare("SELECT count(*) n FROM "+table).get().n,0);
});

test("review holds match the desk, and a bad refresh keeps the last good set", async t => {
  const { db } = await setup(t);
  const dir = mkdtempSync(join(tmpdir(), "hz-reviews-"));
  t.after(() => rmSync(dir, { recursive:true, force:true }));
  const files = ["maintainer","community"].map(f => join(dir,f));
  writeFileSync(files[0], JSON.stringify({ flagged:{ A:{} }, confirmed:{ B:{} } }));
  writeFileSync(files[1], JSON.stringify({ flagged:{ B:{}, C:{} } }));
  reviews(db,files);
  writeFileSync(files[0],"{}");
  assert.throws(() => reviews(db,files), /missing_flags/);
  assert.deepEqual(db.prepare("SELECT path FROM hz_flagged ORDER BY path").all().map(r => r.path),
    ["proofs/A.lean","proofs/C.lean"]);
});

test("a reviewer cannot publish a revoked worker's statement or release the next filing prematurely", async t => {
  const { db, submit, a, b, api } = await setup(t);
  await submit("statements/A.lean","first");
  await submit("statements/A.lean","next");
  const first = a.claim();
  a.verdict(first, "accept");
  assert.equal(b.claim(),null);
  const review = decision => reviewStatement(db, first.seq, first.sha256, decision, "reader", "case-2");
  control(db, "revoke", ["hz1"]);
  assert.throws(() => review("approve"), /stale_statement_check/);
  review("recheck");
  const again = b.claim();
  assert.equal(again.seq, first.seq);
  b.verdict(again, "accept");
  review("reject");
  assert.equal(b.claim().seq, 2);
  assert.equal(db.prepare("SELECT count(*) n FROM hz_credit").get().n, 0);
  assert.equal(db.prepare("SELECT count(*) n FROM hz_audit WHERE action='statement_review'").get().n, 2);
  assert.equal((await api(new Request("https://site.test/api/files/"+first.sha256))).status,404);
  const page = await api(new Request("https://site.test/api/receipts?limit=1"));
  assert.equal(page.headers.get("access-control-allow-origin"),"*");
  assert.equal((await page.json()).receipts.length,1);
});

test("revoking a sampled first voter discards the pair before publication", async t => {
  const { db, submit, a, b } = await setup(t);
  await submit("proofs/A.lean");
  a.verdict(a.claim(),"accept","",Date.now(),true);
  const second = b.claim();
  control(db,"revoke",["hz1"]);
  b.verdict(second,"accept");
  assert.equal(db.prepare("SELECT count(*) n FROM hz_catalogue").get().n, 0);
  const next = b.claim();
  b.verdict(next,"accept");
  assert.equal(b.claim(),null);
  assert.equal(db.prepare("SELECT count(*) n FROM hz_credit").get().n, 0);
});

test("a signature cannot approve missing prerequisites or hold work for an unrelated path", async t => {
  const { db, submit, a } = await setup(t);
  await submit("proofs/B.R1.H2.lean");
  await submit("proofs/C.lean","import OMAStatements.S_C\n");
  const step = a.claim();
  assert.throws(() => a.verdict(step,"waiting","statements/Other.lean"), /unrelated_prerequisite/);
  a.verdict(step,"accept");
  a.verdict(a.claim(),"accept");
  assert.equal(db.prepare("SELECT count(*) n FROM hz_audit WHERE action='missing_verifier_input'").get().n,2);
  assert.equal(db.prepare("SELECT count(*) n FROM hz_credit").get().n,0);
});

test("missing inputs sleep across unrelated publications and wake the earliest filing on publication", async t => {
  const { db, submit, a, b } = await setup(t);
  const proof = "proofs/B.R1.H2.lean", dep = "reductions/B.R1.lean";
  await submit(proof);
  await submit(proof);
  await submit("reductions/C.R1.lean");
  const first = a.claim();
  a.verdict(first, "waiting", dep);
  b.verdict(b.claim(), "accept");
  const later = Date.now() + 7 * 86400_000;
  assert.equal(a.claim(later), null);
  assert.equal(db.prepare("SELECT count(*) n FROM hz_attempts WHERE seq=?").get(first.seq).n, 1);
  await submit(dep);
  const parent = b.claim(later);
  assert.equal(parent.path, dep);
  b.verdict(parent, "accept", "checked", later);
  const retry = a.claim(later);
  assert.equal(retry.seq, first.seq);
  assert.equal(retry.generation, 2);
  assert.equal(b.claim(later), null);
  a.verdict(retry, "reject", "invalid", later);
  assert.equal(b.claim(later).seq, 2);
});

test("a publication racing a waiting verdict retries immediately, a missing pinned input counts as a fault", async t => {
  const { db, submit, a, b } = await setup(t);
  const dep = "reductions/B.R1.lean";
  await submit("proofs/B.R1.H2.lean");
  await submit(dep);
  let at = Date.now();
  const first = a.claim(at);
  b.verdict(b.claim(at), "accept", "checked", at);
  a.verdict(first, "waiting", dep, at);
  const status = () => db.prepare("SELECT state,attempts,waiting FROM sub_queue JOIN hz_pending USING(seq) WHERE seq=?").get(first.seq);
  assert.equal(status().attempts, 0);
  assert.equal(status().waiting, null);
  for (let i=1; i<=5; i++) {
    const next = a.claim(at);
    assert.equal(next.seq, first.seq);
    assert.equal(next.generation, 1);
    a.verdict(next, "waiting", dep, at);
    assert.equal(status().attempts, i);
    assert.equal(status().waiting, null);
    assert.equal(b.claim(at), null);
    at += 600_000;
  }
  assert.equal(status().state, "quarantined");
  assert.equal(a.claim(at), null);
  assert.equal(db.prepare("SELECT count(*) n FROM hz_audit WHERE action='verifier_missed_prerequisite'").get().n, 5);
});

test("legacy accepted receipts link only to publicly readable bodies, including generation zero", async t => {
  const { db, submit, api } = await setup(t);
  const path = "proofs/A.lean";
  await submit(path, "old");
  await submit(path, "current");
  db.exec(`UPDATE sub_queue SET state='accepted';
    DELETE FROM hz_pending;
    INSERT INTO hz_catalogue(path,sha256,generation) SELECT path,sha256,0 FROM sub_receipts WHERE seq=2;`);
  const get = suffix => api(new Request("https://site.test" + suffix));
  const old = await (await get("/r/1")).json();
  assert.equal(old.state, "accepted");
  assert.equal(Object.hasOwn(old, "file"), false);
  assert.equal((await get("/api/files/" + old.sha256)).status, 404);
  const current = await (await get("/r/2")).json();
  assert.equal(current.file, "/api/files/" + digest("current"));
  assert.equal(await (await get(current.file)).text(), "current");
});

test("a missing website certificate blocks requests without a plain fetch or legacy fallback", async t => {
  const { env } = await import("cloudflare:workers");
  const client = env.OMA_COORDINATOR_TLS;
  t.after(() => { env.OMA_COORDINATOR_TLS = client; });
  delete env.OMA_COORDINATOR_TLS;
  t.mock.method(globalThis, "fetch", () => assert.fail("plain transport used"));
  const request = new Request("https://site.test/api/queue");
  const config = { OMA_HETZNER_ORIGIN: "https://coordinator.test" };
  await assert.rejects(submissionIngress(request, config, () => assert.fail("fallback")), /client certificate/);
  const old = await submissionIngress(request, {}, async () => new Response("legacy"));
  assert.equal(await old.text(), "legacy");
});

test("low disk space stops new uploads before reservation and preserves public reads", async t => {
  const dir = mkdtempSync(join(tmpdir(), "oma-storage-"));
  const svc = await open(join(dir, "writer.sqlite"), true);
  t.after(() => { svc.db.close(); rmSync(dir, { recursive:true, force:true }); });
  set(svc.db, "intake", "live");
  const api = handler(svc, { reserveBytes: 2 ** 51 });
  const health = await api(new Request("https://site.test/healthz"));
  assert.equal(health.status, 503);
  assert.equal((await health.json()).storageReady, false);
  const response = await api(new Request("https://site.test/api/submit", { method:"POST", body:"{}" }));
  assert.equal(response.status, 503);
  assert.equal((await response.json()).error, "storage_pressure");
  assert.equal(response.headers.get("retry-after"), "30");
  assert.equal(svc.db.prepare("SELECT count(*) n FROM sub_reserve").get().n, 0);
  assert.equal((await api(new Request("https://site.test/api/receipts"))).status, 200);
});
