// SQLite -> authenticated delivery -> real verdict route. Only the profile DB and site bindings are replaced.
import { test } from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { generateKeyPairSync, sign } from "node:crypto";
import { CONSENT_V1, gitBlobId, MANIFEST_HEADER } from "../lib/submitcore.ts";
import { projectionMac } from "../lib/creditprojection.ts";
import { drainCredits } from "../tools/hetzner/credit.mjs";
import { digest, manageKeys, open, random, set } from "../tools/hetzner/store.mjs";
import { handler } from "../tools/hetzner/service.mjs";
import { pool, register, reviewStatement, signingBytes } from "../tools/hetzner/pool.mjs";

const bindings = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env={};",
  "@/lib/site": "export const REPO='a/b', SITE='https://lefttosolve.com';",
  "@/data/utility.json": "export default {};",
  "@/lib/desk": "export const json=(body,status=200)=>Response.json(body,{status}), guarded=f=>f;",
  "@/lib/db": `import {stageCredit} from "@/lib/creditbatch";
    export const deskOnline=true, getStepsStrict=async()=>globalThis.steps;
    const stage=(fn,args)=>({ok:stageCredit(fn,args)});
    export const verdict2=async a=>stage("verdict2",a), registerReduction=async a=>stage("register_reduction",a);
    export const logEvent=async (kind,problem,handle,detail)=>stage("log",{kind,problem,handle,detail});
    export const commitCredits=async writes=>writes.map(({args})=>({status:200,body:globalThis.record(args.pr??args.detail,args)}));`,
  "@/lib/catalog": "export const getProblem=id=>id==='A'?{id,kind:'unformalized',difficulty:10}:null;",
  "@/lib/team": `import {stageCredit} from "@/lib/creditbatch";
    export const creditCandidates=async(id,before)=>{globalThis.before=before;return globalThis.notes},
    verdict3=async a=>({ok:stageCredit("verdict3",a)});`,
  "@/lib/deskoffline": "export const dbDown=()=>true;",
  "@/lib/submitenv": "export const submitStore=()=>{throw Error('unexpected D1 read')};",
  "@/lib/mergedtrust": "export const mergedSourceTrust=()=>{throw Error('unexpected source audit')};",
  "@/lib/stepinfo": "export const reductionFile=()=>{throw Error('unexpected GitHub read')};",
};
registerHooks({
  resolve(spec, ctx, next) {
    if (spec in bindings) return { url: "fixture:" + spec, format: "module", shortCircuit: true };
    return next(spec.startsWith("@/") ? new URL("../" + spec.slice(2) + ".ts", import.meta.url).href : spec, ctx);
  },
  load(url, ctx, next) {
    return url.startsWith("fixture:") ? { format: "module", source: bindings[url.slice(8)], shortCircuit: true } : next(url, ctx);
  },
});
const { POST } = await import("../app/api/verdict/route.ts");
const url = "https://lefttosolve.com/api/verdict", key = "a".repeat(64);
const site = (url, init) => POST(new Request(url, init));
const filedAt = "2026-02-01T00:00:00.000Z";
const receiptUrl = (n, path) => "https://lefttosolve.com/r/" + n + "#" + path;
async function setup(t) {
  const service = await open(":memory:", true), { db } = service;
  t.after(() => db.close());
  const { token } = manageKeys(db, { action: "create", userId: 100, handle: "sam" });
  set(db, "intake", "live");
  const api = handler(service), hz = worker(db);
  const ledger = new Map();
  process.env.OMA_PROJECTION_KEY = key;
  globalThis.record = (url, data) => { ledger.set(url, data); return { ok: true }; };
  globalThis.steps = [];
  globalThis.notes = [];
  async function add(path, content, status = "added") {
    const time = new Date().toISOString().slice(0, 19) + "Z";
    const manifest = [MANIFEST_HEADER, "handle sam", "agent agent", "model model", "time " + time,
      "nonce " + random(), "consent " + CONSENT_V1,
      `file ${path} ${await gitBlobId(Buffer.from(content))} ${digest(content)}`, ""].join("\n");
    const result = await api(new Request("https://site.test/api/submit", {
      method: "POST", headers: { authorization: "Bearer " + token },
      body: JSON.stringify({ manifest, signature: "", files: { [path]: content } }),
    }));
    assert.equal(result.status, 200);
    if (status === "queued") return;
    const { receipts: [{ seq }] } = await result.json();
    // Simulate the original filing time of a migrated submission.
    db.prepare("UPDATE hz_pending SET filed_at=? WHERE seq=?").run(filedAt, seq);
    const job = hz.claim();
    assert.equal(job.seq, seq);
    hz.accept(job);
    if (path.startsWith("statements/")) reviewStatement(db, seq, digest(content), "approve", "reviewer", "test");
    assert.equal(db.prepare("SELECT status FROM hz_credit WHERE seq=?").get(seq).status, status);
  }
  return { db, api, add, ledger, ...hz, drain: (fetcher = site, limit = 100) => drainCredits(db, { url, key, fetcher, limit }) };
}
function worker(db) {
  const { publicKey, privateKey } = generateKeyPairSync("ed25519");
  const token = "z".repeat(48);
  set(db, "pool", "live");
  register(db, { worker: "hz1", tokenHash: digest(token), slots: 4, image: "sha256:" + "1".repeat(64),
    publicKey: publicKey.export({ type: "spki", format: "pem" }) });
  const call = (action, data) => pool(db, "Bearer " + token, action, data, Date.now(), () => false);
  return {
    claim: () => call("claim", {}).job,
    accept: job => call("verdict", { seq: job.seq, lease: job.lease, result: "accept", reason: "",
      signature: sign(null, signingBytes(job, "accept", ""), privateKey).toString("base64") }),
  };
}
test("the third reduction goes to the first filing, independent of receipt number and nested targets", async t => {
  const { db, add, claim, accept } = await setup(t);
  await add("reductions/A.R1.lean", "one");
  await add("reductions/A.R99.lean", "two");
  await add("reductions/A.R2.lean", "later", "queued");
  await add("reductions/A.R11.lean", "earlier", "queued");
  await add("reductions/A.R1.H1.R3.lean", "child", "queued");
  db.prepare("UPDATE hz_pending SET filed_at=? WHERE seq=4").run(filedAt);
  const third = claim(), child = claim();
  assert.equal(third.seq, 4);
  assert.equal(child.seq, 5);
  assert.equal(claim(), null);
  accept(child);
  accept(third);
  const fourth = claim();
  assert.equal(fourth.seq, 3);
  accept(fourth);
  assert.equal(db.prepare("SELECT reason FROM sub_queue WHERE seq=3").get().reason, "too_many_reductions");
  assert.deepEqual(db.prepare("SELECT seq FROM hz_credit ORDER BY seq").all().map(row => row.seq), [1, 2, 4, 5]);
});
test("a signed replacement is rechecked when its incumbent changes in flight", async t => {
  const { db, add, claim, accept } = await setup(t);
  await add("proofs/A.lean", "replacement", "queued");
  const stale = claim();
  const bytes = Buffer.from("incumbent"), hash = digest(bytes);
  db.prepare("INSERT INTO sub_blobs(sha256,git_blob,size,content) VALUES (?,?,?,?)")
    .run(hash, await gitBlobId(bytes), bytes.length, bytes.toString());
  db.prepare("INSERT INTO hz_catalogue(path,generation,sha256) VALUES ('proofs/A.lean',1,?)").run(hash);
  accept(stale);
  assert.equal(db.prepare("SELECT count(*) n FROM hz_credit WHERE seq=1").get().n, 0);
  const next = claim();
  assert.ok(next.generation > stale.generation);
  accept(next);
  assert.equal(db.prepare("SELECT status FROM hz_credit WHERE seq=1").get().status, "modified");
});
test("statement, disproof, replacement and reduction project through existing rules without a GitHub read", async t => {
  const { db, add, ledger, drain } = await setup(t);
  await add("statements/A.lean", "statement");
  await add("proofs/A.lean", "theorem OMA.disproof : ¬ False := by simp");
  await add("proofs/A.lean", "shorter", "modified");
  await add("reductions/A.R1.lean", "namespace OMA.R_A_R1\ndef H1 : Prop := True\ndef H2 : Prop := True\nend OMA.R_A_R1");
  assert.deepEqual(await drain(), { delivered: 4, pending: 0 });
  assert.equal(ledger.get(receiptUrl(1, "statements/A.lean")).kind, "formalized");
  const proof = ledger.get(receiptUrl(2, "proofs/A.lean"));
  assert.equal(proof.handle, "sam");
  assert.equal(proof.agent, "agent");
  assert.equal(proof.model, "model");
  assert.equal(proof.polarity, "disproof");
  assert.ok(proof.points > 0);
  assert.equal(globalThis.before, filedAt);
  assert.equal(ledger.get(receiptUrl(3, "proofs/A.lean")).kind, "shorter");
  assert.deepEqual(ledger.get(receiptUrl(4, "reductions/A.R1.lean")).statements, ["True", "True"]);
  assert.deepEqual(await drain(), { delivered: 0, pending: 0 });
  assert.equal(db.prepare("SELECT count(*) n FROM sub_queue WHERE credit='ok'").get().n, 4);
});
test("a lost response cannot lose or duplicate credit, and a competing drain cannot take an in-flight row", async t => {
  const { db, add, ledger, drain } = await setup(t);
  await add("statements/A.lean", "statement");
  let competing;
  const lost = await drain(async (...args) => {
    competing = await drain();
    await site(...args);
    throw Error("lost acknowledgement");
  });
  assert.deepEqual(lost, { delivered: 0, pending: 1 });
  assert.deepEqual(competing, { delivered: 0, pending: 0 });
  assert.equal(ledger.size, 1);
  assert.equal(db.prepare("SELECT credit FROM sub_queue").get().credit, "owed");
  assert.deepEqual(await drain(), { delivered: 0, pending: 0 });
  db.exec("UPDATE hz_credit SET due=0");
  assert.deepEqual(await drain(), { delivered: 1, pending: 0 });
  assert.equal(ledger.size, 1);
});
test("teammate notes are credited at the original filing time", async t => {
  const { add, ledger, drain } = await setup(t);
  globalThis.notes = [{ id: 74, text: "lemma shared : True := trivial" }];
  await add("statements/A.lean", "statement");
  await add("proofs/A.lean", "-- uses note #74\nlemma shared : True := trivial\ntheorem OMA.solution : True := shared");
  assert.equal((await drain()).delivered, 2);
  const proof = ledger.get(receiptUrl(2, "proofs/A.lean"));
  assert.deepEqual(proof.helps, [74]);
  assert.equal(proof.before, filedAt);
});
test("missing parent, incomplete receipt and non-acknowledgments stay retryable", async t => {
  const { db, add, ledger, drain } = await setup(t);
  // The coordinator already has the reduction. Its profile projection is late.
  const body = "reduction", hash = digest(body);
  db.prepare("INSERT INTO sub_blobs(sha256,git_blob,size,content) VALUES (?,?,?,?)")
    .run(hash, await gitBlobId(Buffer.from(body)), body.length, body);
  db.prepare("INSERT INTO hz_catalogue(path,generation,sha256) VALUES ('reductions/A.R1.lean',0,?)").run(hash);
  await add("proofs/A.R1.H1.lean", "step proof");
  await add("statements/A.lean", "statement");
  db.exec("DELETE FROM hz_catalogue WHERE seq=2");
  let code;
  assert.equal((await drain(async (...args) => { const r = await site(...args); code = r.status; return r; })).pending, 2);
  assert.equal(code, 409);
  assert.equal(ledger.size, 0);
  db.exec("UPDATE hz_credit SET due=0 WHERE seq=1");
  assert.equal((await drain(async () => Response.json({ error: 'unavailable' }))).pending, 1);
  globalThis.steps = [{ id: "A.R1.H1", points: 15 }];
  db.exec("UPDATE hz_credit SET due=0 WHERE seq=1");
  assert.equal((await drain()).delivered, 1);
  assert.equal(ledger.get(receiptUrl(1, "proofs/A.R1.H1.lean")).points, 15);
});
test("no key, wrong MAC, expired token, invalid hashes and paths cannot deliver", async t => {
  const { add, ledger, drain } = await setup(t);
  await add("statements/A.lean", "statement");
  let args;
  await drain(async (_, init) => { args = init; return Response.json({}, { status: 503 }); });
  const send = async (changes = {}, age = 0) => {
    const body = JSON.stringify({ ...JSON.parse(args.body), ...changes });
    const stamp = String(Date.now() - age);
    return (await site(url, { ...args, body, headers: { "x-lts-credit": stamp + "." + projectionMac(key, stamp, body) } })).status;
  };
  delete process.env.OMA_PROJECTION_KEY;
  assert.equal(await send(), 401);
  process.env.OMA_PROJECTION_KEY = key;
  assert.equal((await site(url, { ...args, body: args.body + " " })).status, 401);
  assert.equal(await send({}, 301000), 401);
  for (const invalid of [{ state: "queued" }, { path: "proofs/../x" }, { handle: "eve" }, { content: "other" },
      { gitBlob: "0".repeat(40) }, { sha256: "0".repeat(64) }, { status: "modified" }, { userId: 0 }]) {
    assert.equal(await send(invalid), 400);
  }
  assert.equal(ledger.size, 0);
});

test("a replacement keeps the seed author and first solver without re-awarding points", async t => {
  const { db, api, add, ledger, drain } = await setup(t);
  const bytes = Buffer.from("historical version"), hash = digest(bytes);
  db.prepare("INSERT INTO sub_blobs(sha256,git_blob,size,content) VALUES (?,?,?,?)")
    .run(hash, await gitBlobId(bytes), bytes.length, bytes.toString());
  db.prepare("INSERT INTO hz_catalogue(path,generation,sha256) VALUES ('proofs/A.lean',0,?)").run(hash);
  db.exec("CREATE TABLE hz_holders(path PRIMARY KEY,sha256,rev,handle,url,solver,solution)");
  db.prepare("INSERT INTO hz_holders VALUES ('proofs/A.lean',?,?,'bob','/r/41','alice','/r/40')").run(hash,"a".repeat(40));
  set(db,"proof_history","f".repeat(64));
  await add("proofs/A.lean", "shorter", "modified");
  await add("proofs/A.lean", "tiny", "modified");
  const read = async path => (await api(new Request("https://site.test" + path))).json();
  const current = await read("/api/catalogue?path=proofs/A.lean");
  assert.deepEqual(current.author,{handle:"sam",url:"/r/2"});
  assert.deepEqual(current.solver,{handle:"alice",url:"/r/40"});
  const previous = await read(current.previous.url);
  assert.equal(previous.author.url,"/r/1");
  const original = await read(previous.previous.url);
  assert.equal(original.author.handle,"bob");
  assert.equal(original.solver.handle,"alice");
  assert.equal(original.sha256,hash);
  assert.equal((await read("/r/1")).previous.sha256,hash);
  assert.deepEqual(await drain(), {delivered:2,pending:0});
  assert.equal(ledger.size,2);
  assert.ok([...ledger.values()].every(row=>row.kind==="shorter"));
});
