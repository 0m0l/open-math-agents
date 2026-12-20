import "./coordinator-tls.mjs";
// Exercise the real history handler, submission feed and pending API in one process.
// Stub the existing site ledger, login, KV and framework at the module boundaries.
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { test } from "node:test";
import { handler } from "../tools/hetzner/service.mjs";
import { open } from "../tools/hetzner/store.mjs";

const stubs = {
  "server-only": "",
  "next/server": "export const NextResponse=Response",
  "@/lib/edgecache": "export const edgeCache=()=>null, inBackground=null, jsonCacheRequest=null",
  "@/lib/pending-snapshot": `export const readSnapshot=()=>globalThis.fixture.prs, snapshotPages=null,
    writeSnapshot=(_kv,_key,feed)=>globalThis.fixture.writes.push(feed)`,
  "@/lib/pendingprs": "export const pendingKv=()=>{globalThis.fixture.reads++;return {}}, PENDING_KEY='legacy'",
  "@/lib/ledger": "export const readLedger=async()=>null",
  "@/lib/profileslice": "export const mergedOrder=rows=>rows",
  "@/lib/profileslicekv": "export const readProfileSlice=async()=>globalThis.fixture.slice",
  "@/lib/profileHistory": "export const mergedBatches=rows=>new Map(rows.map(e=>[e.pr,new Set([e.id])]))",
  "@/lib/catalog": "export const getProblem=()=>null",
  "@/lib/params": "export { HANDLE_RE } from '@/lib/submitcore'",
  "@/lib/ghoidc": "export const verifyWorkflowToken=async t=>t==='trusted'",
  "@/lib/desk": "export const json=(data,status)=>Response.json(data,{status})",
  "@/lib/db": "export const getProfile=async()=>{globalThis.fixture.profiles++;return null}",
  "@/lib/otherprs-core": "export const normalizeOthers=x=>x, othersRows=x=>x",
  "@/lib/otherprs": "export const OTHERS_KEY='others'",
  "@/lib/earliest-pr": "export const earliestOpenPrs=()=>({})",
};

registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(stubs, name)) return { url: "stub:" + name, shortCircuit: true, format: "module" };
    if (name.startsWith("@/")) return next(new URL("../" + name.slice(2) + ".ts", import.meta.url).href, ctx);
    return next(name, ctx);
  },
  load(url, ctx, next) {
    if (url.startsWith("stub:")) return { format: "module", source: stubs[url.slice(5)], shortCircuit: true };
    return next(url, ctx);
  },
});
const { GET, POST } = await import("../app/api/pending/route.ts");
const { submissionsOf } = await import("../lib/submissions.ts");
const { SITE, receiptNumber } = await import("../lib/site.ts");

test("certificate and credit links recognize only canonical site receipts", () => {
  const origin = SITE.replace(/\/$/, "");
  assert.equal(receiptNumber(origin + "/r/12"), "12");
  assert.equal(receiptNumber(origin + "/r/12#proofs/A.lean"), "12");
  for (const suffix of ["/r/0", "/r/012", "/r/12/other", "/r/12?x=y", "/r/9007199254740992", ".invalid/r/12"]) {
    assert.equal(receiptNumber(origin + suffix), undefined);
  }
  assert.equal(receiptNumber("https://github.com/lefttosolve2/open-math-agents/pull/12"), undefined);
});

const origin = "https://coordinator.test";
const request = (query = "") => new Request("https://site.test/api/pending?handle=Alice" + query);
function setup(t, site = true) {
  const prior = process.env.OMA_HETZNER_ORIGIN;
  if (site) process.env.OMA_HETZNER_ORIGIN = origin;
  else delete process.env.OMA_HETZNER_ORIGIN;
  t.after(() => {
    if (prior === undefined) delete process.env.OMA_HETZNER_ORIGIN;
    else process.env.OMA_HETZNER_ORIGIN = prior;
    delete globalThis.fixture;
  });
  const at = new Date().toISOString();
  return globalThis.fixture = {
    profiles: 0, reads: 0, writes: [],
    slice: { merged: [{ pr: 1, id: "A", merged_at: "2025-01-02T00:00:00Z" }] },
    prs: { at, prs: [{ pr: 3, by: "Alice", id: "Old", since: at, st: "rejected" }], queue: { running: 0 } },
  };
}

test("site history reports actual receipt states by owner alongside older credits", async t => {
  const f = setup(t), service = await open(":memory:", true), { db } = service;
  t.after(() => db.close());
  const api = handler(service);
  db.exec("INSERT INTO hz_accounts VALUES (1,'Alice'), (2,'bob')");
  for (const [i, state] of ["accepted","queued","claimed","quarantined","rejected","landed","queued"].entries()) {
    db.prepare("INSERT INTO sub_receipts VALUES (?,?,?,?,?,?,?,?,?,?)")
      .run(i+1, "2026-01-01T00:00:00Z", i === 6 ? "bob" : "Alice", "proofs/A.lean", "", "", "", "", "", "");
    db.prepare("INSERT INTO sub_queue(seq,submission,state,reason,updated_at) VALUES (?,'',?,'example','')").run(i+1,state);
  }
  t.mock.method(globalThis, "fetch", (url, opts) => {
    assert.equal(url, origin + "/api/history?handle=alice");
    assert.equal(opts.redirect, "error");
    return api(new Request(url,opts));
  });
  const data = await (await GET(request())).json();
  assert.equal(data.receiptsAvailable, true);
  assert.equal(data.ledgerAvailable, true);
  assert.equal(data.queue, null);
  assert.ok(!("openRejections" in data));
  assert.equal(f.reads + f.profiles, 0);
  assert.deepEqual(data.submissions.map(s => [s.receipt ?? null,s.state]), [
    [6,"accepted"], [5,"rejected"], [4,"fault"], [3,"checking"], [2,"queued"], [1,"accepted"], [null,"accepted"],
  ]);
  assert.equal(data.submissions[1].reason, "example");
  assert.equal(data.submissions[2].reason, "example");
  assert.equal(data.submissions[4].reason, undefined);
  assert.equal(data.submissions[5].url, SITE.replace(/\/$/, "") + "/r/1#proofs/A.lean");
  assert.match(data.submissions[6].url, /\/pull\/1$/);
  for (const row of data.submissions.slice(0,6)) assert.doesNotMatch(row.meaning, /pull request|GitHub/);
  const recent = await submissionsOf("Alice", { events:[{ kind:"fault", problem_id:"Old" }] }, "profile");
  assert.equal(recent.items.length,7);
  assert.equal((await submissionsOf("Alice",null,2)).items.length,2);
});

test("incomplete or invalid receipt history keeps historical credits and never revives stale PRs", async t => {
  const f = setup(t);
  const row = { seq: 1, state:"queued", receivedAt:new Date().toISOString(), path:"proofs/A.lean" };
  let response;
  t.mock.method(globalThis, "fetch", async () => response);
  for (const rows of [null, [row,row], [{...row,path:"../x"}], [{...row,state:"bogus"}], Array(101).fill(row)]) {
    response = rows ? Response.json({rows}) : new Response(null,{status:503});
    const result = await GET(request()), data = await result.json();
    assert.equal(result.headers.get("cache-control"), "no-store");
    assert.equal(data.receiptsAvailable,false);
    assert.deepEqual(data.submissions.map(s => s.pr),[1]);
  }
  response = Response.json({ rows:[row] });
  f.slice = null;
  const data = await (await GET(request())).json();
  assert.equal(data.ledgerAvailable,false);
  assert.deepEqual(data.submissions.map(s => s.receipt),[1]);
  assert.equal(f.reads,0);
});

test("retired PR queries point to replacements and the proposals feed survives", async t => {
  const f = setup(t);
  for (const [view,hint] of [["earliest","/api/queue"],["open-rejections","/api/pending"]]) {
    const res = await GET(request("&view="+view));
    assert.equal(res.status,410);
    assert.ok((await res.json()).hint.includes(hint));
  }
  const publish = oidc => POST(new Request("https://site.test/api/pending", { method:"POST",
    body:JSON.stringify({oidc,items:[],prs:[],others:[{title:"Proposal"}]}) }));
  assert.equal((await publish("untrusted")).status,401);
  assert.equal((await publish("trusted")).status,200);
  assert.deepEqual(f.writes,["others"]);
});

test("before the switch the pending endpoint still reads the merger list and desk events", async t => {
  const f = setup(t,false);
  const data = await (await GET(request())).json();
  assert.equal(data.receiptsAvailable,undefined);
  assert.match(data.openRejections,/open-rejections/);
  assert.deepEqual(data.submissions.map(s=>s.pr), [3,1]);
  assert.equal(f.profiles,1);
  assert.equal(f.reads,1);
});
