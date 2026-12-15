import test from "node:test";
import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import { D1SubmitStore } from "../lib/submitstore.ts";
import { HF_RESERVE_SQL, reserveHfGroup } from "../lib/hfreserve.ts";

function d1(db, hook = () => {}) {
  const withMeta = result => ({ success:true, meta:{ changes:Number(result.changes || 0) } });
  function stmt(text,args=[]) {
    const run = () => { hook(text); return withMeta(db.prepare(text).run(...args)); };
    const all = () => ({ results:db.prepare(text).all(...args) });
    return {bind:(...args)=>stmt(text,args),run:async()=>run(),first:async()=>db.prepare(text).get(...args)??null,
      all:async()=>all(), _run:()=>/^\s*SELECT/i.test(text)?all():run()};
  }
  return {prepare:text=>stmt(text),batch:async stmts=>{
    db.exec("BEGIN");
    try {const result=stmts.map(s=>s._run()); db.exec("COMMIT"); return result;}
    catch(e){db.exec("ROLLBACK"); throw e;}
  }};
}
const stamp=new Date("2026-01-03T11:00:00.000Z");
const hash=(n,width=64)=>n.toString(16).padStart(width,"0");
const file=n=>({pr:n,head:hash(n,40),sha256:hash(n+100),path:"proofs/f"+n+".lean"});
async function setup(t,hook) {
 const db=new DatabaseSync(":memory:"); t.after(()=>db.close());
 const adapter=d1(db,hook);
 const store=new D1SubmitStore(adapter);
 await store.init();
 const reserve=(batch,files)=>reserveHfGroup(adapter,hash(batch),files);
 const locks=()=>db.prepare("SELECT pr FROM sub_hf_locks ORDER BY pr").all().map(r=>r.pr);
 const claim=(id=1,opts={})=>store.claim(32,8e6,"claim-"+id,3600,stamp,stamp.toISOString(),opts);
 const snapshot=()=>JSON.stringify(["sub_queue","sub_receipts","sub_blobs","sub_taken","sub_claim_files"]
   .map(table=>db.prepare("SELECT * FROM "+table).all()));
 let seq=0;
 function add(id,files,state="queued"){
  const now=stamp.toISOString();
  db.prepare("INSERT INTO sub_submissions VALUES(?,?,?,?,?,?,?,?,?,?,?,?)")
    .run(id,id,now,"agent","model","manifest","sig","type",files.length,files.length,state==="shadow"?"shadow":"live","[]");
  for(const f of files) {
   seq++;
   db.prepare("INSERT OR IGNORE INTO sub_blobs VALUES(?,?,?,?)").run(f.sha256,f.head,2,"xy");
   db.prepare("INSERT INTO sub_receipts VALUES(?,?,?,?,?,?,?,?,?,?)")
     .run(seq,now,id,f.path,f.head,f.sha256,id,hash(3),hash(seq-1),hash(seq));
   if(state==="shadow"||state==="missing") continue;
   db.prepare("INSERT INTO sub_queue(seq,submission,state,updated_at) VALUES(?,?,?,?)").run(seq,id,state,now);
   if(!["rejected","quarantined"].includes(state))
     db.prepare("INSERT INTO sub_taken VALUES(?,?,?,?)").run(f.sha256,f.path,seq,id);
  }
 }
 return {db,store,adapter,claim,add,reserve,snapshot,locks};
}

test("empty scope has no DB touch; unrelated site files retain claim and replay semantics",async t=>{
 assert.equal(await reserveHfGroup(null,"",[]),"inactive");
 const {claim,add,locks}=await setup(t);
 add("x",[file(1),file(2)]);
 assert.deepEqual((await claim()).map(r=>r.seq),[1,2]);
 assert.deepEqual((await claim()).map(r=>r.seq),[1,2]);
 assert.deepEqual(await claim(2),[]);
 assert.deepEqual(locks(),[]);
});
test("same bytes and incomplete history block the whole reservation",async t=>{
 for(const state of ["queued","landed","missing","rejected","quarantined"]) {
  const {add,reserve,snapshot,locks}=await setup(t);
  add("old",[file(2)],state);
  const old=snapshot();
  for(const changed of [{sha256:hash(900)},{path:"reductions/other.lean"},{}]) {
   assert.equal(await reserve(7,[file(1),{...file(2),...changed},file(3)]),"blocked");
   assert.deepEqual(locks(),[]);
   assert.equal(snapshot(),old);
  }
 }
});
test("only different bytes may reuse a shadow-only path, including after live mode is enabled",async t=>{
 const {db,add,claim,reserve,locks,snapshot}=await setup(t);
 const shadow=file(2), samePath={...file(8),path:shadow.path};
 add("shadow",[shadow],"shadow");
 const before=snapshot();
 assert.deepEqual(await claim(),[]);
 for (const candidate of [shadow,{...file(3),sha256:shadow.sha256}]) {
  assert.equal(await reserve(2,[file(1),candidate]),"blocked");
  assert.deepEqual(locks(),[]);
 }
 assert.equal(await reserve(3,[file(1),samePath]),"recorded");
 assert.equal(snapshot(),before);
 add("new-live",[file(6),samePath]);
 add("free",[file(9)]);
 assert.deepEqual((await claim(2)).map(r=>r.seq),[4]);
 assert.equal(db.prepare("SELECT state FROM sub_submissions WHERE id='shadow'").get().state,"shadow");
 assert.equal(db.prepare("SELECT COUNT(*) n FROM sub_queue WHERE seq=1").get().n,0);
});
test("an inconsistent shadow receipt vetoes the entire group",async t=>{
 for (const change of [
  "UPDATE sub_submissions SET state='unknown'",
  "UPDATE sub_submissions SET id='other'",
  "UPDATE sub_receipts SET sha256='bad'",
  "INSERT INTO sub_claim_files VALUES('prior',1)",
  "INSERT INTO sub_taken SELECT sha256,path,seq,handle FROM sub_receipts WHERE seq=1",
  "INSERT INTO sub_queue(seq,submission,state,updated_at) VALUES(2,'shadow','queued','now')",
  "INSERT INTO sub_queue(seq,submission,state,updated_at,reason) VALUES(1,'shadow','rejected','now','reason')",
 ]) {
  const {db,add,reserve,locks}=await setup(t);
  add("shadow",[file(1),file(2)],"shadow");db.exec(change);
  assert.equal(await reserve(3,[file(6),{...file(9),path:file(1).path}]),"blocked");
  assert.deepEqual(locks(),[]);
 }
});
test("a site claim wins; reservation cannot move it, steal it or affect a retry",async t=>{
 const {add,claim,reserve,snapshot,locks}=await setup(t);
 add("site",[file(1),file(2)]);
 const files=await claim();const old=snapshot();
 assert.equal(files.length,2);
 assert.equal(await reserve(7,[file(3),file(2)]),"blocked");
 assert.deepEqual(locks(),[]);assert.equal(snapshot(),old);
 assert.deepEqual(await claim(),files);
});
test("HF first excludes the entire later site group by content OR path across both worker modes",async t=>{
 for(const changed of [{sha256:hash(900)},{path:"reductions/other.lean"},{}]){
  const {db,add,claim,reserve,locks}=await setup(t);
  assert.equal(await reserve(7,[file(1),file(2)]),"recorded");
  add("held",[file(4),{...file(2),...changed}]);
  add("free",[file(6)]);
  const old=db.prepare("SELECT * FROM sub_receipts").all();
  assert.deepEqual((await claim(1,{noLocal:true})).map(x=>x.seq),[3]);
  db.prepare("INSERT INTO sub_needs_local(seq,at) VALUES(1,?)").run(stamp.toISOString());
  assert.deepEqual(await claim(2,{needsLocalOnly:true}),[]);
  assert.deepEqual(await claim(3),[]);
  assert.deepEqual(locks(),[1,2]);
  assert.deepEqual(db.prepare("SELECT * FROM sub_receipts").all(),old);
  assert.deepEqual(db.prepare("SELECT state,attempts,claim FROM sub_queue WHERE seq<3").all().map(r=>[r.state,r.attempts,r.claim]),[["queued",0,null],["queued",0,null]]);
  assert.equal(db.prepare("SELECT count(*) n FROM sub_claim_files WHERE seq<3").get().n,0);
 }
});
test("a second scheduling group cannot acquire any prefix or reuse a previous batch ID",async t=>{
 const {reserve,locks}=await setup(t);
 assert.equal(await reserve(7,[file(2),file(3)]),"recorded");
 for(const prop of ["pr","head","path","sha256"]){
  const conflicting={...file(5),[prop]:file(3)[prop]};
  assert.equal(await reserve(8,[file(8),conflicting]),"blocked");
 }
 assert.equal(await reserve(7,[file(9)]),"blocked");
 assert.equal(await reserve(7,[file(2),file(3)]),"blocked");
 assert.deepEqual(locks(),[2,3]);
});
test("input rejection and SQLite uniqueness failure cannot leave a partial lock",async t=>{
 const {db,reserve,locks}=await setup(t);
 const duplicate=[file(1),file(1)];
 for(const batch of [duplicate,[file(1),{...file(2),path:"../bad"}],Array.from({length:17},(_,i)=>file(i+1))])
  await assert.rejects(reserve(7,batch));
 assert.throws(()=>db.prepare(HF_RESERVE_SQL).run(hash(2),JSON.stringify(duplicate)),/UNIQUE/);
 assert.deepEqual(locks(),[]);
});
test("lost response never grants a second attempt",async t=>{
 const {adapter,locks,reserve}=await setup(t);
 const lost={prepare:(s)=>({bind:(...args)=>({run:async()=>{
  await adapter.prepare(s).bind(...args).run(); return {success:true,meta:{changes:1}};
 }})})};
 await assert.rejects(reserveHfGroup(lost,hash(3),[file(2),file(3)]),/unknown reservation/);
 assert.equal(await reserve(3,[file(2),file(3)]),"blocked");
 assert.deepEqual(locks(),[2,3]);
});
test("even a late lock detected only at the atomic UPDATE protects every sibling",async t=>{
 let inserted=false;
 const {db,claim,add}=await setup(t,text=>{
  if(!inserted&&text.startsWith("UPDATE sub_queue SET state = 'claimed'")) {
   inserted=true;
   // Simulate post-selection drift. The normal HF writer rejects existing receipts.
   const f=file(2);
   db.prepare("INSERT INTO sub_hf_locks VALUES(?,?,?,?,?,?)")
     .run(f.pr,f.head,f.sha256,f.path,hash(7),stamp.toISOString());
  }
 });
 add("group",[file(1),file(2)]);
 assert.deepEqual(await claim(),[]);
 assert.equal(inserted,true);
 assert.equal(db.prepare("SELECT count(*) n FROM sub_queue WHERE state='queued' AND attempts=0").get().n,2);
});
test("an independently reconciled batch frees its paths without replaying prior jobs",async t=>{
 const {db,reserve,locks}=await setup(t);
 assert.equal(await reserve(7,[file(1),file(2)]),"recorded");
 const next={...file(8),path:file(1).path};
 assert.equal(await reserve(9,[next]),"blocked");
 // Local state only, no automatic reconciliation path exists in the implementation.
 db.prepare("INSERT INTO sub_hf_reconciled VALUES(?,?,?)").run(hash(7),"local test only",stamp.toISOString());
 assert.equal(await reserve(7,[file(9)]),"blocked");
 assert.equal(await reserve(8,[file(1)]),"blocked");
 assert.equal(await reserve(8,[{...file(4),sha256:file(1).sha256}]),"blocked");
 assert.equal(await reserve(9,[next]),"recorded");
 assert.deepEqual(locks(),[1,2,8]);
 assert.equal(await reserve(10,[{...file(9),path:file(1).path}]),"blocked");
});
test("prior site receipts still prevail over path release and never move on release",async t=>{
 const {db,reserve,locks,add,claim,snapshot}=await setup(t);
 assert.equal(await reserve(7,[file(1),file(2)]),"recorded");
 add("late",[file(6),{...file(4),path:file(2).path}]);
 assert.deepEqual(await claim(),[]);
 const before=snapshot();
 db.prepare("INSERT INTO sub_hf_reconciled VALUES(?,?,?)").run(hash(7),"local test only",stamp.toISOString());
 assert.equal(await reserve(9,[{...file(9),path:file(2).path}]),"blocked");
 assert.equal(snapshot(),before);
 assert.deepEqual(locks(),[1,2]);
 assert.deepEqual((await claim(2)).map(r=>r.seq),[1,2]);
});

test("reported landed and rejected states free the path only for different bytes",async t=>{
 for (const outcome of ["landed","rejected"]) {
  const {db,store,claim,add,reserve,snapshot}=await setup(t);
  add("origin",[file(6)]);
  await claim();
  const report=outcome==="landed"?{seq:1,outcome,sha:hash(66,40)}:{seq:1,outcome,reason:"fixture: rejected"};
  await store.report("claim-1",[report],stamp);
  assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq=1").get().state,outcome);
  const old=snapshot();
  assert.equal(await reserve(2,[file(1),{...file(8),sha256:file(6).sha256}]),"blocked");
  assert.equal(await reserve(3,[file(1),{...file(8),path:file(6).path}]),"recorded");
  assert.equal(snapshot(),old);
  assert.deepEqual(await claim(2),[]);
 }
});
test("one active, missing or inconsistent row vetoes the entire batch after an older terminal receipt",async t=>{
 for (const state of ["queued","claimed","quarantined","unknown","missing","stale","wrong-submission","malformed-landing"]){
  const {db,add,claim,store,reserve,locks}=await setup(t);
  add("origin",[file(3)]);
  await claim();
  await store.report("claim-1",[{seq:1,outcome:"rejected",reason:"invalid earlier proof"}],stamp);
  add("new",[{...file(8),path:file(3).path}],state);
  if(state==="stale")db.exec("UPDATE sub_queue SET state='rejected',reason='x',claim_until='2026-03-01' WHERE seq=2");
  if(state==="wrong-submission")db.exec("UPDATE sub_queue SET state='rejected',reason='x',submission='other' WHERE seq=2");
  if(state==="malformed-landing")db.exec("UPDATE sub_queue SET state='landed',landed_sha='bad',landed_at='bad' WHERE seq=2");
  assert.equal(await reserve(9,[file(1),{...file(9),path:file(3).path}]),"blocked");
  assert.deepEqual(locks(),[]);
 }
});
test("two simultaneous SQLite clients racing for overlapping groups obtain one whole group",async t=>{
 const {Worker}=await import("node:worker_threads");
 const {mkdtempSync,rmSync}=await import("node:fs");
 const {tmpdir}=await import("node:os");
 const {join}=await import("node:path");
 const root=mkdtempSync(join(tmpdir(),"hf-site-race-"));
 const path=join(root,"local.sqlite");
 const db=new DatabaseSync(path);
 t.after(()=>{db.close();rmSync(root,{recursive:true,force:true});});
 await new D1SubmitStore(d1(db)).init();
 const state=new Int32Array(new SharedArrayBuffer(4));
 const program=`
  const {parentPort,workerData}=require("node:worker_threads");
  const {DatabaseSync}=require("node:sqlite");
  const {state,path,sql,id,files}=workerData;
  const db=new DatabaseSync(path);
  db.exec("PRAGMA busy_timeout=5000");
  const st=db.prepare(sql);
  Atomics.add(state,0,1);Atomics.notify(state,0);
  while (Atomics.load(state,0)<2) {
   if (Atomics.wait(state,0,1,7000)==="timed-out") throw Error("peer timeout");
  }
  const n=st.run(id,files).changes;
  db.close();parentPort.postMessage(n);
 `;
 const run=(batch,files)=>new Promise((resolve,reject)=>{
  const w=new Worker(program,{eval:true,workerData:{state,path,sql:HF_RESERVE_SQL,id:hash(batch),files:JSON.stringify(files)}});
  let result;
  w.once("message",m=>{result=m;});
  w.once("error",reject);
  w.once("exit",c=>c===0?resolve(result):reject(new Error("worker failed")));
 });
 const counts=await Promise.all([run(7,[file(1),file(2)]),run(8,[file(3),{...file(4),path:file(1).path}])]);
 assert.deepEqual([...counts].sort(),[0,2]);
 assert.deepEqual(db.prepare("SELECT pr FROM sub_hf_locks ORDER BY pr").all().map(r=>r.pr),counts[0]?[1,2]:[3,4]);
});
