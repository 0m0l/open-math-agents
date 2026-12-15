// Run with Node and Miniflare 5 after installing the app's dependencies.
// node --experimental-strip-types --no-warnings tests/hfreserve-d1.mjs
// All three modes must retain the prerequisite check on every window and update.
import {prerequisiteOf} from '../lib/prereq.ts';
import {MAIN_GEN_GUARD} from '../lib/mainindex.ts';
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {D1SubmitStore} from '../lib/submitstore.ts';
import {reserveHfGroup} from '../lib/hfreserve.ts';
const {Miniflare,convertV4MiniflareOptions}=createRequire(import.meta.url)('miniflare');
for (const opts of [{},{needsLocalOnly:true},{noLocal:true}]) {
const mf=new Miniflare(convertV4MiniflareOptions({modules:true, script:'export default {fetch(){return new Response(null,{status:404})}}',host:'127.0.0.1', port:0,d1Databases:['TEST'],d1Persist:false}));
const h=(n,len=64)=>n.toString(16).padStart(len,'0');
const file=n=>({pr:n,sha256:h(n+1000),head:h(n,40),path:'proofs/example-'+n+'.lean'});
try {
 const db=await mf.getD1Database('TEST');
 const log=[], observed=new Map();
 const store=new D1SubmitStore({prepare(sql){
   if(sql.includes("WITH c AS MATERIALIZED")||sql.includes("UPDATE sub_queue SET state = 'claimed'")) {
     log.push({stage:sql.includes("WITH c")?"window":"claim", guarded:sql.includes("sub_prereq hp")});
     return {bind(...args) {
       observed.set(sql,args);
       return db.prepare(sql).bind(...args);
     }};
   }
   return db.prepare(sql);
 },batch:x=>db.batch(x)}, {prereqHold:{mainGenGuard:MAIN_GEN_GUARD, prerequisiteOf}});
 await store.init();
 const stamp=new Date(), now=stamp.toISOString();
 const write=(sql,...args)=>db.prepare(sql).bind(...args).run();
 let seq=0;
 async function incoming(id,group){
  await write('INSERT INTO sub_submissions VALUES(?,?,?,?,?,?,?,?,?,?,?,?)',id,id,now,'agent','model','manifest','sig','type',group.length,group.length,'live','[]');
  for(const f of group){
   seq++;
   await write('INSERT INTO sub_blobs VALUES(?,?,?,?)',f.sha256,f.head,2,'xy');
   await write('INSERT INTO sub_receipts VALUES(?,?,?,?,?,?,?,?,?,?)',seq,now,id,f.path,f.head,f.sha256,id,h(3),h(seq-1),h(seq));
   await write("INSERT INTO sub_queue(seq,submission,state,updated_at) VALUES(?,?,'queued',?)",seq,id,now);
   await write('INSERT INTO sub_taken VALUES(?,?,?,?)',f.sha256,f.path,seq,id);
  }
 }
 const reserve=(n,items)=>reserveHfGroup(db,h(n),items);
 const rows=async(sql)=>(await db.prepare(sql).all()).results;
 const claim=id=>store.claim(32,8e6,id,3600,stamp,now,opts);
 await write("INSERT INTO main_sync(k,commit_sha,synced_at,observed_at,gen,load_gen) VALUES(1,?,?,?,1,1)",h(55,40),now,now);
 // The indexed emptiness probe depends on the database enforcing positive PRs
 // even on writes outside reserveHfGroup. No invalid row may enter the table.
 for (const pr of [0,-1]) {
   await assert.rejects(write('INSERT INTO sub_hf_locks VALUES(?,?,?,?,?,?)',
     pr,h(8,40),h(8),'proofs/example-8.lean',h(8),now),/CHECK constraint failed/);
 }
 assert.equal((await rows('SELECT count(*) n FROM sub_hf_locks'))[0].n,0);
 assert.equal(await reserve(90,[]),'inactive');
 const result=await Promise.all([reserve(100,[file(1),file(2)]),reserve(101,[file(3),{...file(4),path:file(1).path}])]);
 assert.deepEqual([...result].sort(),['blocked','recorded']);
 const existing=await rows('SELECT * FROM sub_hf_locks ORDER BY pr');
 assert.equal(existing.length,2);
 assert.equal(existing[0].batch,existing[1].batch);
 await incoming('held',[file(10),{...file(11),path:file(1).path}]);
 await incoming('other',[file(12)]);
 assert.equal(await reserve(102,[file(13),file(12)]),'blocked');
 await incoming('statement',[{...file(14),path:"statements/example-15.lean"}]);
 await incoming('proof',[file(15)]);
 if(opts.needsLocalOnly)await write("INSERT INTO sub_needs_local(seq,at) SELECT seq,? FROM sub_queue",now);
 const selected=await claim('test-1');
 console.log('Mode', opts, 'guards',log,'selected',selected.map(x=>x.seq));
 assert.ok(log.filter(x=>x.stage==='window').length>=2);
 assert.ok(log.filter(x=>x.stage==='claim').length>=2);
 assert.ok(log.every(x=>x.guarded));
 assert.ok(observed.size>=3);
 for (const [sql,args] of observed) {
   const result=await db.prepare('EXPLAIN QUERY PLAN '+sql).bind(...args).all();
   const plan=result.results.map(row=>row.detail).join('\n');
   assert.match(plan,/SEARCH sub_hf_locks USING INTEGER PRIMARY KEY \(rowid>\?\)/);
   assert.doesNotMatch(plan,/SCAN (?:sub_hf_locks|hf|hr|done)\b/);
 }
 assert.deepEqual(selected.map(x=>x.seq),[3,4]);
 assert.deepEqual((await rows('SELECT state FROM sub_queue ORDER BY seq')).map(x=>x.state),['queued','queued','claimed','claimed','queued']);
 assert.equal((await rows('SELECT * FROM sub_hf_locks')).length,2);
 assert.equal((await rows('SELECT * FROM sub_receipts')).length,5);
 console.log('D1 local OK: inactive scope, atomic race, prior receipt, late grouped submission, unrelated progress and all receipts retained.');
} finally {await mf.dispose()}
}
