// Real lib/db dispatch and staging, with offline Supabase transport and an in-memory biology D1.
// node --experimental-strip-types --test tests/credit-batch-store.test.mjs
import test from 'node:test';
import assert from 'node:assert/strict';
import {registerHooks} from 'node:module';
import {DatabaseSync} from 'node:sqlite';
const sqlite=new DatabaseSync(':memory:');
const stmt=(s,a=[])=>({bind:(...v)=>stmt(s,v),first:async()=>sqlite.prepare(s).get(...a)??null,
  all:async()=>({results:sqlite.prepare(s).all(...a)}),run:async()=>sqlite.prepare(s).run(...a)});
globalThis.bio={prepare:stmt,batch:async ss=>{const out=[];for(const s of ss)out.push(await s.all());return out}};
const stubs={'server-only':'export {};','cloudflare:workers':'export const env={BIO_DESK_DB:globalThis.bio};',
  '@/lib/biology':'export const biologyProblem=id=>id.startsWith("bio-")?{id}:null;'};
registerHooks({resolve(s,c,next){if(s in stubs)return {url:'stub:'+s,shortCircuit:true,format:'module'};
  return next(s.startsWith('@/')?new URL('../'+s.slice(2)+'.ts',import.meta.url).href:s,c)},
  load(u,c,next){return u.startsWith('stub:')?{source:stubs[u.slice(5)],format:'module',shortCircuit:true}:next(u,c)}});
process.env.SUPABASE_URL='https://database.invalid';process.env.SUPABASE_PUBLISHABLE_KEY='fixture';process.env.OMA_DB_SECRET='fixture-secret';
const db=await import('../lib/db.ts');
const {creditBatch}=await import('../lib/creditbatch.ts');
const calls=[];let mode='ok';
globalThis.fetch=async(url,init)=>{
  const body=JSON.parse(init.body);calls.push({url,body});
  if(mode==='lost')throw Error('lost response');
  if(mode==='malformed')return Response.json([{status:200,body:{ok:true}}]);
  if(url.endsWith('/oma_api'))return Response.json({ok:true});
  assert.ok(url.endsWith('/oma_verdict_batch'));
  return Response.json(body.p_items.map((w,i)=>({status:200,body:i===1?{error:'too_many_reductions'}:{ok:true}})));
};
const args=problem=>({problem,handle:'alice',pr:'https://example.test/'+problem,verdict:'accepted',polarity:'proof',agent:null,model:null,points:10});
test('outside staging the original single write still calls oma_api',async()=>{
  calls.length=0;assert.deepEqual(await db.verdict2(args('A')),{ok:true});
  assert.equal(calls.length,1);assert.equal(calls[0].url,'https://database.invalid/rest/v1/rpc/oma_api');
  assert.equal(calls[0].body.p_fn,'verdict2');
});
test('real db captures per-item writes and sends exactly one bulk RPC with the existing secret',async()=>{
  calls.length=0;
  const r=await creditBatch(['A','B','C'],async p=>Response.json(await db.verdict2(args(p))),db.commitCredits);
  assert.equal(calls.length,1);assert.equal(calls[0].body.p_secret,'fixture-secret');
  assert.equal(calls[0].body.p_items.length,3);assert.equal(r[1].body.error,'too_many_reductions');
  assert.equal(r[0].body.ok,true);assert.equal(r[2].body.ok,true);
});
test('biology D1 and mathematics Supabase commit separately and retain input order',async()=>{
  calls.length=0;
  const r=await db.commitCredits(['bio-A','A','bio-B'].map(problem=>({fn:'verdict2',args:args(problem)})));
  assert.equal(calls.length,1);assert.equal(calls[0].body.p_items.length,1);
  assert.equal(calls[0].body.p_items[0].args.problem,'A');assert.ok(r.every(x=>x.body.ok));
  assert.equal(sqlite.prepare('select count(*) as n from oma_desk_solutions').get().n,2);
});
test('short or lost bulk responses never acknowledge pending writes',async()=>{
  for (mode of ['malformed','lost']) {
    const r=await db.commitCredits(['D','E'].map(problem=>({fn:'verdict2',args:args(problem)})));
    assert.deepEqual(r.map(x=>x.status),[503,503]);assert.ok(r.every(x=>x.body.ok===undefined));
  }
});
