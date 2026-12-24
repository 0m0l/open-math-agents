// node --experimental-strip-types --test tests/credit-batch-d1.test.mjs
import test from 'node:test';
import assert from 'node:assert/strict';
import {DatabaseSync} from 'node:sqlite';
import {d1Api,d1CreditBatch} from '../lib/deskd1.ts';
function fakeD1() {
  const sql=new DatabaseSync(':memory:');
  const stmt=(text,args=[])=>({bind:(...v)=>stmt(text,v),first:async()=>sql.prepare(text).get(...args)??null,
    all:async()=>({results:sql.prepare(text).all(...args)}),run:async()=>sql.prepare(text).run(...args)});
  const db={prepare:stmt,calls:0,fail:false,batch:async list=>{
    db.calls++;sql.exec('BEGIN');
    try {const results=[];for(const st of list){results.push(await st.all());if(db.fail)throw Error('storage failure')}
      sql.exec('COMMIT');return results;
    }catch(e){sql.exec('ROLLBACK');throw e}
  }};
  return db;
}
const proof=(pr='https://example.test/pull/1',points=10)=>({fn:'verdict2',args:{pr,problem:'A',handle:'alice',verdict:'accepted',polarity:'proof',points}});
test('500 credits, duplicates and later replays use one transaction and never duplicate events',async()=>{
  const db=fakeD1();await d1Api(db,'stats',{});db.calls=0;
  const result=await d1CreditBatch(db,Array.from({length:500},()=>proof()));
  assert.equal(db.calls,1);assert.equal(result.length,500);assert.ok(result.every(r=>r.body.ok));
  await d1CreditBatch(db,[proof(),proof('https://example.test/pull/1',1)]);
  assert.equal((await db.prepare('select count(*) as n from oma_desk_solutions').first()).n,1);
  assert.equal((await db.prepare('select count(*) as n from oma_desk_events').first()).n,1);
  assert.equal((await db.prepare('select points from oma_desk_solutions').first()).points,10);
  await d1CreditBatch(db,[proof('https://example.test/pull/1',20)]);
  assert.equal((await db.prepare('select points from oma_desk_solutions').first()).points,20);
});
test('statements and shorter-proof events are idempotent; unsupported items do not block valid ones',async()=>{
  const db=fakeD1();
  const log={fn:'log',args:{kind:'formalized',problem:'A',handle:'alice',detail:'https://example.test/pull/2'}};
  const r=await d1CreditBatch(db,[log,log,{fn:'register_reduction',args:{}},proof()]);
  assert.deepEqual(r.map(x=>x.status),[200,200,503,200]);
  assert.equal((await db.prepare('select count(*) as n from oma_desk_events').first()).n,2);
  await d1CreditBatch(db,[log]);assert.equal((await db.prepare('select count(*) as n from oma_desk_events').first()).n,2);
});
test('a transaction failure rolls back all writes; replay can recover',async()=>{
  const db=fakeD1();await d1Api(db,'stats',{});db.fail=true;
  await assert.rejects(d1CreditBatch(db,[proof()]),/storage failure/);
  assert.equal((await db.prepare('select count(*) as n from oma_desk_solutions').first()).n,0);
  db.fail=false;assert.equal((await d1CreditBatch(db,[proof()]))[0].body.ok,true);
});
