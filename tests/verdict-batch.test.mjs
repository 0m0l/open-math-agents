// Offline tests of the real single and bulk routes. No Next install, network or database required.
// node --experimental-strip-types --test tests/verdict-batch.test.mjs
import test from 'node:test';
import assert from 'node:assert/strict';
import { registerHooks } from 'node:module';

const stubs = {
  'server-only': 'export {};',
  'cloudflare:workers': 'export const env = {}; export function waitUntil(p) { p.catch(() => {}); }',   // (lib/edgecache.ts)
  '@/lib/site': 'export const REPO="o/r", SITE="https://example.test";',
  '@/data/utility.json': 'export default {};',
  '@/lib/desk': `export const json=(b,status=200)=>Response.json(b,{status});
    export const guarded=f=>async r=>{try{return await f(r)}catch{return json({error:"desk_unavailable"},503)}};`,
  '@/lib/catalog': 'export const getProblem=id=>globalThis.fixture.problems[id];',
  '@/lib/stepinfo': 'export const reductionFile=async()=>globalThis.fixture.reductionFile ?? ({ok:true});',
  '@/lib/db': `import {stageCredit} from '@/lib/creditbatch';
    export const deskOnline=true;
    const write=async(fn,args)=>{ if (!stageCredit(fn,args)) throw Error('unstaged write'); return {ok:true}; };
    export const verdict2=a=>write('verdict2',a), registerReduction=a=>write('register_reduction',a);
    export const logEvent=(kind,problem,handle,detail)=>write('log',{kind,problem,handle,detail});
    export const getStepsStrict=async()=>globalThis.fixture.steps;
    export const commitCredits=async writes=>globalThis.fixture.commit(writes);`,
  '@/lib/team': `import {stageCredit} from '@/lib/creditbatch';
    export const creditCandidates=async()=>[];
    export const verdict3=async a=>{stageCredit('verdict3',a);return {ok:true}};`,
  '@/lib/deskoffline': 'export const dbDown=()=>true;',
  // OMA_MERGED_SOURCE_TRUST (lib/mergedsource.ts kvSourceTrust) over the fixture's switch and KV, never audited here.
  '@/lib/mergedtrust': `import {kvSourceTrust} from '@/lib/mergedsource';
    export const mergedSourceTrust=()=>kvSourceTrust(()=>globalThis.fixture.kv??null,globalThis.fixture.trustSwitch,()=>0.5);`,
  '@/lib/submitenv': 'export const submitStore=()=>({receiptForCredit:async n=>globalThis.fixture.receipts[n]});',
  '@/lib/submitcore': `export const receiptAsPr=(r,site,status)=>({merged:true,base:'main',handle:r.handle,
    body:'',mergeSha:r.landedSha,url:site+'/r/'+r.seq,openedAt:null,files:[{filename:r.path,status}]});`,
};
registerHooks({
  resolve(s,c,next) {
    if (s in stubs) return {url:'stub:'+s,format:'module',shortCircuit:true};
    if (s.startsWith('@/')) return next(new URL('../'+s.slice(2)+'.ts',import.meta.url).href,c);
    if (s==='../route') return next(new URL('../app/api/verdict/route.ts',import.meta.url).href,c);
    return next(s,c);
  },
  load(u,c,next) {return u.startsWith('stub:')?{format:'module',source:stubs[u.slice(5)],shortCircuit:true}:next(u,c)},
});
const {POST}=await import('../app/api/verdict/batch/route.ts');
const {POST:single}=await import('../app/api/verdict/route.ts');
const {creditBatch,stageCredit,MAX_CREDIT_BATCH_ITEMS}=await import('../lib/creditbatch.ts');
const {gitBlobSha}=await import('../lib/mergedsource.ts');
const pair=await crypto.subtle.generateKey({name:'RSASSA-PKCS1-v1_5',modulusLength:2048,
  publicExponent:new Uint8Array([1,0,1]),hash:'SHA-256'},true,['sign','verify']);
const jwk={...await crypto.subtle.exportKey('jwk',pair.publicKey),kid:'batch'};
let jwksReads=0, rawReads=0;
globalThis.fetch=async url=>{
  if (String(url).endsWith('/.well-known/jwks')) {jwksReads++;return Response.json({keys:[jwk]})}
  if (String(url).startsWith('https://raw.githubusercontent.com/')) {rawReads++;return new Response('',{status:503})}
  throw Error('unexpected network request: '+url);
};
const b64=x=>Buffer.from(JSON.stringify(x)).toString('base64url');
async function token(overrides={}) {
  const data=b64({alg:'RS256',kid:'batch'})+'.'+b64({iss:'https://token.actions.githubusercontent.com',aud:'lefttosolve.com',
    repository_id:'1471973920',repository:'o/r',ref:'refs/heads/main',workflow_ref:'o/r/.github/workflows/batch-pr.yml@refs/heads/main',
    exp:Date.now()/1000+3600,...overrides});
  return data+'.'+Buffer.from(await crypto.subtle.sign('RSASSA-PKCS1-v1_5',pair.privateKey,new TextEncoder().encode(data))).toString('base64url');
}
const oidc=await token();
function reset() {
  process.env.OMA_CREDIT_BATCH='1';
  const stored=new Map(), calls=[];
  globalThis.fixture={problems:{A:{id:'A',kind:'open',difficulty:5},U:{id:'U',kind:'unformalized',difficulty:5}},steps:[],receipts:{},calls,stored,
    commit:async writes=>{calls.push(writes);return writes.map(w=>{const key=JSON.stringify(w);stored.set(key,w);return {status:200,body:{ok:true}}})}};
}
const src='theorem OMA.proof : True := trivial\n';
const base={pr:1,merged:true,base:'main',handle:'alice',body:'Agent: test\nModel: test',mergeSha:'a'.repeat(40),
  url:'https://github.com/o/r/pull/1',files:[{filename:'proofs/A.lean',status:'added'}],source:src,sourceBlob:await gitBlobSha(src)};
async function send(items,auth=oidc) {
  const r=await POST(new Request('https://example.test/api/verdict/batch',{method:'POST',body:JSON.stringify({oidc:auth,items})}));
  return {status:r.status,...await r.json()};
}
test('batch bounds, malformed bodies and authentication reject before writes',async()=>{
  reset();
  assert.equal(MAX_CREDIT_BATCH_ITEMS,30);
  for (const items of [null,[],Array(31).fill(base),Array(500).fill(base)]) assert.equal((await send(items)).status,400);
  const bad=await POST(new Request('https://example.test/api/verdict/batch',{method:'POST',body:'{'}));
  assert.equal(bad.status,400);
  for(const auth of ['', 'forged',await token({aud:'other'}),await token({ref:'refs/heads/fork'}),
    await token({workflow_ref:'o/r/.github/workflows/evil.yml@refs/heads/main'}),await token({exp:1})])
    assert.equal((await send([base],auth)).status,401);
  assert.equal(fixture.calls.length,0);
});
test('30 items use one store batch, ordered results, duplicate replay keeps one credit',async()=>{
  reset();
  const r=await send(Array(30).fill(base));
  assert.equal(r.results.length,30);assert.equal(fixture.calls.length,1);assert.equal(fixture.calls[0].length,30);
  r.results.forEach((x,i)=>assert.deepEqual(x,{index:i,status:200,body:{ok:true}}));
  assert.equal(fixture.stored.size,1);
  await send([base]);assert.equal(fixture.stored.size,1);assert.equal(jwksReads,1);
});
test('batch is default off, before body parsing, authentication, reads or writes; explicit 1 enables it',async()=>{
  reset();const before=jwksReads;
  for (const flag of [undefined,'0','true','']) {
    if (flag===undefined) delete process.env.OMA_CREDIT_BATCH; else process.env.OMA_CREDIT_BATCH=flag;
    const r=await POST({json:()=>{throw Error('disabled route parsed a body')}});
    assert.equal(r.status,503);assert.deepEqual(await r.json(),{error:'batch_disabled'});
  }
  assert.equal(jwksReads,before);assert.equal(fixture.calls.length,0);
  process.env.OMA_CREDIT_BATCH='1';assert.equal((await send([base])).results[0].body.ok,true);
});
test('co-staged parent and child proof/reduction stay retryable even when raw main returns 404',async()=>{
  const source='namespace OMA.R_A_R1\ndef H1 : Prop := True\ndef H2 : Prop := True\nend OMA.R_A_R1';
  const parent={...base,files:[{filename:'reductions/A.R1.lean',status:'added'}],source,sourceBlob:await gitBlobSha(source)};
  for (const file of ['proofs/A.R1.H1.lean','reductions/A.R1.H1.R1.lean']) {
    for (const parentFirst of [true,false]) {
      reset();fixture.reductionFile={ok:false,missing:true};
      // (a reduction's hypotheses are read in its own namespace, lib/steps.ts reductionNamespace: the child reduction
      // declares OMA.R_A_R1_H1_R1, not its parent's)
      const childSource=file.startsWith('reductions/')?source.replaceAll('OMA.R_A_R1','OMA.R_A_R1_H1_R1'):source;
      const child={...parent,files:[{filename:file,status:'added'}],pr:2,url:'https://github.com/o/r/pull/2',
        source:childSource,sourceBlob:await gitBlobSha(childSource)};
      // The unchanged single route exhibits the terminal refusal on this database snapshot.
      delete process.env.OMA_CREDIT_BATCH;
      const singleResponse=await single(new Request('https://example.test/api/verdict',
        {method:'POST',body:JSON.stringify({...child,oidc})}));
      assert.equal((await singleResponse.json()).error,file.startsWith('proofs/')?'unknown_step':'unknown_target');
      process.env.OMA_CREDIT_BATCH='1';
      fixture.commit=async writes=>{fixture.calls.push(writes);fixture.steps=[{id:'A.R1.H1',points:5}];
        return writes.map(()=>({status:200,body:{ok:true}}))};
      const results=(await send(parentFirst?[parent,child]:[child,parent])).results;
      assert.deepEqual(results[parentFirst?1:0].body.error,'step_not_registered_yet');
      assert.equal(results[parentFirst?1:0].status,503);
      assert.equal(results[parentFirst?0:1].body.ok,true);
      assert.equal(fixture.calls[0].length,1);
      assert.equal((await send([child])).results[0].body.ok,true);
      // A lost/failed parent commit must not make its child terminal either.
      fixture.steps=[];fixture.commit=async()=>{throw Error('parent commit unavailable')};
      assert.ok((await send([parent,child])).results.every(r=>r.status===503));
    }
  }
});
test('mixed valid items and single-route refusals retain their individual results',async()=>{
  reset();
  const r=await send([base,null,{...base,merged:false},{...base,mergeSha:'bad'},
    {...base,files:[]},{...base,files:[{filename:'proofs/unknown.lean',status:'added'}]},
    {...base,files:[{filename:'proofs/U.lean',status:'added'}]},
    {...base,sourceBlob:'0'.repeat(40)}, {...base,files:[{filename:'proofs/A.R1.H1.lean',status:'added'}]},
    {...base,pr:'1'}, {...base,files:[{filename:'other/A.lean',status:'added'}]}]);
  assert.deepEqual(r.results.map(x=>x.body.error??'ok'),['ok','bad_request','not_merged','bad_request',
    'not_a_single_new_file','unknown_problem','not_formalized_yet','github_unavailable','step_not_registered_yet',
    'trusted_caller_required','not_a_proof']);
  assert.equal(fixture.calls[0].length,1);
});
test('file fragment links require batch workflow; item tokens cannot override envelope',async()=>{
  reset();const item={...base,url:base.url+'#proofs/A.lean',oidc};
  assert.equal((await send([item])).results[0].body.ok,true);
  const single=await token({workflow_ref:'o/r/.github/workflows/verdict.yml@refs/heads/main'});
  assert.equal((await send([item],single)).results[0].body.error,'bad_request');
});
test('statements, shorter proofs, disproof polarity and reduction registration use the existing rules',async()=>{
  reset();const disproof='theorem OMA.disproof : False := by trivial';
  const reduction='namespace OMA.R_A_R1\ndef H1 : Prop := True\ndef H2 : Prop := True\nend OMA.R_A_R1';
  const r=await send([
    {...base,files:[{filename:'statements/A.lean',status:'added'}]},
    {...base,files:[{filename:'proofs/A.lean',status:'modified'}]},
    {...base,source:disproof,sourceBlob:await gitBlobSha(disproof)},
    {...base,files:[{filename:'reductions/A.R1.lean',status:'added'}],source:reduction,sourceBlob:await gitBlobSha(reduction)},
  ]);
  assert.ok(r.results.every(x=>x.body.ok),JSON.stringify(r));
  assert.deepEqual(fixture.calls[0].map(x=>x.fn),['log','log','verdict2','register_reduction']);
  assert.equal(fixture.calls[0][2].args.polarity,'disproof');
});
test('receipts require batch workflow and the exact landed SHA',async()=>{
  reset();fixture.receipts[9]={seq:9,state:'landed',landedSha:base.mergeSha,path:'proofs/A.lean',handle:'bob',content:src,gitBlob:base.sourceBlob};
  const r=await send([{receipt:9,mergeSha:base.mergeSha},{receipt:9,mergeSha:'b'.repeat(40)},{receipt:10,mergeSha:base.mergeSha}]);
  assert.deepEqual(r.results.map(x=>x.body.error??'ok'),['ok','not_landed','no_such_receipt']);
  assert.equal(fixture.calls[0][0].args.handle,'bob');assert.equal(fixture.calls[0][0].args.pr,'https://example.test/r/9');
  const other=await token({workflow_ref:'o/r/.github/workflows/backlog.yml@refs/heads/main'});
  assert.equal((await send([{receipt:9,mergeSha:base.mergeSha}],other)).results[0].status,401);
});
test('store failures never expose staged acknowledgements; concurrent requests stay isolated',async()=>{
  reset();fixture.commit=async()=>{throw Error('timeout after commit')};
  const r=await send([base,null]);assert.equal(r.results[0].status,503);assert.equal(r.results[1].status,400);
  const seen=[];
  const run=n=>creditBatch([n],async item=>{await new Promise(r=>setTimeout(r,2));stageCredit('verdict2',{pr:item});return Response.json({ok:true})},
    async writes=>{seen.push(writes);return [{status:200,body:{ok:true}}]});
  await Promise.all([run(1),run(2)]);assert.deepEqual(seen.map(w=>w[0].args.pr).sort(),[1,2]);
  assert.equal(stageCredit('verdict2',{}),false);
});
test('merged-source trust: off reads raw GitHub per credit as before; on uses the authenticated copy without it',async()=>{
  const kv={async get(){return null},async put(){throw Error('no audit here')}};
  const reduction='namespace OMA.R_A_R1\ndef H1 : Prop := True\ndef H2 : Prop := True\nend OMA.R_A_R1';
  const items=[base,{...base,files:[{filename:'reductions/A.R1.lean',status:'added'}],source:reduction,sourceBlob:await gitBlobSha(reduction)},
    {...base,sourceBlob:'0'.repeat(40)}];
  for (const [flag,reads] of [[undefined,3],['0',3],['1',1]]) {
    reset();fixture.kv=kv;fixture.trustSwitch=flag;
    const before=rawReads;
    const r=await send(items);
    assert.deepEqual(r.results.map(x=>x.body.error??'ok'),['ok','ok','github_unavailable']);
    // with trust on only the credit without a matching copy reads GitHub
    assert.equal(rawReads-before,reads,String(flag));
  }
  reset();fixture.kv={async get(){return '{"off":true}'}};fixture.trustSwitch='1';
  const before=rawReads;await send([base]);assert.equal(rawReads-before,1);   // turned off by an audit: read again
  reset();fixture.kv=kv;fixture.trustSwitch='1';fixture.receipts[9]={seq:9,state:'landed',landedSha:base.mergeSha,
    path:'proofs/A.lean',handle:'bob',content:src,gitBlob:base.sourceBlob};
  const at=rawReads;assert.equal((await send([{receipt:9,mergeSha:base.mergeSha}])).results[0].body.ok,true);
  assert.equal(rawReads,at);   // a site landing's D1 receipt copy is trusted too
});
