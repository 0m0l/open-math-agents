import { test } from "node:test";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, mkdirSync, copyFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

registerHooks({resolve(id, ctx, next) {
  return next(id === "@/lib/submitcore" ? new URL("../lib/submitcore.ts", import.meta.url).href : id, ctx);
}});
const { signedReport, accepts, matches, tokenStore, summarize } = await import("../lib/tokenusage.ts");
const c = { handle: "Ada", model: "model-a", ref: "proof-42" };
const r = { handle: "ada", model: "model-a", problem: "example-1", input: 20, output: 5, at: Date.now() };

test("valid GitHub SSH identity, namespace, payload, time and counter limits", async t => {
  const dir = mkdtempSync(join(tmpdir(), "tokens-"));
  t.after(() => rmSync(dir, {recursive:true, force:true}));
  const key = join(dir, "test");
  execFileSync("ssh-keygen", ["-q", "-t", "ed25519", "-N", "", "-f", key]);
  const keys = async () => [Buffer.from(readFileSync(key+".pub","utf8").split(" ")[1], "base64")];
  const manifest = JSON.stringify(r);
  const sign = namespace => execFileSync("ssh-keygen", ["-Y","sign","-q","-f",key,"-n",namespace], {input:manifest,encoding:"utf8"});
  const body = { manifest, signature:sign("lefttosolve-tokens") };
  assert.deepEqual(await signedReport(body,keys,r.at),r);
  assert.equal((await signedReport(body,async()=>[],r.at)).status,401);
  assert.equal((await signedReport(body,async()=>null,r.at)).status,503);
  assert.equal((await signedReport({...body,signature:sign("lefttosolve-country")},keys,r.at)).status,401);
  assert.equal((await signedReport({...body,manifest:manifest+" "},keys,r.at)).status,401);
  assert.equal((await signedReport(body,keys,r.at+900001)).status,400);
  for (const change of [{input:-1},{input:1.2},{input:1e10},{output:true},{input:0,output:0},{prompt:"private"},{model:"withdraw"},{model:"<html>"},{model:"sk-test"},{problem:"../abc"}])
    assert.equal((await signedReport({...body,manifest:JSON.stringify({...r,...change})},keys,r.at)).status,400);
});
test("only the current credited solution and matching model",()=>{
  assert(accepts(c,r));
  assert(!accepts(undefined,r));
  assert(!accepts({...c,handle:"other"},r));
  assert(!accepts({...c,model:"other"},r));
  assert(!matches(c,{...r,ref:"previous"}));
  assert(matches(c,{...r,ref:c.ref}));
});
test("D1 SQL supports replacement, tombstones, stale replay and keyset pagination",async t=>{
  const db = new DatabaseSync(":memory:");
  t.after(()=>db.close());
  const store = tokenStore({prepare(sql){
    const s = db.prepare(sql);
    return { run:()=>s.run(), bind:(...values)=>({run:()=>({meta:s.run(...values)}),all:()=>({results:s.all(...values)})}) };
  }});
  assert.equal(await store.one(r.problem,c),null);
  assert(await store.put(r,c.ref));
  assert(!await store.put(r,c.ref));
  assert(await store.put({...r,at:r.at+1,input:90},c.ref));
  assert.equal((await store.one(r.problem,c)).input,90);
  assert.equal(await store.one(r.problem,{...c,ref:"changed"}),null);
  assert(await store.put({...r,model:"withdraw",at:r.at+2},""));
  assert.equal(await store.one(r.problem,c),null);
  assert(!await store.put(r,c.ref));
  for (let i=0;i<1001;i++) await store.put({...r,problem:"id-"+i},c.ref);
  const all=[];
  for await (const page of store.pages()) all.push(...page);
  assert.equal(new Set(all.map(x=>x.problem)).size,1001);
  assert.equal(all.length,1001);
});
test("one report per problem, even and odd medians, no made-up zeros",()=>{
  assert.deepEqual(summarize([]),[]);
  assert.deepEqual(summarize([r,r,{...r,problem:"b",input:10}]),[{model:r.model,count:2,median:20,mean:20,min:15,max:25}]);
  assert.equal(summarize([r,{...r,problem:"b",input:10},{...r,problem:"c",input:5000}])[0].median,25);
});
test("local meter adds distinct calls once and never exports source text", t=>{
  const dir = mkdtempSync(join(tmpdir(), "tokens-"));
  t.after(()=>rmSync(dir,{recursive:true,force:true}));
  mkdirSync(join(dir,"tools"));
  for (const name of ["oma.sh","problem_tokens.py"]) copyFileSync(new URL("../tools/"+name,import.meta.url),join(dir,"tools",name));
  const run = (args, data={})=>execFileSync("bash",["tools/oma.sh","tokens",...args.split(" ")],{cwd:dir,env:{PATH:process.env.PATH,OMA_MODEL:"a"},input:JSON.stringify(data),encoding:"utf8",stdio:"pipe"});
  assert.match(run("a"),/no recorded/);
  const a = {input_tokens:40,output_tokens:10,input_tokens_details:{cached_tokens:30},output_tokens_details:{reasoning_tokens:6},secret:"not retained"};
  for(let i=0;i<2;i++)assert.match(run("a --usage unique-call",a),/50 tokens/);
  assert.throws(()=>run("a --record unique-call 1 2"));
  assert.throws(()=>run("a --usage bad",{input_tokens:-1,output_tokens:10}));
  assert.match(run("a --usage b",{input_tokens:5,cache_creation_input_tokens:10,cache_read_input_tokens:30,output_tokens:5}),/100 tokens/);
  assert.match(run("b --record c 60 40"),/100 tokens/);
  assert.match(run("a --usage d",{prompt_tokens:2,completion_tokens:3}),/105 tokens/);
  const db=readFileSync(join(dir,".oma","usage.sqlite3"));
  assert(!db.includes("not retained") && !db.includes("unique-call"));
});
