import "./coordinator-tls.mjs";
import { test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { registerHooks } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { handler } from "../tools/hetzner/service.mjs";
import { importKeys, manageKeys, open } from "../tools/hetzner/store.mjs";

const mocks = {
  "@/lib/desk": "export const guarded = fn => fn, json = (body,status) => Response.json(body,{status});",
  "@/lib/submitenv": "export const githubKeys = (...args) => globalThis.legacyLookup(...args);",
  "@/lib/countryenv": "export const countryDeclarations = {put: async () => true};",
  "@/lib/tokenenv": `export const publicTokens = () => ({ put: async () => true }),
    creditLookup = () => async () => ({handle:"Alice",model:"model",ref:"/r/123"});`,
};
registerHooks({resolve(id, context, next) {
  if (Object.hasOwn(mocks,id)) return next("data:text/javascript," + encodeURIComponent(mocks[id]), context);
  if (!id.startsWith("@/")) return next(id, context);
  const json = id.endsWith(".json");
  const result = next(new URL("../" + id.slice(2) + (json ? "" : ".ts"), import.meta.url).href, context);
  return json ? { ...result, importAttributes: { type:"json" } } : result;
}});

const country = await import("../app/api/country/route.ts");
const tokens = await import("../app/api/tokens/route.ts");
const origin = "https://coordinator.test", key = "a".repeat(64);

test("signed reports use only current coordinator registration after cutover", async t => {
  const dir = mkdtempSync(join(tmpdir(), "report-keys-"));
  t.after(() => rmSync(dir, { recursive:true, force:true }));
  const file = join(dir, "test");
  execFileSync("ssh-keygen", ["-q", "-t", "ed25519", "-N", "", "-f", file]);
  const publicKey = readFileSync(file+".pub","utf8").split(" ")[1];
  for (const [k,v] of Object.entries({ OMA_HETZNER_ORIGIN:origin, OMA_ENROLLMENT_KEY:key })) {
    const saved = process.env[k];
    t.after(() => { if (saved === undefined) delete process.env[k]; else process.env[k] = saved; });
    process.env[k] = v;
  }
  globalThis.legacyLookup = t.mock.fn(async () => [Buffer.from(publicKey, "base64")]);
  t.after(() => { delete globalThis.legacyLookup; });
  let reply;
  const calls = [];
  t.mock.method(globalThis, "fetch", async (url, init) => {
    calls.push({url, init});
    return reply(new Request(url, init));
  });
  assert.match((await (await country.GET()).json()).sign, /registered SSH key/);
  const cases = [
    [country, "country", "lefttosolve country v1\nhandle Alice\ncountry FR\ntime " + new Date().toISOString() + "\n"],
    [tokens, "tokens", JSON.stringify({handle:"Alice", at:Date.now(), model:"model", input:1, output:2, problem:"abc"})],
  ];
  for (const [route,name,manifest] of cases) {
    const signature = execFileSync("ssh-keygen", ["-Y","sign","-q","-f",file,"-n","lefttosolve-"+name],
      { input:manifest, encoding:"utf8" });
    const post = (sig = signature) => route.POST(new Request("https://site.test/api/"+name, {
      method:"POST", headers:{cookie:"session=private"}, body:JSON.stringify({manifest,signature:sig}),
    }));
    calls.length = 0;
    assert.equal((await post("invalid")).status, name === "country" ? 400 : 401);
    assert.equal(calls.length, 0);
    const svc = await open(":memory:", true);
    t.after(() => svc.db.close());
    const owner = {handle:"Alice", userId:7};
    importKeys(svc.db, { ...owner, keys:["ssh-ed25519 " + publicKey] });
    reply = handler(svc, {enrollmentKey:key});
    assert.equal((await post()).status, 200);
    const [{url, init}] = calls;
    assert.equal(url, origin+"/internal/verify-key");
    assert.equal(init.redirect, "error");
    assert.equal(init.method, "POST");
    assert.equal(init.cache, "no-store");
    assert.deepEqual(init.headers, {Authorization:"Bearer "+key, "Content-Type":"application/json"});
    assert.deepEqual(JSON.parse(init.body), {handle:"Alice",publicKey});
    const {keys} = manageKeys(svc.db, {...owner, action:"list"});
    manageKeys(svc.db, {...owner, action:"revoke", id:keys[0].id});
    const revoked = await post();
    assert.equal(revoked.status, 401);
    assert.deepEqual(await revoked.json(), {error:"unregistered_key"});
    for (const bad of [() => Response.json({registered:"true"}), () => Response.json({registered:true,keys:["private"]}),
      () => new Response("private",{status:401}), () => { throw Error("offline"); }]) {
      reply = bad;
      const response = await post();
      assert.equal(response.status, 503);
      assert.deepEqual(await response.json(), {error:"keys_unavailable"});
    }
    const before = calls.length;
    delete process.env.OMA_ENROLLMENT_KEY;
    assert.equal((await post()).status, 503);
    process.env.OMA_ENROLLMENT_KEY = key;
    process.env.OMA_HETZNER_ORIGIN = "http://insecure.test";
    assert.equal((await post()).status, 503);
    assert.equal(calls.length, before);
    assert.equal(globalThis.legacyLookup.mock.callCount(), 0);
    delete process.env.OMA_HETZNER_ORIGIN;
    assert.equal((await post()).status, 200);
    assert.equal(globalThis.legacyLookup.mock.callCount(), 1);
    globalThis.legacyLookup.mock.resetCalls();
    process.env.OMA_HETZNER_ORIGIN = origin;
  }
});
