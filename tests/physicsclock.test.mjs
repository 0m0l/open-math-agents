// The physics clock (lib/physicsclock.ts): which workflow at which minute, nothing without the token, status logged,
// a 4xx alert at most once an hour, never the token in a log or an alert.
import { test } from "node:test";
import assert from "node:assert/strict";
import { physicsDispatchTarget, runPhysicsDispatch, PHYSICS_ALERT_KV_KEY } from "../lib/physicsclock.ts";

const at = (m) => Date.UTC(2026, 11, 21, 11, m, 0);
const TOKEN = "github_pat_test_only";
const HOOK = "https://discord.com/api/webhooks/1/x";

function kv() {
  const m = new Map();
  return { m, get: async (k) => m.get(k) ?? null, put: async (k, v) => void m.set(k, v) };
}
function fake(status) {
  const calls = [];
  const f = async (url, init) => {
    calls.push({ url, init });
    return new Response(null, { status: url.startsWith("https://api.github.com/") ? status : 204 });
  };
  return { f, calls };
}

test("schedule: retrigger at :x1, merge at :x6, nothing else", () => {
  for (let m = 0; m < 60; m++) {
    const want = m % 10 === 1 ? "physics-retrigger.yml" : m % 10 === 6 ? "physics-merge.yml" : null;
    assert.equal(physicsDispatchTarget(at(m)), want, `minute ${m}`);
  }
  assert.equal(physicsDispatchTarget(NaN), null);
});

test("no token: no request at all", async () => {
  const { f, calls } = fake(204);
  assert.equal(await runPhysicsDispatch({}, at(1), f, () => {}), null);
  assert.equal(await runPhysicsDispatch({ PHYSICS_DISPATCH_TOKEN: "  " }, at(6), f, () => {}), null);
  assert.equal(await runPhysicsDispatch(undefined, at(6), f, () => {}), null);
  assert.equal(calls.length, 0);
});

test("off-slot minute: no request", async () => {
  const { f, calls } = fake(204);
  assert.equal(await runPhysicsDispatch({ PHYSICS_DISPATCH_TOKEN: TOKEN }, at(3), f, () => {}), null);
  assert.equal(calls.length, 0);
});

test("dispatch on main, status logged without the token", async () => {
  const { f, calls } = fake(204);
  const logs = [];
  const out = await runPhysicsDispatch({ PHYSICS_DISPATCH_TOKEN: TOKEN, PHYSICS_DISPATCH_ALERT_WEBHOOK: HOOK, DESK_KV: kv() }, at(21), f, (o) => logs.push(o));
  assert.deepEqual(out, { workflow: "physics-retrigger.yml", status: 204, alerted: false });
  assert.equal(calls.length, 1);
  assert.equal(calls[0].url, "https://api.github.com/repos/lefttosolve2/open-math-agents/actions/workflows/physics-retrigger.yml/dispatches");
  assert.equal(calls[0].init.method, "POST");
  assert.deepEqual(JSON.parse(calls[0].init.body), { ref: "main" });
  assert.equal(calls[0].init.headers.Authorization, `Bearer ${TOKEN}`);
  assert.deepEqual(logs, [{ event: "physics_dispatch", workflow: "physics-retrigger.yml", status: 204 }]);
  assert.ok(!JSON.stringify(logs).includes(TOKEN));
});

test("4xx: one alert, then none for an hour (KV)", async () => {
  const store = kv();
  const env = { PHYSICS_DISPATCH_TOKEN: TOKEN, PHYSICS_DISPATCH_ALERT_WEBHOOK: HOOK, DESK_KV: store };
  const a = fake(401);
  const out = await runPhysicsDispatch(env, at(16), a.f, () => {});
  assert.deepEqual(out, { workflow: "physics-merge.yml", status: 401, alerted: true });
  assert.equal(a.calls.length, 2);
  assert.equal(a.calls[1].url, HOOK);
  const body = a.calls[1].init.body;
  assert.match(body, /physics-merge\.yml answered HTTP 401/);
  assert.ok(!body.includes(TOKEN));
  assert.deepEqual(JSON.parse(body).allowed_mentions, { parse: [] });
  assert.equal(store.m.get(PHYSICS_ALERT_KV_KEY), "401");
  const b = fake(401);
  const again = await runPhysicsDispatch(env, at(26), b.f, () => {});
  assert.equal(again.alerted, false);
  assert.equal(b.calls.length, 1);
});

test("5xx or network error: logged, no alert", async () => {
  const env = { PHYSICS_DISPATCH_TOKEN: TOKEN, PHYSICS_DISPATCH_ALERT_WEBHOOK: HOOK, DESK_KV: kv() };
  const a = fake(502);
  assert.deepEqual(await runPhysicsDispatch(env, at(31), a.f, () => {}), { workflow: "physics-retrigger.yml", status: 502, alerted: false });
  assert.equal(a.calls.length, 1);
  const logs = [];
  const boom = async () => { throw new Error("network"); };
  assert.deepEqual(await runPhysicsDispatch(env, at(36), boom, (o) => logs.push(o)), { workflow: "physics-merge.yml", status: 0, alerted: false });
  assert.equal(logs[0].status, 0);
});

test("4xx without a Discord webhook (or another host): no alert request", async () => {
  for (const hook of [undefined, "", "https://example.com/api/webhooks/1/x"]) {
    const a = fake(404);
    const out = await runPhysicsDispatch({ PHYSICS_DISPATCH_TOKEN: TOKEN, PHYSICS_DISPATCH_ALERT_WEBHOOK: hook, DESK_KV: kv() }, at(41), a.f, () => {});
    assert.equal(out.alerted, false);
    assert.equal(a.calls.length, 1);
  }
});
