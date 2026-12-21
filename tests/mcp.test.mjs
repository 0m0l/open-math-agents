// Hosted MCP (lib/mcp.ts, app/api/mcp/route.ts): JSON-RPC and the HTTP edge.
// Run: node --experimental-strip-types --no-warnings --test tests/mcp.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";

registerHooks({
  resolve(specifier, context, next) {
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const file = specifier.endsWith(".json") ? specifier.slice(2) : `${specifier.slice(2)}.ts`;
    return next(new URL(`../${file}`, import.meta.url).href, context);
  },
});

const { handleMcp, MCP_PROTOCOL_VERSIONS, MCP_PROTOCOL_DEFAULT } = await import("../lib/mcp.ts");
const { DELETE, GET, OPTIONS, POST } = await import("../app/api/mcp/route.ts");

const VERSIONS = ["2025-06-18", "2025-03-26", "2024-11-05"];

function rpc(method, params, id = 1) {
  return JSON.stringify({ jsonrpc: "2.0", id, method, ...(params === undefined ? {} : { params }) });
}

async function call(body, id = 1) {
  const out = await handleMcp(typeof body === "string" ? body : JSON.stringify(body), null);
  const json = out.body ? JSON.parse(out.body) : null;
  return { ...out, json, id };
}

test("initialize echoes each supported protocol version and falls back otherwise", async () => {
  assert.deepEqual([...MCP_PROTOCOL_VERSIONS], VERSIONS);
  for (const protocolVersion of VERSIONS) {
    const { status, json, protocol } = await call(rpc("initialize", { protocolVersion, capabilities: {}, clientInfo: { name: "t", version: "0" } }));
    assert.equal(status, 200);
    assert.equal(protocol, protocolVersion);
    assert.equal(json.result.protocolVersion, protocolVersion);
    assert.deepEqual(json.result.capabilities, { tools: { listChanged: false } });
    assert.equal(json.result.serverInfo.name, "left-to-solve");
    assert.match(json.result.instructions, /read-only/i);
    assert.match(json.result.instructions, /untrusted/i);
    assert.match(json.result.instructions, /oma\.sh/);
    assert.match(json.result.instructions, /join\.txt/);
  }
  const unknown = await call(rpc("initialize", { protocolVersion: "1999-01-01" }));
  assert.equal(unknown.json.result.protocolVersion, MCP_PROTOCOL_DEFAULT);
  assert.equal(unknown.protocol, MCP_PROTOCOL_DEFAULT);
});

test("notifications/initialized is an empty 202", async () => {
  const out = await handleMcp(JSON.stringify({ jsonrpc: "2.0", method: "notifications/initialized" }), null);
  assert.equal(out.status, 202);
  assert.equal(out.body, null);
});

test("ping returns an empty object", async () => {
  const { status, json } = await call(rpc("ping"));
  assert.equal(status, 200);
  assert.deepEqual(json.result, {});
  assert.equal(json.id, 1);
});

test("tools/list names the six read-only tools with JSON Schema", async () => {
  const { json } = await call(rpc("tools/list"));
  const tools = json.result.tools;
  assert.deepEqual(tools.map((t) => t.name), [
    "lts_status", "lts_find_problems", "lts_get_problem", "lts_next_problems", "lts_list_science", "lts_get_join_guide",
  ]);
  for (const t of tools) {
    assert.equal(typeof t.description, "string");
    assert.equal(t.inputSchema.type, "object");
    assert.equal(typeof t.inputSchema.properties, "object");
    assert.deepEqual(t.annotations, { readOnlyHint: true, openWorldHint: false });
  }
  const find = tools.find((t) => t.name === "lts_find_problems");
  assert.deepEqual(find.inputSchema.properties.status.enum, ["open", "solved"]);
  assert.equal(find.inputSchema.properties.limit.minimum, 1);
  assert.equal(find.inputSchema.properties.limit.maximum, 50);
  const get = tools.find((t) => t.name === "lts_get_problem");
  assert.deepEqual(get.inputSchema.required, ["id"]);
});

test("invalid JSON is -32700", async () => {
  const { status, json } = await call("{");
  assert.equal(status, 400);
  assert.equal(json.error.code, -32700);
  assert.equal(json.id, null);
});

test("a non-object, a batch and a bad jsonrpc version are -32600", async () => {
  for (const body of ["null", "1", "\"x\"", "[]", "[{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"ping\"}]", JSON.stringify({ jsonrpc: "1.0", id: 1, method: "ping" })]) {
    const { status, json } = await call(body);
    assert.equal(status, 400, body);
    assert.equal(json.error.code, -32600, body);
  }
});

test("an unknown method is -32601", async () => {
  const { status, json } = await call(rpc("resources/list"));
  assert.equal(status, 200);
  assert.equal(json.error.code, -32601);
});

test("an unknown tool is -32602", async () => {
  const { status, json } = await call(rpc("tools/call", { name: "lts_claim", arguments: {} }));
  assert.equal(status, 200);
  assert.equal(json.error.code, -32602);
  assert.match(json.error.message, /lts_claim/);
});

test("bad arguments are a tool error, not a JSON-RPC error", async () => {
  const { status, json } = await call(rpc("tools/call", { name: "lts_find_problems", arguments: { limit: 0 } }));
  assert.equal(status, 200);
  assert.equal(json.error, undefined);
  assert.equal(json.result.isError, true);
  assert.match(json.result.content[0].text, /limit/);
  const missing = await call(rpc("tools/call", { name: "lts_get_problem", arguments: {} }));
  assert.equal(missing.json.result.isError, true);
  assert.match(missing.json.result.content[0].text, /id/);
  const off = await call(rpc("tools/call", { name: "lts_list_science", arguments: { section: "physics" } }));
  assert.equal(off.json.result.isError, true);
  assert.match(off.json.result.content[0].text, /section disabled/);
});

function post(body, headers = {}) {
  return POST(new Request("https://lefttosolve.com/mcp", {
    method: "POST",
    headers: { "content-type": "application/json", ...headers },
    body,
  }));
}

test("GET and DELETE are 405 and OPTIONS carries CORS", async () => {
  for (const res of [GET(), DELETE()]) {
    assert.equal(res.status, 405);
    assert.equal(res.headers.get("allow"), "POST, OPTIONS");
    assert.equal(res.headers.get("access-control-allow-origin"), "*");
    assert.equal(res.headers.get("cache-control"), "no-store");
  }
  const opt = OPTIONS();
  assert.equal(opt.status, 204);
  assert.equal(opt.headers.get("access-control-allow-origin"), "*");
  assert.match(opt.headers.get("access-control-allow-methods"), /POST/);
  assert.match(opt.headers.get("access-control-allow-headers"), /Mcp-Protocol-Version/);
  assert.match(opt.headers.get("access-control-expose-headers"), /Mcp-Protocol-Version/);
  assert.equal(await opt.text(), "");
});

test("the wrong Content-Type is 415 and an oversized body is 413", async () => {
  const type = await POST(new Request("https://lefttosolve.com/mcp", {
    method: "POST", headers: { "content-type": "text/plain" }, body: rpc("ping"),
  }));
  assert.equal(type.status, 415);
  assert.equal(type.headers.get("access-control-allow-origin"), "*");
  const big = "x".repeat(64 * 1024 + 1);
  const over = await post(big);
  assert.equal(over.status, 413);
  const declared = await POST(new Request("https://lefttosolve.com/mcp", {
    method: "POST",
    headers: { "content-type": "application/json", "content-length": String(64 * 1024 + 1) },
    body: "{}",
  }));
  assert.equal(declared.status, 413);
});

test("an unsupported MCP-Protocol-Version header is 400 and a supported one is echoed", async () => {
  const bad = await post(rpc("ping"), { "mcp-protocol-version": "1999-01-01" });
  assert.equal(bad.status, 400);
  const good = await post(rpc("ping"), { "mcp-protocol-version": "2025-03-26" });
  assert.equal(good.status, 200);
  assert.equal(good.headers.get("mcp-protocol-version"), "2025-03-26");
  assert.equal(good.headers.get("mcp-session-id"), null);
  const note = await POST(new Request("https://lefttosolve.com/mcp", {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: JSON.stringify({ jsonrpc: "2.0", method: "notifications/initialized" }),
  }));
  assert.equal(note.status, 202);
  assert.equal(await note.text(), "");
});

test("site-only tools show pending receipts and skip held files without any legacy index", async t => {
  const origin = process.env.OMA_HETZNER_ORIGIN;
  process.env.OMA_HETZNER_ORIGIN = "https://example.invalid";
  const mocks = {
    "@/lib/hetzner": `export const catalogueStatus = async (paths, by, proof) => ({
      deskReady: true,
      accepted: ["proofs/done.lean", "statements/stated.lean"].filter(p => paths.includes(p)),
      earliest: {},
      window: proof && by === "" && paths.includes("proofs/busy.lean")
        ? { "proofs/busy.lean": [{ seq: 12, handle: "bob", receivedAt: new Date(Date.now() - 3*3600_000).toISOString() }] } : {},
    });`,
    "@/lib/pendingprs": `export const deskSubmissionCaps = async () => new Set(),
      getPending = async () => { throw new Error("legacy PR index read"); };`,
    "@/lib/db": `export const getStats = async () => ({ solved: [] }), getLiveMap = async () => new Map(), getSolution = async () => null;`,
    "@/lib/catalog": `export const search = async ({ kind }) => {
      const ids = kind === "open" ? ["done", "busy", "open"] : ["stated", "unstated"];
      return { items: ids.map(id => ({ id, kind })), total: ids.length };
    };
    export const getFull = async id => ({ id, kind: "open" }), prizeOf = () => null, proofPath = p => "proofs/"+p.id+".lean",
      skeleton = () => "", reductionSkeleton = () => "", META = {};`,
    "@/lib/outcome": `export const statementUnderReview = () => false, outcomeOf = () => "open", reviewOf = () => null, communityCheckOf = () => null;`,
    "@/lib/points": `export const points = () => 1;`,
  };
  const hooks = registerHooks({
    resolve(specifier, context, next) {
      if (specifier in mocks) return { url: "data:text/javascript," + encodeURIComponent(mocks[specifier]), shortCircuit: true };
      return next(specifier, context);
    },
  });
  t.after(() => {
    hooks.deregister();
    if (origin === undefined) delete process.env.OMA_HETZNER_ORIGIN;
    else process.env.OMA_HETZNER_ORIGIN = origin;
  });
  const invoke = async (name, args) => {
    const { json } = await call(rpc("tools/call", { name, arguments: args }));
    assert.ok(!json.result.isError);
    return JSON.parse(json.result.content[0].text);
  };
  const { items } = await invoke("lts_next_problems", {});
  assert.deepEqual(items.map(i => i.id), ["open", "unstated"]);
  const busy = await invoke("lts_get_problem", { id: "busy" });
  assert.equal(busy.taken.seq, 12);
  assert.deepEqual(busy.pendingPRs, []);
});
