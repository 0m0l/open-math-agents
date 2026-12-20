// The shared hold at /api/verdict (app/api/verdict/route.ts killHold; the live-reserve review of 0f1a254, Codex P1,
// finding C; the owner's decision, 20 Dec 2026): while the kill switch is set (OMA_ACCEPT_KILL, or the D1 row sub_meta
// 'accept_kill' a re-check mismatch or tools/site_batch.sh --recheck-lost writes) a landed receipt's credit, a pull
// request's credit and a maintainer's replay reach no award writer (verdict2, verdict3, registerReduction, logEvent) and
// are answered 503 accept_killed, which every caller keeps to send again; with the row cleared the same credit is
// awarded (a hold, never a loss); without the binding nothing changes.
// Run: node --experimental-strip-types --no-warnings --test tests/verdict-kill.test.mjs   (Node 22.15+, module.registerHooks)
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";

const stubs = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = {}; export function waitUntil(p) { p.catch(() => {}); }",
  "@/lib/site": 'export const REPO = "o/r", SITE = "https://example.test";',
  "@/data/utility.json": "export default {};",
  "@/lib/desk": `export const json = (b, status = 200) => Response.json(b, { status });
    export const guarded = (f) => async (r) => { try { return await f(r); } catch { return json({ error: "desk_unavailable" }, 503); } };`,
  "@/lib/catalog": "export const getProblem = (id) => globalThis.fixture.problems[id];",
  "@/lib/stepinfo": "export const reductionFile = async () => ({ ok: true });",
  // (the award writers: every call recorded; none may run while the hold is set)
  "@/lib/db": `export const deskOnline = true;
    const write = async (fn, a) => { globalThis.fixture.writes.push(fn); return { ok: true }; };
    export const verdict2 = (a) => write("verdict2", a), registerReduction = (a) => write("register_reduction", a);
    export const logEvent = (kind, problem, handle, detail) => write("log", { kind, problem, handle, detail });
    export const getStepsStrict = async () => [];`,
  "@/lib/team": `export const creditCandidates = async () => [];
    export const verdict3 = async (a) => { globalThis.fixture.writes.push("verdict3"); return { ok: true }; };`,
  "@/lib/deskoffline": "export const dbDown = () => false;",
  "@/lib/mergedtrust": "export const mergedSourceTrust = () => null;",
  "@/lib/mergedsource": `export const claimedSource = async (b) => (typeof b.source === "string" ? { source: b.source, blob: null } : null);
    export const mergedSource = async (url, claimed) => (claimed ? { ok: true, src: claimed.source, from: "payload" } : { ok: false, status: 503 });`,
  "@/lib/ghoidc": `export const verifyWorkflowToken = async (t) => (t === "good"
    ? { repository: "o/r", workflow_ref: "o/r/.github/workflows/batch-pr.yml@refs/heads/main" } : null);`,
  "@/lib/submitenv": "export const submitStore = () => ({ receiptForCredit: async (n) => globalThis.fixture.receipts[n] ?? null, acceptedReceipt: async () => null });",
  "@/lib/submitcore": `export const receiptAsPr = (r, site, status) => ({ merged: true, base: "main", handle: r.handle, body: "", mergeSha: r.landedSha,
    url: site + "/r/" + r.seq, openedAt: null, files: [{ filename: r.path, status }] });`,
  // (lib/acceptenv.ts acceptHoldsEnv: the submissions binding and the two switches; globalThis.__hold, null: no binding)
  "@/lib/acceptenv": `export const acceptHoldsEnv = () => globalThis.__hold ?? null; export const acceptShadowEnv = () => null;`,
};
registerHooks({
  resolve(s, c, next) {
    if (s in stubs) return { url: "stub:" + s, format: "module", shortCircuit: true };
    if (s.startsWith("@/")) return next(new URL("../" + s.slice(2) + ".ts", import.meta.url).href, c);
    return next(s, c);
  },
  load(u, c, next) { return u.startsWith("stub:") ? { format: "module", source: stubs[u.slice(5)], shortCircuit: true } : next(u, c); },
});
const { POST } = await import("../app/api/verdict/route.ts");

function d1(db) {
  const mk = (sql, args) => ({ bind: (...a) => mk(sql, a), first: async () => db.prepare(sql).get(...args) ?? null, run: async () => db.prepare(sql).run(...args) });
  return { prepare: (sql) => mk(sql, []) };
}
const SRC = "theorem OMA.proof : True := trivial\n", SHA = "a".repeat(40);
function setup() {
  const db = new DatabaseSync(":memory:");
  db.exec("CREATE TABLE sub_meta (k TEXT PRIMARY KEY, v TEXT NOT NULL) WITHOUT ROWID");
  globalThis.fixture = {
    problems: { A: { id: "A", kind: "open", difficulty: 5 } }, writes: [],
    receipts: { 9: { seq: 9, state: "landed", landedSha: SHA, handle: "bob", path: "proofs/A.lean", content: SRC, gitBlob: null, landedAt: "2026-12-20T00:00:00Z" } },
  };
  globalThis.__hold = { db: d1(db), credit: false, kill: false };
  return db;
}
const kill = (db) => db.prepare("INSERT INTO sub_meta (k, v) VALUES ('accept_kill', ?)").run(JSON.stringify({ at: "2026-12-20T09:00:00Z", why: "recheck mismatch", run: null, seqs: [71] }));
const prCredit = { oidc: "good", pr: 1, merged: true, base: "main", handle: "alice", body: "Agent: a\nModel: m", mergeSha: SHA,
  url: "https://github.com/o/r/pull/1", files: [{ filename: "proofs/A.lean", status: "added" }], source: SRC };
const receiptCredit = { oidc: "good", receipt: 9, mergeSha: SHA, status: "added" };
async function send(body, headers = {}) {
  const r = await POST(new Request("https://example.test/api/verdict", { method: "POST", headers, body: JSON.stringify(body) }));
  return { status: r.status, retryAfter: r.headers.get("retry-after"), body: await r.json() };
}

test("kill row clear: a pull request's and a landed receipt's credit reach the award writer, as before", async () => {
  setup();
  assert.deepEqual((await send(prCredit)).body, { ok: true });
  assert.deepEqual((await send(receiptCredit)).body, { ok: true });
  assert.deepEqual(globalThis.fixture.writes, ["verdict2", "verdict2"]);
  // (no submissions binding: no row can be set, nothing held)
  globalThis.__hold = null;
  assert.equal((await send(prCredit)).status, 200);
});

test("kill row set: the landed receipt's credit, the pull request's credit and a maintainer's replay are held (503 accept_killed), nothing written; awarded once the row is removed", async () => {
  const db = setup();
  kill(db);
  for (const [label, body] of [["pr", prCredit], ["receipt", receiptCredit], ["statement", { ...prCredit, files: [{ filename: "statements/A.lean", status: "added" }] }],
    ["shorter", { ...prCredit, files: [{ filename: "proofs/A.lean", status: "modified" }] }]]) {
    const r = await send(body);
    assert.equal(r.status, 503, label);
    assert.equal(r.body.error, "accept_killed", label);
    assert.equal(JSON.parse(r.body.kill).why, "recheck mismatch", label);
    assert.equal(r.retryAfter, "900", label);
  }
  // (a maintainer's replay, OMA_VERDICT_SECRET)
  process.env.OMA_VERDICT_SECRET = "s3cret";
  try {
    const r = await send({ problem: "A", handle: "carol", pr: "https://github.com/o/r/pull/2", verdict: "accepted" }, { "x-oma-secret": "s3cret" });
    assert.deepEqual([r.status, r.body.error], [503, "accept_killed"]);
  } finally { delete process.env.OMA_VERDICT_SECRET; }
  assert.deepEqual(globalThis.fixture.writes, [], "no award writer reached while the kill row is set");
  // (the refusals that are final stay final: an anonymous call is still refused, not held)
  assert.equal((await send({ ...prCredit, oidc: undefined })).status, 403);
  // a hold, never a loss: the operator removes the row, the same credits are sent again and awarded
  db.prepare("DELETE FROM sub_meta WHERE k = 'accept_kill'").run();
  assert.deepEqual((await send(prCredit)).body, { ok: true });
  assert.deepEqual((await send(receiptCredit)).body, { ok: true });
  assert.deepEqual(globalThis.fixture.writes, ["verdict2", "verdict2"]);
});

test("the kill switch by the Worker's setting (OMA_ACCEPT_KILL) and a kill row that cannot be read hold too (fail closed)", async () => {
  setup();
  globalThis.__hold = { ...globalThis.__hold, kill: true };
  assert.deepEqual([(await send(prCredit)).status, (await send(receiptCredit)).body.kill], [503, "OMA_ACCEPT_KILL"]);
  globalThis.__hold = { db: { prepare: () => { throw new Error("D1 down"); } }, credit: false, kill: false };
  const r = await send(prCredit);
  assert.deepEqual([r.status, r.body.error, r.body.kill], [503, "accept_killed", "unreadable"]);
  assert.deepEqual(globalThis.fixture.writes, []);
});

test("accept_killed is retryable for every caller of /api/verdict (never in their lists of final refusals)", () => {
  const read = (p) => readFileSync(new URL("../" + p, import.meta.url), "utf8");
  const credit = read("tools/credit.sh"), batch = read("tools/credit_batch.py"), site = read("tools/site_batch.sh");
  assert.match(credit, /final_errors:/);
  assert.match(batch, /FINAL = frozenset/);
  assert.match(site, /credit refused for good/);
  for (const [name, src] of [["tools/credit.sh", credit], ["tools/credit_batch.py", batch], ["tools/site_batch.sh", site]]) {
    assert.doesNotMatch(src, /accept_killed[^\n]*(final|refused for good)|(final|FINAL)[^\n]*accept_killed/, name);
  }
  // (credit_batch.py: a final refusal needs a status under 500; the hold answers 503)
  assert.match(batch, /status < 500 and status not in/);
});
