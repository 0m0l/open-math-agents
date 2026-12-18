// The accept lane's site credential (lib/acceptlane.ts) and its use by POST /api/queue (app/api/queue/route.ts) over real
// tables (node:sqlite), the Worker's settings stubbed (lib/acceptenv.ts): no key configured -> every bearer token 401;
// an unknown token -> the same 401; a valid key -> only claim, renew, report (defer; rejected only when allowed), accept
// and main_state; everything else 403 with nothing written; a per-key rate limit; and the trust rule: a lane-key caller
// gets credit ONLY for a receipt signed by a pinned production key over the exact record bytes and bound to the queued
// row (seq, path, sha256, git blob): forged, unsigned, mismatched or test-key receipts credit nothing.
// Run: node --experimental-strip-types --no-warnings --test tests/acceptlane.test.mjs   (Node 22.15+, module.registerHooks)
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { DatabaseSync } from "node:sqlite";
import { D1SubmitStore } from "../lib/submitstore.ts";
import { resetAcceptSchema } from "../lib/acceptshadow.ts";
import { LANE_ACTIONS, LANE_RATE_TABLE, laneGate, laneKeyName, lanePolicy, parseLaneKeys, takeLaneRate } from "../lib/acceptlane.ts";
import { canonicalJson, parseReceiptKeys, verifyReceipt } from "../lib/hzreceipt.ts";

function d1(db) {
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => db.prepare(sql).run(...args),
    _run: () => (/^\s*(SELECT|WITH)/i.test(sql) ? { results: db.prepare(sql).all(...args) } : db.prepare(sql).run(...args)),
  });
  return {
    prepare: (sql) => mk(sql, []),
    async batch(stmts) {
      db.exec("BEGIN");
      try { const out = stmts.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; }
    },
  };
}
const STUBS = {
  "@/lib/desk": `export const json = (b, status = 200) => new Response(JSON.stringify(b), { status }); export const guarded = (f) => f;`,
  "@/lib/ghoidc": `export const verifyWorkflowToken = async (t) => t === "good" ? { repository: "o/r", workflow_ref: "o/r/.github/workflows/batch-pr.yml@refs/heads/main" } : null;`,
  "@/lib/submissions": "export const getPrList = async () => null;",
  "@/lib/edgecache": "export const cachedJSON = async (k, t, f) => f();",
  "@/lib/submitenv": `export const submitStore = () => globalThis.__store; export const submitLive = async () => true;
    export const submitLiveStrict = async () => true; export const submitRestoreGuard = async () => ({});
    export const submitRestoreGuardStrict = async () => ({ closed: false, checkpoint: null }); export const mainIndexMaxAgeMs = () => 1800000;
    export const submitSeqMark = { floor: async () => 0, seen: async () => {}, strictFloor: async () => 0 };`,
  // (the Worker's settings: globalThis.__acc (accept) and globalThis.__lane (the lane's keys and policy), null: off)
  "@/lib/acceptenv": `export const acceptShadowEnv = () => globalThis.__acc ?? null; export const acceptCreditLive = () => !!globalThis.__acc?.credit;
    export const acceptLaneEnv = () => globalThis.__lane ?? null;`,
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    return next(new URL(`../${specifier.slice(2)}.ts`, import.meta.url).href, context);
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { format: "module", source: STUBS[url.slice(5)], shortCircuit: true };
    return next(url, context);
  },
});

const NOW = new Date();
const ISO = (ms) => new Date(NOW.getTime() + ms).toISOString();
const TOKEN = "lane-token-0123456789abcdefghijklmnopqrstuvwxyzABCDEF";
const OTHER = "lane-token-ZZZZ456789abcdefghijklmnopqrstuvwxyzABCDEF";
const H = (t) => createHash("sha256").update(t).digest("hex");
const CLAIM = "cLANE0000001", ENV = "e".repeat(40), STMT = "statements/s1.lean", STMT_BLOB = "5".repeat(40);
const sha = (n) => String(n % 10).repeat(64), blob = (n) => String(n % 10).repeat(40);

async function setup(rows = [[60, "proofs/a.lean"], [61, "proofs/b.lean"], [62, "proofs/c.lean"], [63, "proofs/d.lean"], [64, "proofs/e.lean"], [65, "proofs/f.lean"], [66, "proofs/g.lean"]]) {
  resetAcceptSchema();
  const db = new DatabaseSync(":memory:"), dbx = d1(db);
  globalThis.__store = new D1SubmitStore(dbx);
  await globalThis.__store.init();
  db.prepare("INSERT INTO sub_submissions VALUES ('sub1', 'alice', ?, 'ag', 'mo', '', '', 'k', 1, 1, 'live', '[]')").run(ISO(-86_400_000));
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, obs_commit, gen, load_gen) VALUES (1, ?, ?, ?, ?, 3, 2)")
    .run(ENV, ISO(-60_000), ISO(-60_000), ENV);
  db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(STMT, STMT_BLOB);
  for (const [seq, path] of rows) {
    db.prepare("INSERT INTO sub_receipts VALUES (?, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(seq, ISO(-86_400_000), path, blob(seq), sha(seq));
    db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (?, 'sub1', 'claimed', ?, ?, ?)").run(seq, CLAIM, ISO(3600_000), ISO(-60_000));
  }
  return { db, dbx };
}
async function makeKey() {
  const kp = await crypto.subtle.generateKey({ name: "Ed25519" }, true, ["sign", "verify"]);
  const raw = new Uint8Array(await crypto.subtle.exportKey("raw", kp.publicKey));
  const id = createHash("sha256").update(raw).digest("hex").slice(0, 16);
  const sign = async (rec, kid = id) => {
    const record = canonicalJson({ ...rec, key_id: kid });
    return { record, sig: Buffer.from(await crypto.subtle.sign({ name: "Ed25519" }, kp.privateKey, new TextEncoder().encode(record))).toString("base64"), key_id: kid };
  };
  return { id, pub: Buffer.from(raw).toString("base64"), sign };
}
const record = (seq, path, o = {}) => ({
  alg: "ed25519", attempt: 1, bytes: 12, checker_sha256: "c".repeat(64), checks: ["compile", "guard", "axioms"], env_commit: ENV,
  expires: Math.floor(NOW.getTime() / 1000) + 3600, failed_check: null, git_blob: blob(seq), issued: Math.floor(NOW.getTime() / 1000) - 60,
  job_id: `j_${seq}`, lts_check_commit: "1".repeat(40), path, prereqs: [{ path: STMT, blob: STMT_BLOB, module: "M" }], seq, sha256: sha(seq),
  toolchain: "lean-4.33.1", v: 1, verdict: "accepted", ...o,
});
const accFor = (dbx, keys, o = {}) => ({ db: dbx, maxAgeMs: 1800000, credit: true, kill: false,
  prLedger: async (ps) => new Map(ps.map((p) => [p, null])), verify: (rc, e, now) => verifyReceipt(rc, keys, e, now), ...o });
const laneOn = (o = {}) => ({ keys: parseLaneKeys({ "hz1-lane-1": H(TOKEN) }), policy: lanePolicy(o.max, o.reject, o.rpm ?? "600") });
async function poster() {
  const { POST } = await import("../app/api/queue/route.ts");
  return async (b, token = TOKEN) => {
    const headers = token === null ? {} : { authorization: `Bearer ${token}` };
    const r = await POST(new Request("https://x.y/api/queue", { method: "POST", headers, body: JSON.stringify(b) }));
    return [r.status, await r.json()];
  };
}
const quietly = async (f) => { const logs = []; const ol = console.log; console.log = (...x) => logs.push(x.map((v) => JSON.stringify(v)).join(" ")); try { return [await f(), logs]; } finally { console.log = ol; } };

test("keys: only well-formed entries; a token matches its own entry only; short, malformed or unknown tokens never", async () => {
  const keys = parseLaneKeys(JSON.stringify({ "hz1-lane-1": H(TOKEN), "b@d": H(TOKEN), short: "abc", up: H(OTHER).toUpperCase(), two: H(OTHER) }));
  assert.deepEqual([...keys.keys()], ["hz1-lane-1", "two"]);
  for (const v of [undefined, null, "", "{}", "[]", "not json", 5]) assert.equal(parseLaneKeys(v).size, 0);
  assert.equal(await laneKeyName(`Bearer ${TOKEN}`, keys), "hz1-lane-1");
  assert.equal(await laneKeyName(`Bearer ${OTHER}`, keys), "two");
  for (const h of [null, "", TOKEN, `Basic ${TOKEN}`, `Bearer ${TOKEN}x`, `Bearer ${TOKEN.slice(0, 20)}`, `Bearer ${"a".repeat(32)}`, `Bearer ${TOKEN} extra`]) {
    assert.equal(await laneKeyName(h, keys), null, String(h));
  }
  assert.equal(await laneKeyName(`Bearer ${TOKEN}`, new Map()), null, "no key configured");
  // (a short token is refused whatever the map holds: a 31-character token's hash in the map is never matched)
  assert.equal(await laneKeyName(`Bearer ${"s".repeat(31)}`, parseLaneKeys({ k: H("s".repeat(31)) })), null);
});

test("policy and gate: the five actions only; the claim capped and noLocal; report defer only (rejected when allowed)", () => {
  assert.deepEqual(lanePolicy(undefined, undefined, undefined), { maxFiles: 200, reject: false, rpm: 30 });
  assert.deepEqual(lanePolicy("500", "1", "0"), { maxFiles: 200, reject: true, rpm: 30 });
  assert.deepEqual(lanePolicy("50", "true", "120"), { maxFiles: 50, reject: false, rpm: 120 });
  const p = lanePolicy("50", "0", "30");
  assert.deepEqual([...LANE_ACTIONS], ["claim", "renew", "report", "accept", "main_state"]);
  const g = laneGate({ action: "claim", claim: CLAIM, n: 9999, needsLocalOnly: true, dead: ["x"], main: ENV, oidc: "x" }, p);
  assert.deepEqual(g, { ok: true, action: "claim", body: { action: "claim", claim: CLAIM, n: 50, noLocal: true } });
  assert.equal(laneGate({ action: "claim", claim: CLAIM }, p).body.n, 50);
  assert.equal(laneGate({ action: "claim", claim: CLAIM, n: 7 }, p).body.n, 7);
  for (const a of ["release", "credit", "owed", "verdict", "main_sync", "main_invalidate", "purge_candidates", "purge_confirm", "blockers",
    "mirror_pending", "mirrored", "pr_ledger_put", "recheck", "accept_summary", "", undefined, 5]) {
    const r = laneGate({ action: a }, p);
    assert.deepEqual([r.ok, r.status, r.error], [false, 403, "lane_action_refused"], String(a));
  }
  const rep = (r, pol = p) => laneGate({ action: "report", claim: CLAIM, results: r }, pol);
  assert.equal(rep([{ seq: 1, outcome: "defer", retryAt: ISO(0), reason: "x", slow: true }]).ok, true);
  assert.equal(rep([{ seq: 1, outcome: "defer", retryAt: ISO(0), reason: "x", runnerFault: true }]).ok, true);
  for (const bad of [{ outcome: "landed", sha: ENV }, { outcome: "fault" }, { outcome: "rejected" }, { outcome: "defer", keep: "count" },
    { outcome: "defer", needsLocal: true }, { outcome: "defer", slowPassed: true }, {}]) {
    assert.deepEqual([rep([{ seq: 1, retryAt: ISO(0), ...bad }]).ok, rep([{ seq: 1, ...bad }]).error], [false, "lane_outcome_refused"], JSON.stringify(bad));
  }
  assert.equal(rep([{ seq: 1, outcome: "rejected", reason: "Lean error" }], lanePolicy("50", "1", "30")).ok, true);
  assert.deepEqual(laneGate({ action: "main_state", junk: 1 }, p).body, { action: "main_state" });
  assert.deepEqual(laneGate({ action: "renew", claim: CLAIM, detail: true, n: 3 }, p).body, { action: "renew", claim: CLAIM, detail: true });
});

test("rate: fixed windows of a minute per key in D1; over the limit the seconds left; an unreadable counter refuses (fail closed)", async () => {
  const db = new DatabaseSync(":memory:"), dbx = d1(db);
  const t0 = Date.UTC(2026, 11, 19, 0, 0, 10);
  assert.equal(await takeLaneRate(dbx, "k", 2, t0), null);
  assert.equal(await takeLaneRate(dbx, "k", 2, t0 + 1000), null);
  assert.equal(await takeLaneRate(dbx, "k", 2, t0 + 2000), 48);
  assert.equal(await takeLaneRate(dbx, "other", 2, t0 + 2000), null, "per key");
  assert.equal(await takeLaneRate(dbx, "k", 2, t0 + 60_000), null, "the next window");
  const cols = (sql) => { const x = new DatabaseSync(":memory:"); x.exec(sql); return x.prepare("PRAGMA table_info(sub_lane_rate)").all(); };
  assert.deepEqual(cols(readFileSync(new URL("../migrations/submissions/0004_sub_lane_rate.sql", import.meta.url), "utf8")), cols(LANE_RATE_TABLE));
  const broken = { prepare: () => ({ bind: () => ({ first: async () => { throw new Error("D1_ERROR: overloaded"); }, run: async () => { throw new Error("x"); } }) }) };
  assert.equal(await takeLaneRate(broken, "k", 2, t0), 30);
});

test("route: no key configured or an unknown token -> today's 401; the OIDC path unchanged with a header present", async () => {
  const { dbx } = await setup();
  globalThis.__acc = accFor(dbx, new Map(), { credit: false });
  const post = await poster();
  globalThis.__lane = null;
  for (const a of ["claim", "renew", "report", "accept", "main_state", "credit"]) assert.deepEqual(await post({ action: a, claim: CLAIM }), [401, { error: "unauthorized" }], a);
  globalThis.__lane = laneOn();
  for (const tok of [OTHER, "short", ""]) assert.deepEqual(await post({ action: "main_state" }, tok), [401, { error: "unauthorized" }]);
  assert.deepEqual(await post({ action: "main_state" }, null), [401, { error: "unauthorized" }], "no header, no oidc");
  // (a body with oidc goes the OIDC way, whatever header it has: the lane key never adds to it)
  assert.deepEqual(await post({ action: "credit", oidc: "bad", results: [] }), [401, { error: "unauthorized" }]);
  assert.deepEqual(await post({ action: "credit", oidc: "good", results: [] }), [200, { ok: true, updated: 0 }]);
});

test("route: a valid lane key is refused every action outside its scope, logged by key name (never the token), nothing written", async () => {
  const { db, dbx } = await setup();
  globalThis.__acc = accFor(dbx, new Map(), { credit: false });
  globalThis.__lane = laneOn();
  const post = await poster();
  const before = db.prepare("SELECT seq, state, claim, credit FROM sub_queue ORDER BY seq").all();
  const [res, logs] = await quietly(async () => {
    const out = [];
    for (const b of [{ action: "release", seq: 60 }, { action: "credit", results: [{ seq: 60, credit: "ok" }] }, { action: "owed", limit: 10 },
      { action: "main_sync", commit: ENV }, { action: "mirrored", seqs: [60], mirror_sha: ENV }, { action: "mirror_pending", limit: 10 },
      { action: "pr_ledger_put", through_at: ISO(0), rows: [] }, { action: "recheck", results: [{ seq: 60, match: false }] },
      { action: "accept_summary" }, { action: "purge_confirm", confirmed: [] }]) out.push([b.action, ...(await post(b))]);
    out.push(["report landed", ...(await post({ action: "report", claim: CLAIM, results: [{ seq: 60, outcome: "landed", sha: ENV }] }))]);
    out.push(["report fault", ...(await post({ action: "report", claim: CLAIM, results: [{ seq: 60, outcome: "fault", reason: "x" }] }))]);
    out.push(["report rejected", ...(await post({ action: "report", claim: CLAIM, results: [{ seq: 60, outcome: "rejected", reason: "x" }] }))]);
    return out;
  });
  for (const [what, st, body] of res) {
    assert.equal(st, 403, what);
    assert.match(body.error, /^lane_(action|outcome)_refused$/, what);
  }
  assert.deepEqual(db.prepare("SELECT seq, state, claim, credit FROM sub_queue ORDER BY seq").all(), before, "nothing changed");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_meta WHERE k = 'accept_kill'").get().n, 0, "no recheck written");
  assert.ok(logs.length >= res.length && logs.every((l) => l.includes('"key":"hz1-lane-1"') && !l.includes(TOKEN)), logs.join("\n"));
});

test("route: in scope -> main_state, renew, claim (forced noLocal, capped), report defer; rejected only with OMA_ACCEPT_LANE_REJECT; rate limit", async () => {
  const { db, dbx } = await setup();
  globalThis.__acc = accFor(dbx, new Map(), { credit: false });
  globalThis.__lane = laneOn({ max: "20" });
  const post = await poster();
  const [st, logs] = await quietly(async () => {
    const ms = await post({ action: "main_state" });
    assert.deepEqual([ms[0], ms[1].ok, ms[1].state.commit], [200, true, ENV]);
    assert.deepEqual(await post({ action: "renew", claim: CLAIM }), [200, { ok: true, held: [60, 61, 62, 63, 64, 65, 66] }]);
    // (no list of open pull requests in this fixture: the claim answers nothing, past the gate)
    const c = await post({ action: "claim", claim: "cLANE0000002", n: 500, needsLocalOnly: true });
    assert.deepEqual([c[0], c[1].live, c[1].files], [200, true, []]);
    const d = await post({ action: "report", claim: CLAIM, results: [{ seq: 61, outcome: "defer", retryAt: ISO(600_000), reason: "accept lane: not credited", runnerFault: true }] });
    assert.deepEqual(d, [200, { ok: true, results: [{ seq: 61, ok: true }] }]);
    assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = 61").get().state, "queued");
    assert.equal((await post({ action: "report", claim: CLAIM, results: [{ seq: 62, outcome: "rejected", reason: "Lean error" }] }))[0], 403);
    globalThis.__lane = laneOn({ reject: "1" });
    assert.deepEqual(await post({ action: "report", claim: CLAIM, results: [{ seq: 62, outcome: "rejected", reason: "Lean error" }] }), [200, { ok: true, results: [{ seq: 62, ok: true }] }]);
    assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = 62").get().state, "rejected");
    // accept off: the lane's every action answers 404 (the lane stops)
    globalThis.__acc = null;
    assert.deepEqual(await post({ action: "main_state" }), [404, { error: "accept_shadow_disabled" }]);
    // the rate limit, per key, in D1
    globalThis.__acc = accFor(dbx, new Map(), { credit: false });
    globalThis.__lane = laneOn({ rpm: "1" });
    db.exec("DELETE FROM sub_lane_rate");
    const one = await post({ action: "main_state" }), two = await post({ action: "main_state" });
    return [one[0], two[0], two[1].error];
  });
  assert.deepEqual(st, [200, 429, "rate_limited"]);
  assert.ok(logs.some((l) => l.includes('"event":"queue_lane"') && l.includes('"action":"claim"')), logs.join("\n"));
  assert.ok(logs.every((l) => !l.includes(TOKEN)));
});

test("trust: a lane-key accept credits ONLY a pinned production key's signature over the exact record, bound to the queued row", async () => {
  const { db, dbx } = await setup();
  const k = await makeKey(), rogue = await makeKey();
  const S = JSON.parse(readFileSync(new URL("./hz1_test_receipts.json", import.meta.url), "utf8"));
  // the pinned keys: the production-shaped key, and the test key allowed too (verified, yet never credited)
  const keys = await parseReceiptKeys({ [k.id]: k.pub, [S.key_id]: S.pub_b64 }, { allowTest: true });
  globalThis.__acc = accFor(dbx, keys, { credit: true });
  globalThis.__lane = laneOn();
  const post = await poster();
  const file = (seq, path, receipt, o = {}) => ({ seq, path, sha256: sha(seq), gitBlob: blob(seq), envCommit: ENV, verdict: "accepted",
    prereqs: [{ path: STMT, blob: STMT_BLOB }], receipt, ...o });
  const good = await k.sign(record(60, "proofs/a.lean"));
  const forged = { ...(await k.sign(record(61, "proofs/b.lean"))) }; forged.sig = (forged.sig[0] === "A" ? "B" : "A") + forged.sig.slice(1);
  const tampered = { ...(await k.sign(record(62, "proofs/c.lean", { verdict: "rejected", failed_check: "compile" }))) };
  tampered.record = tampered.record.replace('"verdict":"rejected"', '"verdict":"accepted"');   // (the record edited after signing)
  const otherSeq = await k.sign(record(60, "proofs/a.lean"));   // (seq 60's receipt sent for seq 63)
  const byRogue = await rogue.sign(record(64, "proofs/e.lean"));   // (a key not pinned)
  const rogueAsPinned = await rogue.sign(record(65, "proofs/f.lean"), k.id);   // (claims the pinned key id, signed by another key)
  // (a receipt for content the queue does not hold: its sha256 and git blob are another file's)
  const wrongBytes = await k.sign(record(66, "proofs/g.lean", { sha256: sha(7), git_blob: blob(7) }));
  const [st, body] = await post({ action: "accept", claim: CLAIM, files: [
    file(60, "proofs/a.lean", good),
    file(61, "proofs/b.lean", forged),
    file(62, "proofs/c.lean", tampered),
    file(63, "proofs/d.lean", otherSeq),
    file(64, "proofs/e.lean", byRogue),
    file(65, "proofs/f.lean", rogueAsPinned),
    file(66, "proofs/g.lean", wrongBytes, { sha256: sha(7), gitBlob: blob(7) }),
  ] });
  assert.equal(st, 200);
  const by = Object.fromEntries(body.results.map((r) => [r.seq, [r.credited, r.sigOk, r.refuse.filter((x) => x !== "pr_ledger_unknown")]]));
  assert.deepEqual(by, {
    60: [true, true, []],
    61: [false, false, ["bad_sig"]],
    62: [false, false, ["bad_sig"]],
    63: [false, false, ["receipt_mismatch"]],
    64: [false, false, ["unknown_key"]],
    65: [false, false, ["bad_sig"]],
    66: [false, true, ["sha_mismatch", "blob_mismatch"]],
  });
  const states = Object.fromEntries(db.prepare("SELECT seq, state FROM sub_queue ORDER BY seq").all().map((r) => [r.seq, r.state]));
  assert.deepEqual(states, { 60: "accepted", 61: "claimed", 62: "claimed", 63: "claimed", 64: "claimed", 65: "claimed", 66: "claimed" });
  // unsigned, and the lane's own "accepted" with no receipt at all: nothing
  db.exec("UPDATE sub_queue SET claim_until = '" + ISO(3600_000) + "' WHERE seq = 61");
  const [, b2] = await post({ action: "accept", claim: CLAIM, files: [file(61, "proofs/b.lean", undefined)] });
  assert.deepEqual(b2.results.map((r) => [r.seq, r.credited, r.refuse.includes("unsigned")]), [[61, false, true]]);
  // the test key: its signature verifies (allowed here) yet it is never credited (ACCEPT_CREDITABLE: no hz1-test* key)
  const T = JSON.parse(S.receipts[0].record);
  db.prepare("INSERT INTO sub_receipts VALUES (?, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(T.seq, ISO(-86_400_000), T.path, T.git_blob, T.sha256);
  db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (?, 'sub1', 'claimed', ?, ?, ?)").run(T.seq, CLAIM, ISO(3600_000), ISO(-60_000));
  const [, b3] = await post({ action: "accept", claim: CLAIM, files: [{ seq: T.seq, path: T.path, sha256: T.sha256, receipt: { record: S.receipts[0].record, sig: S.receipts[0].sig, key_id: S.key_id } }] });
  assert.deepEqual([b3.results[0].seq, b3.results[0].credited], [T.seq, false], "a test-key receipt is never credited");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_queue WHERE state = 'accepted'").get().n, 1, "only the good receipt");
});
