// The accept lane's site credential (lib/acceptlane.ts) and its use by POST /api/queue (app/api/queue/route.ts) over real
// tables (node:sqlite), the Worker's settings stubbed (lib/acceptenv.ts): no key configured -> every bearer token 401;
// an unknown token -> the same 401; a valid key -> only claim, renew, report, accept and main_state, by mode (shadow: a
// small claim, give-backs released at once, no rejection; live: give-backs delayed, signed rejections; off: renew and
// report only), with its own claim ids; everything else 403 with nothing written; a per-key rate limit that never rolls
// back; and the trust rule: a lane-key caller
// gets credit ONLY for a receipt signed by a pinned production key over the exact record bytes and bound to the queued
// row (seq, path, sha256, git blob): forged, unsigned, mismatched or test-key receipts credit nothing.
// Run: node --experimental-strip-types --no-warnings --test tests/acceptlane.test.mjs   (Node 22.15+, module.registerHooks)
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { createHash } from "node:crypto";
import { readFileSync, readdirSync } from "node:fs";
import { DatabaseSync } from "node:sqlite";
import { D1SubmitStore } from "../lib/submitstore.ts";
import { PR_LEDGER_FROM_ALTER, PR_LEDGER_SCHEMA, resetAcceptSchema, resetAcceptUnmirrored } from "../lib/acceptshadow.ts";
import { LANE_ACTIONS, LANE_RATE_TABLE, LANE_SKIP_TABLE, laneGate, laneKeyName, laneMode, lanePolicy, laneRejections, parseLaneKeys, takeLaneRate } from "../lib/acceptlane.ts";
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
  // (as lib/ghoidc.ts and tests/acceptroute.test.mjs: a token's workflow taken only when the caller's allowed list names
  // it. "good": the lanes' batch-pr.yml; "ingest": the PR ingester's pr-ingest.yml, for pr_ledger_put only)
  "@/lib/ghoidc": `export const PR_INGEST_FILE = "pr-ingest.yml";
    export const verifyWorkflowToken = async (t, allowed = ["verdict.yml", "backlog.yml", "batch-pr.yml"]) => {
      const w = { good: "batch-pr.yml", ingest: "pr-ingest.yml" }[t];
      return w && allowed.includes(w) ? { repository: "o/r", workflow_ref: "o/r/.github/workflows/" + w + "@refs/heads/main" } : null;
    };`,
  // (globalThis.__prList: a list of open pull requests for the claim, null: none, nothing claimed)
  "@/lib/submissions": "export const getPrList = async () => globalThis.__prList ?? null;",
  "@/lib/edgecache": "export const cachedJSON = async (k, t, f) => f();",
  "@/lib/submitenv": `export const submitStore = () => globalThis.__store; export const submitLive = async () => true;
    export const submitLiveStrict = async () => true; export const submitRestoreGuard = async () => ({});
    export const submitRestoreGuardStrict = async () => ({ closed: false, checkpoint: null }); export const mainIndexMaxAgeMs = () => 1800000;
    export const submitSeqMark = { floor: async () => 0, seen: async () => {}, strictFloor: async () => 0 };`,
  // (the Worker's settings: globalThis.__acc (accept) and globalThis.__lane (the lane's keys and policy), null: off;
  // acceptHoldsEnv, as lib/acceptenv.ts: the binding and the two switches whatever OMA_ACCEPT_SHADOW says, from __acc)
  "@/lib/acceptenv": `export const acceptShadowEnv = () => globalThis.__acc ?? null; export const acceptCreditLive = () => !!globalThis.__acc?.credit;
    export const acceptHoldsEnv = () => globalThis.__acc ? { db: globalThis.__acc.db, credit: !!globalThis.__acc.credit, kill: !!globalThis.__acc.kill } : null;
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
const CLAIM = "c20261218120000hzl0a1b2c3d", ENV = "e".repeat(40), STMT = "statements/s1.lean", STMT_BLOB = "5".repeat(40);
const sha = (n) => String(n % 10).repeat(64), blob = (n) => String(n % 10).repeat(40);

async function setup(rows = [[60, "proofs/a.lean"], [61, "proofs/b.lean"], [62, "proofs/c.lean"], [63, "proofs/d.lean"], [64, "proofs/e.lean"], [65, "proofs/f.lean"], [66, "proofs/g.lean"]], pre = null) {
  resetAcceptSchema(); resetAcceptUnmirrored();
  const db = new DatabaseSync(":memory:"), dbx = d1(db);
  if (pre) pre(db);   // (a D1 as an earlier migration left it, before the Worker's schema runs)
  globalThis.__store = new D1SubmitStore(dbx);
  await globalThis.__store.init();
  db.prepare("INSERT INTO sub_submissions VALUES ('sub1', 'alice', ?, 'ag', 'mo', '', '', 'k', 1, 1, 'live', '[]')").run(ISO(-86_400_000));
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, obs_commit, gen, load_gen) VALUES (1, ?, ?, ?, ?, 3, 2)")
    .run(ENV, ISO(-60_000), ISO(-60_000), ENV);
  db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(STMT, STMT_BLOB);
  // (the index commit in main_sync_hist with its facts, as a sync's publish records it: no land stop, nothing flagged;
  // the site's own admission of a lane's files, lib/acceptadmit.ts, reads them)
  db.prepare("INSERT INTO main_sync_hist (commit_sha, first_at, last_at, land_stop, rules, flagged) VALUES (?, ?, ?, 0, ?, '[]')")
    .run(ENV, ISO(-60_000), ISO(-60_000), `tools/lint.py=${"6".repeat(40)};tools/large_proofs.txt=${"7".repeat(40)}`);
  for (const [seq, path] of rows) {
    db.prepare("INSERT INTO sub_receipts VALUES (?, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(seq, ISO(-86_400_000), path, blob(seq), sha(seq));
    db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (?, 'sub1', 'claimed', ?, ?, ?)").run(seq, CLAIM, ISO(3600_000), ISO(-60_000));
  }
  // the PR ledger (pr_ledger_c9_rows, pr_ledger_c9_head: the queue's pr_ledger_put), seeded and fresh, no open pull request:
  // known for every receipt here, as tests/acceptshadow.test.mjs setup
  for (const q of PR_LEDGER_SCHEMA) db.exec(q);
  // (a head the migrations made (0017 is a no-op since contract 12): its from_at column, as the Worker's first use adds it)
  if (!db.prepare("SELECT 1 FROM pragma_table_info('pr_ledger_c9_head') WHERE name = 'from_at'").get()) db.exec(PR_LEDGER_FROM_ALTER);
  db.prepare("INSERT INTO pr_ledger_c9_head (k, gen, next_part, gen_parts, gen_seed, gen_base, done_gen, seeded, through_at, updated_at, from_at) VALUES (1, 1, NULL, 1, 1, 0, 1, 1, ?, ?, '2000-01-01T00:00:00.000Z')").run(ISO(0), ISO(0));
  // (a head seeded by contract 12: its c12_gen = done_gen, as a contract-12 seed's final chunk leaves it (round 3,
  // lib/acceptshadow.ts ledgerSeededC12); added when the head came from the migrations, as the Worker's first use adds it)
  if (!db.prepare("SELECT 1 FROM pragma_table_info('pr_ledger_c9_head') WHERE name = 'c12_gen'").get()) db.exec("ALTER TABLE pr_ledger_c9_head ADD COLUMN c12_gen INTEGER");
  db.exec("UPDATE pr_ledger_c9_head SET c12_gen = done_gen");
  // (shadow-accept r3: the credit at acceptance is armed only once sub_meta 'accept_credit_on' is ACCEPT_CREDIT_ARM_MS old)
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('accept_credit_on', ?)").run(ISO(-86_400_000));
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
  verify: (rc, e, now) => verifyReceipt(rc, keys, e, now), ...o });
const laneOn = (o = {}) => ({ keys: parseLaneKeys({ "hz1-lane-1": H(TOKEN) }), policy: lanePolicy(o.max, o.reject, o.rpm ?? "600", o.shadow), db: null });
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

test("policy and gate: the five actions only, lane claim ids only; the claim capped by mode and noLocal; report by mode", () => {
  assert.deepEqual(lanePolicy(undefined, undefined, undefined), { maxFiles: 200, shadowFiles: 20, reject: true, rpm: 30 });
  assert.deepEqual(lanePolicy("500", "1", "0", "99"), { maxFiles: 200, shadowFiles: 50, reject: true, rpm: 30 });
  assert.deepEqual(lanePolicy("50", "0", "120", "5"), { maxFiles: 50, shadowFiles: 5, reject: false, rpm: 120 });
  assert.deepEqual([laneMode(null), laneMode({ credit: false }), laneMode({ credit: true })], ["off", "shadow", "live"]);
  const p = lanePolicy("50", "", "30", "8"), now = NOW.getTime();
  const G = (b, mode = "live", killed = false) => laneGate(b, p, mode, killed, now);
  assert.deepEqual([...LANE_ACTIONS], ["claim", "renew", "report", "accept", "main_state"]);
  const g = G({ action: "claim", claim: CLAIM, n: 9999, needsLocalOnly: true, dead: ["x"], main: ENV, oidc: "x" });
  assert.deepEqual(g, { ok: true, action: "claim", body: { action: "claim", claim: CLAIM, n: 50, noLocal: true } });
  // newPaths: true or 1 passed on as true; anything else dropped (the claim as before)
  for (const v of [true, 1]) assert.deepEqual(G({ action: "claim", claim: CLAIM, n: 5, newPaths: v }).body, { action: "claim", claim: CLAIM, n: 5, noLocal: true, newPaths: true });
  for (const v of [false, 0, "1", "true", null, {}]) assert.equal("newPaths" in G({ action: "claim", claim: CLAIM, n: 5, newPaths: v }).body, false, String(v));
  assert.equal(G({ action: "claim", claim: CLAIM }).body.n, 50);
  assert.equal(G({ action: "claim", claim: CLAIM, n: 7 }).body.n, 7);
  assert.equal(G({ action: "claim", claim: CLAIM, n: 200 }, "shadow").body.n, 8, "shadow: a sample");
  // (a GitHub lane's claim id, or anything not c<14 digits>hzl<hex>: never, so no replay of another lane's claim)
  for (const c of ["c20261218120000123456789", "cLANE0000001", "c2026121812000hzl0a1b2c3d", "c20261218120000hzlXYZ12345", undefined, 5]) {
    for (const a of ["claim", "renew", "report", "accept"]) {
      const r = G({ action: a, claim: c, results: [], files: [] });
      assert.deepEqual([r.ok, r.status, r.error], [false, 403, "lane_claim_refused"], `${a} ${c}`);
    }
  }
  for (const a of ["release", "credit", "owed", "verdict", "main_sync", "main_invalidate", "purge_candidates", "purge_confirm", "blockers",
    "mirror_pending", "mirrored", "mirror_requeue", "pr_ledger_put", "recheck", "accept_summary", "", undefined, 5]) {
    const r = G({ action: a, claim: CLAIM });
    assert.deepEqual([r.ok, r.status, r.error], [false, 403, "lane_action_refused"], String(a));
  }
  const rep = (r, mode = "live", killed = false, pol = p) => laneGate({ action: "report", claim: CLAIM, results: r }, pol, mode, killed, now);
  const ok = (x) => x.ok, err = (x) => x.ok ? "ok" : x.why;
  // live: delayed give-backs (marks allowed), never immediate, never past 6 h; signed rejections unless switched off or killed
  assert.equal(ok(rep([{ seq: 1, outcome: "defer", retryAt: ISO(900_000), reason: "x", slow: true }])), true);
  assert.equal(ok(rep([{ seq: 1, outcome: "defer", retryAt: ISO(900_000), reason: "x", runnerFault: true }])), true);
  assert.equal(err(rep([{ seq: 1, outcome: "defer", retryAt: ISO(0), reason: "x" }])), "live: immediate release");
  assert.equal(err(rep([{ seq: 1, outcome: "defer", retryAt: ISO(7 * 3600_000), reason: "x" }])), "defer past 6 h");
  assert.equal(err(rep([{ seq: 1, outcome: "defer", reason: "x" }])), "defer without retryAt");
  assert.equal(ok(rep([{ seq: 1, outcome: "rejected", reason: "Lean error" }])), true);
  assert.equal(ok(rep([{ seq: 1, outcome: "rejected", reason: "x" }], "live", true)), false, "killed");
  assert.equal(ok(rep([{ seq: 1, outcome: "rejected", reason: "x" }], "live", false, lanePolicy("50", "0", "30"))), false, "OMA_ACCEPT_LANE_REJECT 0");
  // shadow and off: released at once only, no marks, no rejection (the sample is given back as it was)
  for (const m of ["shadow", "off"]) {
    assert.equal(ok(rep([{ seq: 1, outcome: "defer", retryAt: ISO(0), reason: "x" }], m)), true, m);
    assert.equal(err(rep([{ seq: 1, outcome: "defer", retryAt: ISO(900_000), reason: "x" }], m)), "shadow: defer with a delay (give back at once)", m);
    assert.equal(err(rep([{ seq: 1, outcome: "defer", retryAt: ISO(0), reason: "x", slow: true }], m)), "shadow: slow or runnerFault", m);
    assert.equal(ok(rep([{ seq: 1, outcome: "rejected", reason: "x" }], m)), false, m);
  }
  for (const bad of [{ outcome: "landed", sha: ENV }, { outcome: "fault" }, { outcome: "defer", keep: "count" },
    { outcome: "defer", needsLocal: true }, { outcome: "defer", slowPassed: true }, {}]) {
    assert.deepEqual([rep([{ seq: 1, retryAt: ISO(900_000), ...bad }]).ok, rep([{ seq: 1, ...bad }]).error], [false, "lane_outcome_refused"], JSON.stringify(bad));
  }
  // laneSkip: released at once in any mode (the one immediate release live takes); never with a delay
  assert.equal(ok(rep([{ seq: 1, outcome: "defer", retryAt: ISO(0), reason: "x", laneSkip: true }])), true);
  assert.equal(ok(rep([{ seq: 1, outcome: "defer", retryAt: ISO(0), reason: "x", laneSkip: true }], "shadow")), true);
  assert.equal(err(rep([{ seq: 1, outcome: "defer", retryAt: ISO(900_000), reason: "x", laneSkip: true }])), "laneSkip: released at once only");
  assert.equal(err(rep([{ seq: 1, outcome: "defer", retryAt: ISO(0), reason: "x", laneSkip: "yes" }])), "laneSkip: released at once only");
  // killed: claim, main_state and accept 503 (the lane stops); renew and report open for the give-back
  for (const a of ["claim", "accept", "main_state"]) for (const m of ["live", "shadow"]) {
    const r = G({ action: a, claim: CLAIM, files: [] }, m, true);
    assert.deepEqual([r.ok, r.status, r.error], [false, 503, "accept_killed"], `${a} ${m}`);
  }
  assert.equal(G({ action: "renew", claim: CLAIM }, "live", true).ok, true);
  assert.equal(rep([{ seq: 1, outcome: "defer", retryAt: ISO(900_000), reason: "x" }], "live", true).ok, true);
  // off: renew and report only
  assert.equal(G({ action: "renew", claim: CLAIM }, "off").ok, true);
  for (const a of ["claim", "accept", "main_state"]) assert.deepEqual([G({ action: a, claim: CLAIM }, "off").status, G({ action: a, claim: CLAIM }, "off").error], [404, "accept_shadow_disabled"], a);
  assert.deepEqual(G({ action: "main_state", junk: 1 }).body, { action: "main_state" });
  assert.deepEqual(G({ action: "renew", claim: CLAIM, detail: true, n: 3 }).body, { action: "renew", claim: CLAIM, detail: true });
});

test("rate: fixed windows of a minute per key in D1; over the limit the seconds left; an unreadable counter refuses (fail closed)", async () => {
  const db = new DatabaseSync(":memory:"), dbx = d1(db);
  const t0 = Date.UTC(2026, 11, 19, 0, 0, 10);
  assert.equal(await takeLaneRate(dbx, "k", 2, t0), null);
  assert.equal(await takeLaneRate(dbx, "k", 2, t0 + 1000), null);
  assert.equal(await takeLaneRate(dbx, "k", 2, t0 + 2000), 48);
  assert.equal(await takeLaneRate(dbx, "other", 2, t0 + 2000), null, "per key");
  assert.equal(await takeLaneRate(dbx, "k", 2, t0 + 60_000), null, "the next window");
  assert.equal(await takeLaneRate(dbx, "k", 2, t0 + 61_000), null);
  // (a request with an earlier clock, another isolate's: counted in the current window, never rolling it back)
  assert.equal(await takeLaneRate(dbx, "k", 2, t0 + 5_000), 60, "no roll-back: the current window is full");
  assert.equal(db.prepare("SELECT w FROM sub_lane_rate WHERE k = 'lane:k'").get().w, t0 - 10_000 + 60_000);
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
      { action: "main_sync", commit: ENV }, { action: "mirrored", seqs: [60], mirror_sha: ENV }, { action: "mirror_requeue", seqs: [60], reason: "already_proved:test" }, { action: "mirror_pending", limit: 10 },
      { action: "pr_ledger_put", through_at: ISO(0), rows: [] }, { action: "recheck", results: [{ seq: 60, match: false }] },
      { action: "accept_summary" }, { action: "purge_confirm", confirmed: [] }]) out.push([b.action, ...(await post(b))]);
    out.push(["report landed", ...(await post({ action: "report", claim: CLAIM, results: [{ seq: 60, outcome: "landed", sha: ENV }] }))]);
    out.push(["report fault", ...(await post({ action: "report", claim: CLAIM, results: [{ seq: 60, outcome: "fault", reason: "x" }] }))]);
    out.push(["report rejected", ...(await post({ action: "report", claim: CLAIM, results: [{ seq: 60, outcome: "rejected", reason: "x" }] }))]);
    out.push(["report delayed (shadow)", ...(await post({ action: "report", claim: CLAIM, results: [{ seq: 60, outcome: "defer", retryAt: ISO(900_000), reason: "x" }] }))]);
    // (a GitHub lane's claim id: no replay, no report on it)
    out.push(["claim replay", ...(await post({ action: "claim", claim: "c20261218120000123456789", n: 5 }))]);
    out.push(["renew other", ...(await post({ action: "renew", claim: "c20261218120000123456789" }))]);
    return out;
  });
  for (const [what, st, body] of res) {
    assert.equal(st, 403, what);
    assert.match(body.error, /^lane_(action|outcome|claim)_refused$/, what);
  }
  assert.deepEqual(db.prepare("SELECT seq, state, claim, credit FROM sub_queue ORDER BY seq").all(), before, "nothing changed");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_meta WHERE k = 'accept_kill'").get().n, 0, "no recheck written");
  assert.ok(logs.length >= res.length && logs.every((l) => l.includes('"key":"hz1-lane-1"') && !l.includes(TOKEN)), logs.join("\n"));
});

test("route: in scope by mode -> main_state (acceptMode), renew, claim (noLocal, capped), report; off: renew and report only; rate limit", async () => {
  const { db, dbx } = await setup();
  globalThis.__acc = accFor(dbx, new Map(), { credit: false });
  globalThis.__lane = laneOn({ max: "20" });
  const post = await poster();
  const [st, logs] = await quietly(async () => {
    const ms = await post({ action: "main_state" });
    assert.deepEqual([ms[0], ms[1].ok, ms[1].state.commit, ms[1].acceptMode], [200, true, ENV, "shadow"]);
    assert.deepEqual(await post({ action: "renew", claim: CLAIM }), [200, { ok: true, held: [60, 61, 62, 63, 64, 65, 66] }]);
    // (no list of open pull requests in this fixture: the claim answers nothing, past the gate)
    const c = await post({ action: "claim", claim: "c20261218120001hzl0a1b2c3e", n: 500, needsLocalOnly: true });
    assert.deepEqual([c[0], c[1].live, c[1].files], [200, true, []]);
    // shadow: released at once (claimable now, attempt given back, no second-try mark); a delay or a rejection refused
    const d = await post({ action: "report", claim: CLAIM, results: [{ seq: 61, outcome: "defer", retryAt: ISO(0), reason: "accept lane: shadow sample" }] });
    assert.deepEqual(d, [200, { ok: true, results: [{ seq: 61, ok: true }] }]);
    assert.deepEqual({ ...db.prepare("SELECT state, retry_at <= ? AS now FROM sub_queue WHERE seq = 61").get(ISO(1000)) }, { state: "queued", now: 1 });
    assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_slow").get().n, 0);
    assert.equal((await post({ action: "report", claim: CLAIM, results: [{ seq: 62, outcome: "defer", retryAt: ISO(900_000), reason: "x" }] }))[0], 403);
    assert.equal((await post({ action: "report", claim: CLAIM, results: [{ seq: 62, outcome: "rejected", reason: "Lean error" }] }))[0], 403);
    // live: a delayed give-back with its mark, a signed rejection reported; an immediate release refused
    globalThis.__acc = accFor(dbx, new Map(), { credit: true });
    assert.equal((await post({ action: "main_state" }))[1].acceptMode, "live");
    assert.equal((await post({ action: "report", claim: CLAIM, results: [{ seq: 63, outcome: "defer", retryAt: ISO(0), reason: "x" }] }))[0], 403);
    assert.deepEqual(await post({ action: "report", claim: CLAIM, results: [{ seq: 63, outcome: "defer", retryAt: ISO(900_000), reason: "accept lane: x", runnerFault: true }] }),
      [200, { ok: true, results: [{ seq: 63, ok: true }] }]);
    // (no receipt: the site takes no rejection on the lane's word, test "rejections" below: a defer)
    assert.deepEqual(await post({ action: "report", claim: CLAIM, results: [{ seq: 62, outcome: "rejected", reason: "Lean error" }] }), [200, { ok: true, results: [{ seq: 62, ok: true }] }]);
    assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = 62").get().state, "queued");
    globalThis.__lane = laneOn({ reject: "0" });
    assert.equal((await post({ action: "report", claim: CLAIM, results: [{ seq: 64, outcome: "rejected", reason: "x" }] }))[0], 403, "OMA_ACCEPT_LANE_REJECT 0");
    globalThis.__acc = accFor(dbx, new Map(), { credit: true, kill: true });
    assert.equal((await post({ action: "report", claim: CLAIM, results: [{ seq: 64, outcome: "rejected", reason: "x" }] }))[0], 403, "killed");
    // accept turned off mid-claim: main_state, claim and accept 404 (the lane stops), but renew and report still give back
    globalThis.__acc = null;
    globalThis.__lane = { ...laneOn(), db: dbx };
    assert.deepEqual(await post({ action: "main_state" }), [404, { error: "accept_shadow_disabled" }]);
    assert.equal((await post({ action: "accept", claim: CLAIM, files: [] }))[0], 404);
    assert.equal((await post({ action: "renew", claim: CLAIM }))[0], 200);
    assert.deepEqual(await post({ action: "report", claim: CLAIM, results: [{ seq: 65, outcome: "defer", retryAt: ISO(0), reason: "accept lane: stopped" }] }),
      [200, { ok: true, results: [{ seq: 65, ok: true }] }]);
    assert.equal(db.prepare("SELECT state FROM sub_queue WHERE seq = 65").get().state, "queued");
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
  // (admit "ok" sent by the lane is ignored since r7: the site admits each file itself (lib/acceptadmit.ts), and every
  // file here passes its checks; this test is about the receipt's signature. One sent without admit is checked below)
  const file = (seq, path, receipt, o = {}) => ({ seq, path, sha256: sha(seq), gitBlob: blob(seq), envCommit: ENV, verdict: "accepted",
    prereqs: [{ path: STMT, blob: STMT_BLOB }], admit: "ok", receipt, ...o });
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
  // (a receipt refused here is also not admitted by the site: no signed env_commit to judge, admit:receipt_refused; and
  // since r8 env_commit_unknown too: no envOnMain from the site, the accept pinned to the admission's commit)
  assert.ok(body.results.every((r) => r.sigOk || (r.refuse.includes("not_admitted") && r.refuse.includes("admit:receipt_refused") && r.refuse.includes("env_commit_unknown"))));
  const by = Object.fromEntries(body.results.map((r) => [r.seq, [r.credited, r.sigOk,
    r.refuse.filter((x) => !["pr_ledger_unknown", "not_admitted", "admit:receipt_refused", ...(r.sigOk ? [] : ["env_commit_unknown"])].includes(x))]]));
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
  // a good signature without the lane's landing-rules attestation (no admit): r6 refused it not_admitted; since r7 the
  // site's own admission decides (lib/acceptadmit.ts, tests/acceptadmit.test.mjs), and admits it
  const good62 = await k.sign(record(62, "proofs/c.lean"));
  const [, bA] = await post({ action: "accept", claim: CLAIM, files: [file(62, "proofs/c.lean", good62, { admit: undefined })] });
  assert.deepEqual(bA.results.map((r) => [r.seq, r.credited, r.sigOk, r.refuse.filter((x) => x !== "pr_ledger_unknown")]), [[62, true, true, []]]);
  // the test key: its signature verifies (allowed here) yet it is never credited (ACCEPT_CREDITABLE: no hz1-test* key)
  const T = JSON.parse(S.receipts[0].record);
  db.prepare("INSERT INTO sub_receipts VALUES (?, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(T.seq, ISO(-86_400_000), T.path, T.git_blob, T.sha256);
  db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (?, 'sub1', 'claimed', ?, ?, ?)").run(T.seq, CLAIM, ISO(3600_000), ISO(-60_000));
  const [, b3] = await post({ action: "accept", claim: CLAIM, files: [{ seq: T.seq, path: T.path, sha256: T.sha256, receipt: { record: S.receipts[0].record, sig: S.receipts[0].sig, key_id: S.key_id } }] });
  assert.deepEqual([b3.results[0].seq, b3.results[0].credited], [T.seq, false], "a test-key receipt is never credited");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_queue WHERE state = 'accepted'").get().n, 2, "only the good receipts (60, 62)");
});

test("rejections (live): the site verifies the hz1 signature itself; unsigned, forged or mismatched -> a defer, never a rejection", async () => {
  const { db, dbx } = await setup();
  const k = await makeKey(), rogue = await makeKey();
  const keys = await parseReceiptKeys({ [k.id]: k.pub });
  globalThis.__acc = accFor(dbx, keys, { credit: true });
  globalThis.__lane = laneOn();
  const post = await poster();
  const rej = (seq, path, o = {}) => k.sign(record(seq, path, { verdict: "rejected", failed_check: "compile", checker_sha256: null, ...o }));
  const forged = await rej(62, "proofs/c.lean"); forged.sig = (forged.sig[0] === "A" ? "B" : "A") + forged.sig.slice(1);
  const row = (seq, receipt) => ({ seq, outcome: "rejected", reason: "checking server: Lean error", ...(receipt ? { receipt } : {}) });
  const [res, logs] = await quietly(async () => post({ action: "report", claim: CLAIM, results: [
    row(60, await rej(60, "proofs/a.lean")),   // signed, its own receipt: rejected
    row(61),                                    // unsigned
    row(62, forged),                            // forged signature
    row(63, await rej(60, "proofs/a.lean")),    // another receipt's
    row(64, await k.sign(record(64, "proofs/e.lean"))),   // an accept, sent as a rejection
    row(65, await rogue.sign(record(65, "proofs/f.lean", { verdict: "rejected" }))),   // a key not pinned
    row(66, await rej(66, "proofs/g.lean", { git_blob: blob(7) })),   // another content's blob
  ] }));
  assert.equal(res[0], 200, JSON.stringify(res));
  const q = Object.fromEntries(db.prepare("SELECT seq, state, reason, retry_at FROM sub_queue ORDER BY seq").all().map((r) => [r.seq, r]));
  assert.equal(q[60].state, "rejected");
  assert.match(q[60].reason, /Lean error/);
  const why = { 61: "unsigned", 62: "bad_sig", 63: "receipt_mismatch", 64: "verdict_mismatch", 65: "unknown_key", 66: "blob_mismatch" };
  for (const [seq, w] of Object.entries(why)) {
    assert.equal(q[seq].state, "queued", seq);
    assert.equal(q[seq].reason, `accept lane: rejection receipt refused at the site (${w})`, seq);
    assert.ok(Date.parse(q[seq].retry_at) > NOW.getTime() + 800_000, seq);
  }
  assert.ok(logs.some((l) => l.includes("queue_lane_rejection_refused")), logs.join("\n"));
  // a test key (even one the accept allows) never ends a receipt; a receipt the claim does not hold neither
  const fake = (key_id) => async (rc, e) => ({ ok: true, record: { key_id, verdict: "rejected", git_blob: blob(e.seq), seq: e.seq } });
  const one = (seq) => [{ seq, outcome: "rejected", reason: "x", receipt: {} }];
  db.prepare("UPDATE sub_queue SET state = 'claimed', claim = ? WHERE seq = 61").run(CLAIM);
  assert.equal((await laneRejections(dbx, fake("hz1-test-1"), CLAIM, one(61), NOW)).refused.test_key, 1);
  assert.equal((await laneRejections(dbx, fake(k.id), "c20261218120000hzl00000000", one(61), NOW)).refused.not_held, 1);
  assert.deepEqual((await laneRejections(dbx, fake(k.id), CLAIM, one(61), NOW)).results, [{ seq: 61, outcome: "rejected", reason: "x" }], "the receipt not passed on");
  // hz1's own seq (prod 19 Dec): a signed rejection carrying hz1's counter, made for this claim's batch, still ends the
  // receipt; one made for another claim's batch is a defer (receipt_mismatch)
  db.prepare("UPDATE sub_queue SET state = 'claimed', claim = ?, reason = NULL, retry_at = NULL WHERE seq IN (63, 66)").run(CLAIM);
  const own = await laneRejections(dbx, (rc, e, now) => verifyReceipt(rc, keys, e, now), CLAIM, [
    row(63, await rej(1714, "proofs/d.lean", { sha256: sha(63), git_blob: blob(63), client_batch_id: `${CLAIM}-p1` })),
    row(66, await rej(1715, "proofs/g.lean", { sha256: sha(66), git_blob: blob(66), client_batch_id: "c20261218120000hzl00000000-p1" })),
  ], NOW);
  assert.deepEqual(own.results.map((r) => [r.seq, r.outcome]), [[63, "rejected"], [66, "defer"]], JSON.stringify(own));
  assert.deepEqual(own.refused, { receipt_mismatch: 1 });
  // shadow: no rejection at all (the gate)
  globalThis.__acc = accFor(dbx, keys, { credit: false });
  assert.equal((await post({ action: "report", claim: CLAIM, results: [row(61, await rej(61, "proofs/b.lean"))] }))[0], 403);
});

test("kill switch in D1 (a re-check mismatch): the lane's claim, main_state and accept 503; renew and report still give back", async () => {
  const { db, dbx } = await setup();
  globalThis.__acc = accFor(dbx, new Map(), { credit: true });
  globalThis.__lane = laneOn();
  const post = await poster();
  db.prepare("INSERT INTO sub_meta (k, v) VALUES ('accept_kill', '{\"seq\":1}')").run();
  for (const b of [{ action: "main_state" }, { action: "claim", claim: "c20261218120001hzl0a1b2c3e", n: 5 }, { action: "accept", claim: CLAIM, files: [] }]) {
    assert.deepEqual(await post(b), [503, { error: "accept_killed" }], b.action);
  }
  assert.equal((await post({ action: "renew", claim: CLAIM }))[0], 200);
  assert.deepEqual(await post({ action: "report", claim: CLAIM, results: [{ seq: 60, outcome: "defer", retryAt: ISO(900_000), reason: "accept lane: stopped" }] }),
    [200, { ok: true, results: [{ seq: 60, ok: true }] }]);
  assert.equal((await post({ action: "report", claim: CLAIM, results: [{ seq: 61, outcome: "rejected", reason: "x" }] }))[0], 403, "no rejection while killed");
});

test("skip mark: a laneSkip give-back marks the held receipt; lane claims leave its submission out and never exceed n", async () => {
  const { db, dbx } = await setup();
  globalThis.__acc = accFor(dbx, new Map(), { credit: true });
  globalThis.__lane = laneOn();
  const post = await poster();
  const [r1] = await quietly(() => post({ action: "report", claim: CLAIM, results: [
    { seq: 60, outcome: "defer", retryAt: ISO(0), reason: "accept lane: checked 3 times", laneSkip: true },
    { seq: 99, outcome: "defer", retryAt: ISO(0), reason: "x", laneSkip: true }] }));   // (99: not held: never marked)
  assert.equal(r1[0], 200);
  assert.deepEqual(db.prepare("SELECT seq, mode, claim FROM sub_lane_skip2").all().map((r) => [r.seq, r.mode, r.claim]), [[60, "live", CLAIM]]);
  assert.deepEqual({ ...db.prepare("SELECT state, retry_at <= ? AS now FROM sub_queue WHERE seq = 60").get(ISO(1000)) }, { state: "queued", now: 1 }, "released at once, live");
  assert.equal((await post({ action: "report", claim: CLAIM, results: [{ seq: 61, outcome: "defer", retryAt: ISO(900_000), reason: "x", laneSkip: true }] }))[0], 403);
  // (the migrations in order, 0007 then 0008, give the table the Worker creates; 0007's own table is gone)
  const mig = (f) => readFileSync(new URL(`../migrations/submissions/${f}`, import.meta.url), "utf8");
  const cols = (...sql) => { const x = new DatabaseSync(":memory:"); for (const q of sql) x.exec(q);
    return [x.prepare("PRAGMA table_info(sub_lane_skip2)").all(), x.prepare("SELECT name FROM sqlite_master WHERE name = 'sub_lane_skip'").all().length]; };
  assert.deepEqual(cols(mig("0007_sub_lane_skip.sql"), mig("0008_sub_lane_skip2.sql")), [cols(LANE_SKIP_TABLE)[0], 0]);
  // the store's claim: three submissions queued; subA marked (one of its receipts), subB three files, subC one file
  db.exec("DELETE FROM sub_queue; DELETE FROM sub_lane_skip2");
  for (const s of ["subA", "subB", "subC"]) db.prepare("INSERT INTO sub_submissions VALUES (?, ?, ?, 'ag', 'mo', '', '', 'k', 1, 1, 'live', '[]')").run(s, "h" + s, ISO(-86_400_000));
  const add = (seq, sub, path) => {
    db.prepare("INSERT OR REPLACE INTO sub_receipts VALUES (?, ?, ?, ?, ?, ?, ?, 'd', 'p', 'h')").run(seq, ISO(-80_000_000 + seq), "h" + sub, path, blob(seq), sha(seq), sub);
    db.prepare("INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (?, ?, 'queued', ?)").run(seq, sub, ISO(-60_000));
    db.prepare("INSERT OR IGNORE INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, 1, 'x')").run(sha(seq), blob(seq));
  };
  add(201, "subA", "proofs/x1.lean"); add(202, "subA", "proofs/x2.lean");
  add(203, "subB", "proofs/y1.lean"); add(204, "subB", "proofs/y2.lean"); add(205, "subB", "proofs/y3.lean");
  add(206, "subC", "proofs/z1.lean");
  db.prepare("INSERT INTO sub_lane_skip2 (seq, mode, at, claim) VALUES (202, 'live', ?, ?)").run(ISO(0), CLAIM);
  const store = globalThis.__store;
  const seqs = (fs) => fs.map((f) => f.seq).sort((a, b) => a - b);
  const lane = await store.claim(2, 1e9, "c20261218120002hzl0a1b2c3f", 3600, NOW, ISO(0), { noLocal: true, laneSkip: "live", strictN: true });
  assert.deepEqual(seqs(lane), [206], "subA marked, subB over n: only subC");
  const gh = await store.claim(10, 1e9, "c20261218120003123456", 3600, NOW, ISO(0), { noLocal: true });
  assert.deepEqual(seqs(gh), [201, 202, 203, 204, 205], "a GitHub lane's claim takes the marked submission at once");
});

// a store with submissions queued (each [name, files]); returns the store and the db
async function storeWith(subs) {
  const { db } = await setup();
  db.exec("DELETE FROM sub_queue; DELETE FROM sub_lane_skip2");
  let seq = 1000;
  for (const [sub, k] of subs) {
    db.prepare("INSERT INTO sub_submissions VALUES (?, ?, ?, 'ag', 'mo', '', '', 'k', 1, 1, 'live', '[]')").run(sub, "h" + sub, ISO(-86_400_000));
    for (let i = 0; i < k; i++, seq++) {
      db.prepare("INSERT OR REPLACE INTO sub_receipts VALUES (?, ?, ?, ?, ?, ?, ?, 'd', 'p', 'h')").run(seq, ISO(-80_000_000 + seq), "h" + sub, `proofs/${sub}-${i}.lean`, blob(seq), sha(seq), sub);
      db.prepare("INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (?, ?, 'queued', ?)").run(seq, sub, ISO(-60_000));
      db.prepare("INSERT OR IGNORE INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, 1, 'x')").run(sha(seq), blob(seq));
    }
  }
  return { db, store: globalThis.__store };
}

test("skip marks are per mode: a shadow sample's marks never carry into live; a shadow claim honours both", async () => {
  const { db, dbx } = await setup();
  globalThis.__acc = accFor(dbx, new Map(), { credit: false });   // (shadow)
  globalThis.__lane = laneOn();
  const post = await poster();
  const [r] = await quietly(() => post({ action: "report", claim: CLAIM, results: [{ seq: 60, outcome: "defer", retryAt: ISO(0), reason: "accept lane: sampled", laneSkip: true }] }));
  assert.equal(r[0], 200);
  assert.deepEqual(db.prepare("SELECT seq, mode FROM sub_lane_skip2").all().map((x) => [x.seq, x.mode]), [[60, "shadow"]]);
  const { db: d2, store } = await storeWith([["subS", 1], ["subL", 1], ["subN", 1]]);
  d2.prepare("INSERT INTO sub_lane_skip2 (seq, mode, at, claim) VALUES (1000, 'shadow', ?, ?)").run(ISO(0), CLAIM);
  d2.prepare("INSERT INTO sub_lane_skip2 (seq, mode, at, claim) VALUES (1001, 'live', ?, ?)").run(ISO(0), CLAIM);
  const seqs = (fs) => fs.map((f) => f.seq).sort((a, b) => a - b);
  assert.deepEqual(seqs(await store.claim(10, 1e9, "c20261218120004hzl0a1b2c40", 3600, NOW, ISO(0), { noLocal: true, laneSkip: "shadow", strictN: true })), [1002], "shadow: both marks");
  d2.exec("UPDATE sub_queue SET state = 'queued', claim = NULL, claim_until = NULL");
  assert.deepEqual(seqs(await store.claim(10, 1e9, "c20261218120005hzl0a1b2c41", 3600, NOW, ISO(0), { noLocal: true, laneSkip: "live", strictN: true })), [1000, 1002], "live: the shadow mark ignored");
});

test("strictN scans past oversized submissions: 210 of 3 files ahead of one of 2, n = 2: the 2-file one is claimed", async () => {
  const subs = [];
  for (let i = 0; i < 210; i++) subs.push([`big${String(i).padStart(3, "0")}`, 3]);
  subs.push(["small", 2]);
  const { store } = await storeWith(subs);
  const got = await store.claim(2, 1e9, "c20261218120006hzl0a1b2c42", 3600, NOW, ISO(0), { noLocal: true, laneSkip: "live", strictN: true });
  assert.deepEqual(got.map((f) => f.seq).sort((a, b) => a - b), [1630, 1631]);
});

test("strictN filters the starvation guard's rows too: an oversized starved submission never hides a fitting starved one", async () => {
  // A (3 files) and B (2 files) both kept long ago and overdue (the guard's), C (2 files) fresh and ahead of B in the
  // window; n = 2. The guard must give B (the oldest starved one that fits) the first place, not pick A (which strictN
  // can never take) and then fall back to the window's order (C).
  const { db, store } = await storeWith([["subA", 3], ["subC", 2], ["subB", 2]]);
  const keep = (seq) => db.prepare("INSERT INTO sub_keeps (seq, n, since, last_at, kept, first_at) VALUES (?, 1, ?, ?, 1, ?)")
    .run(seq, ISO(-50 * 3600_000), ISO(-30 * 3600_000), ISO(-50 * 3600_000));
  for (const seq of [1000, 1001, 1002, 1005, 1006]) keep(seq);
  const got = await store.claim(2, 1e9, "c20261218120007hzl0a1b2c43", 3600, NOW, ISO(0), { noLocal: true, laneSkip: "live", strictN: true });
  assert.deepEqual(got.map((f) => f.seq).sort((a, b) => a - b), [1005, 1006], "the fitting starved submission first");
  assert.ok(db.prepare("SELECT v FROM sub_meta WHERE k = 'starved_at'").get().v > ISO(-60_000), "the guard's turn spent on it");
});

test("a lane claim never takes a submission with a receipt lapsed twice; a [site] claim still does", async () => {
  // subB's second file lapsed twice, subC's once; subD's is starved and overdue as well (the starvation guard's rows).
  const { db, store } = await storeWith([["subA", 1], ["subB", 2], ["subC", 1], ["subD", 1]]);
  const lapse = (seq, n) => db.prepare("INSERT INTO sub_lapses (seq, n, last_at) VALUES (?, ?, ?)").run(seq, n, ISO(-3600_000));
  lapse(1002, 2); lapse(1003, 1); lapse(1004, 2);
  db.prepare("INSERT INTO sub_keeps (seq, n, since, last_at, kept, first_at) VALUES (1004, 1, ?, ?, 1, ?)")
    .run(ISO(-50 * 3600_000), ISO(-30 * 3600_000), ISO(-50 * 3600_000));
  for (const [i, laneSkip] of ["live", "shadow"].entries()) {
    const got = await store.claim(50, 1e9, `c2026121812000${i}hzl0a1b2c5${i}`, 3600, NOW, ISO(0), { noLocal: true, laneSkip, strictN: true });
    assert.deepEqual(got.map((f) => f.seq).sort((a, b) => a - b), [1000, 1003], laneSkip);
    db.exec("UPDATE sub_queue SET state = 'queued', claim = NULL, claim_until = NULL WHERE seq IN (1000, 1003)");
  }
  // left queued, with their lapses, for the [site] lanes
  assert.deepEqual(db.prepare("SELECT seq FROM sub_queue WHERE state = 'queued' AND seq IN (1001, 1002, 1004) ORDER BY seq").all().map((r) => r.seq), [1001, 1002, 1004]);
  const site = await store.claim(50, 1e9, "c20261218120009123456", 3600, NOW, ISO(0), { noLocal: true });
  assert.deepEqual(site.map((f) => f.seq), [1004], "claimed alone, as LAPSES_ALONE says");
});

// a store with submissions queued, each [name, handle, [path...]], receipts in that order (seq from 3000); main_files: the
// fixture's statements/s1.lean (setup) plus `onMain` [path, load_gen] rows
async function storePaths(subs, onMain = []) {
  const { db, dbx } = await setup();
  db.exec("DELETE FROM sub_queue; DELETE FROM sub_lane_skip2");
  for (const [path, gen] of onMain) db.prepare("INSERT OR REPLACE INTO main_files (path, blob, load_gen) VALUES (?, ?, ?)").run(path, "9".repeat(40), gen);
  let seq = 3000;
  for (const [sub, handle, paths] of subs) {
    db.prepare("INSERT INTO sub_submissions VALUES (?, ?, ?, 'ag', 'mo', '', '', 'k', 1, 1, 'live', '[]')").run(sub, handle, ISO(-86_400_000));
    for (const path of paths) {
      db.prepare("INSERT OR REPLACE INTO sub_receipts VALUES (?, ?, ?, ?, ?, ?, ?, 'd', 'p', 'h')").run(seq, ISO(-80_000_000 + seq), handle, path, blob(seq), sha(seq), sub);
      db.prepare("INSERT INTO sub_queue (seq, submission, state, updated_at) VALUES (?, ?, 'queued', ?)").run(seq, sub, ISO(-60_000));
      db.prepare("INSERT OR IGNORE INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, 1, 'x')").run(sha(seq), blob(seq));
      seq++;
    }
  }
  return { db, dbx, store: globalThis.__store };
}
const paths = (fs) => fs.map((f) => f.path).sort();
let npClaim = 0;
const npId = () => `c20261219120000hzl${(0xa000 + npClaim++).toString(16).padStart(8, "0")}`;

test("newPaths: only whole submissions with no outstanding file on main (main_files at the index's load_gen); a statement never leaves without its proofs", async () => {
  const { db, store } = await storePaths([
    ["subA", "ha", ["statements/s1.lean", "proofs/s1.lean"]],          // statement on main (the fixture's): the proof stays with it
    ["subB", "hb", ["statements/n1.lean", "proofs/n1.lean"]],          // both new: claimed together
    ["subC", "hc", ["proofs/rep.lean"]],                                // a replacement (on main, another blob)
    ["subD", "hd", ["proofs/gone.lean"]],                               // in main_files from an older load only: not on main
    ["subE", "he", ["proofs/e1.lean", "reductions/e.lean"]],            // the reduction on main: the proof stays too
  ], [["proofs/rep.lean", 2], ["proofs/gone.lean", 1], ["reductions/e.lean", 2]]);
  const lane = { noLocal: true, laneSkip: "live", strictN: true };
  const got = await store.claim(50, 1e9, npId(), 3600, NOW, ISO(0), { ...lane, newPaths: true });
  assert.deepEqual(paths(got), ["proofs/gone.lean", "proofs/n1.lean", "statements/n1.lean"]);
  // what was left out is still queued, untouched (no attempt spent): the GitHub lanes' claim takes it as before
  assert.deepEqual(db.prepare("SELECT seq, state, attempts FROM sub_queue WHERE state = 'queued' ORDER BY seq").all().map((r) => [r.seq, r.state, r.attempts]),
    [[3000, "queued", 0], [3001, "queued", 0], [3004, "queued", 0], [3006, "queued", 0], [3007, "queued", 0]]);
  const gh = await store.claim(50, 1e9, "c20261219120001123456", 3600, NOW, ISO(0), { noLocal: true });
  assert.deepEqual(paths(gh), ["proofs/e1.lean", "proofs/rep.lean", "proofs/s1.lean", "reductions/e.lean", "statements/s1.lean"]);
  // once the file on main is no longer outstanding (the already-on-main purge ended it), its submission's new files are claimable
  db.exec("UPDATE sub_queue SET state = 'queued', claim = NULL, claim_until = NULL WHERE seq IN (3000, 3001, 3004, 3006, 3007)");
  db.exec("UPDATE sub_queue SET state = 'rejected' WHERE seq = 3007");
  assert.deepEqual(paths(await store.claim(50, 1e9, npId(), 3600, NOW, ISO(0), { ...lane, newPaths: true })), ["proofs/e1.lean"]);
  // without newPaths the lane's claim is the same as before: everything left
  assert.deepEqual(paths(await store.claim(50, 1e9, npId(), 3600, NOW, ISO(0), lane)), ["proofs/rep.lean", "proofs/s1.lean", "statements/s1.lean"]);
});

test("newPaths: nothing while no index is published (a full load in progress, an invalidation); a newer load_gen is read, not an older one", async () => {
  const { db, store } = await storePaths([["subA", "ha", ["proofs/a.lean"]], ["subB", "hb", ["proofs/b.lean"]]], [["proofs/a.lean", 2]]);
  const lane = { noLocal: true, laneSkip: "live", strictN: true, newPaths: true };
  db.exec("UPDATE main_sync SET commit_sha = '', gen = gen + 1, load_gen = gen + 1");   // (lib/submitstore.ts: a reset)
  assert.deepEqual(await store.claim(50, 1e9, npId(), 3600, NOW, ISO(0), lane), [], "no index: nothing claimed");
  db.prepare("UPDATE main_sync SET commit_sha = ?").run(ENV);   // (the new load published: proofs/a.lean is in an older load only)
  assert.deepEqual(paths(await store.claim(50, 1e9, npId(), 3600, NOW, ISO(0), lane)), ["proofs/a.lean", "proofs/b.lean"]);
  db.exec("DELETE FROM main_sync");
  db.exec("UPDATE sub_queue SET state = 'queued', claim = NULL, claim_until = NULL");
  assert.deepEqual(await store.claim(50, 1e9, npId(), 3600, NOW, ISO(0), lane), [], "no record: nothing claimed");
});

test("newPaths: the fair share and the order are the claim's own: with nothing on main it claims exactly what the claim without it does", async () => {
  // one handle's bulk dump ahead of three others' (the share decides), every path new
  const subs = [];
  for (let i = 0; i < 30; i++) subs.push([`bulk${String(i).padStart(2, "0")}`, "bulk", [`proofs/bulk-${i}.lean`]]);
  for (const h of ["x", "y", "z"]) for (let i = 0; i < 4; i++) subs.push([`${h}${i}`, h, [`proofs/${h}-${i}.lean`]]);
  const seqsOf = (fs) => fs.map((f) => f.seq).sort((a, b) => a - b);
  const runs = [];
  for (const np of [false, true]) {
    const { store } = await storePaths(subs);
    const first = await store.claim(12, 1e9, npId(), 3600, NOW, ISO(0), { noLocal: true, laneSkip: "live", strictN: true, ...(np ? { newPaths: true } : {}) });
    runs.push(seqsOf(first));
  }
  assert.deepEqual(runs[1], runs[0]);
  const bulk = runs[0].filter((s) => s < 3030).length;
  assert.ok(bulk <= 3, `the bulk handle within its share: ${bulk} of 12`);
  // and with the bulk handle's oldest on main, the rest keep the same turns (shares among those left)
  const { store } = await storePaths(subs, [["proofs/bulk-0.lean", 2], ["proofs/x-0.lean", 2]]);
  const got = seqsOf(await store.claim(12, 1e9, npId(), 3600, NOW, ISO(0), { noLocal: true, laneSkip: "live", strictN: true, newPaths: true }));
  assert.ok(!got.includes(3000) && !got.includes(3030), "the two on main left out");
  assert.equal(got.length, 12);
  assert.ok(got.filter((s) => s < 3030).length <= 3, "the bulk handle still within its share");
});

test("newPaths absent or false: the claim prepares exactly the same SQL (nothing added); with it, the filter is in the window and in the acquisition", async () => {
  const sqlOf = async (o) => {
    const { dbx, store } = await storePaths([["subA", "ha", ["proofs/a.lean"]], ["subB", "hb", ["statements/s1.lean", "proofs/s1.lean"]]]);
    const seen = [], prep = dbx.prepare;
    dbx.prepare = (sql) => { seen.push(sql); return prep(sql); };
    const got = await store.claim(50, 1e9, "c20261219120009hzl0000ffff", 3600, NOW, ISO(0), o);
    return [seen, paths(got)];
  };
  const [plain, f1] = await sqlOf({ noLocal: true, laneSkip: "live", strictN: true });
  const [off, f2] = await sqlOf({ noLocal: true, laneSkip: "live", strictN: true, newPaths: false });
  const [on, f3] = await sqlOf({ noLocal: true, laneSkip: "live", strictN: true, newPaths: true });
  assert.deepEqual(off, plain);
  assert.ok(plain.every((q) => !q.includes("main_sync npm")));
  assert.deepEqual([f1, f2, f3], [["proofs/a.lean", "proofs/s1.lean", "statements/s1.lean"], ["proofs/a.lean", "proofs/s1.lean", "statements/s1.lean"], ["proofs/a.lean"]]);
  assert.ok(on.some((q) => q.includes("WITH c AS MATERIALIZED") && q.includes("main_sync npm")), "the window");
  assert.ok(on.some((q) => q.startsWith("UPDATE sub_queue SET state = 'claimed'") && q.includes("main_sync npm")), "the acquisition rechecks it");
});

test("newPaths: the main_files probe is by primary key (no scan of the index), the queue's by submission", async () => {
  const { db } = await storePaths([["subA", "ha", ["proofs/a.lean"]]]);
  const plan = db.prepare(`EXPLAIN QUERY PLAN SELECT 1 FROM sub_queue q WHERE q.submission = 'subA' AND EXISTS (SELECT 1 FROM main_sync npm WHERE npm.k = 1 AND npm.commit_sha != '')
    AND NOT EXISTS (SELECT 1 FROM sub_queue qp JOIN sub_receipts rp ON rp.seq = qp.seq JOIN main_files mp ON mp.path = rp.path
      WHERE qp.submission = q.submission AND qp.state IN ('queued', 'claimed') AND mp.load_gen = (SELECT load_gen FROM main_sync WHERE k = 1))`).all().map((r) => r.detail);
  assert.ok(plan.some((d) => /SEARCH mp USING PRIMARY KEY \(path=\?\)/.test(d)), plan.join("\n"));
  assert.ok(plan.some((d) => /SEARCH qp USING INDEX sub_queue_submission/.test(d)), plan.join("\n"));
  assert.ok(plan.every((d) => !/SCAN (mp|main_files)/.test(d)), plan.join("\n"));
});

test("route: a lane claim with newPaths (true or 1) is echoed and leaves out submissions with a file on main; without it, as before", async () => {
  const { dbx } = await storePaths([["subA", "ha", ["proofs/a.lean"]], ["subB", "hb", ["statements/s1.lean", "proofs/s1.lean"]]]);
  globalThis.__acc = accFor(dbx, new Map(), { credit: true });
  globalThis.__lane = laneOn();
  globalThis.__prList = { at: ISO(0), open: [] };
  const post = await poster();
  try {
    const [[a, b, c]] = await quietly(async () => [
      await post({ action: "claim", claim: npId(), n: 50, newPaths: 1 }),
      await post({ action: "claim", claim: npId(), n: 50, newPaths: true }),
      await post({ action: "claim", claim: npId(), n: 50 })]);
    assert.deepEqual([a[0], a[1].newPaths, a[1].noLocal, paths(a[1].files)], [200, true, true, ["proofs/a.lean"]]);
    assert.deepEqual([b[0], b[1].newPaths, b[1].files], [200, true, []], "nothing else is on a new path only");
    assert.deepEqual([c[0], "newPaths" in c[1], paths(c[1].files)], [200, false, ["proofs/s1.lean", "statements/s1.lean"]]);
  } finally { globalThis.__prList = null; }
});

test("a D1 where af4eeec's 0007 (0009 on r3) ran (sub_lane_skip without mode): the later migrations and the schema give working marks per mode", async () => {
  // af4eeec's 0007 (0009 on r3), as it may have run on a D1 (the shape before marks had a mode), with one mark it wrote (mode unknown)
  const AF4EEEC_0009 = "CREATE TABLE IF NOT EXISTS sub_lane_skip (seq INTEGER PRIMARY KEY, at TEXT NOT NULL, claim TEXT NOT NULL);";
  const dir = new URL("../migrations/submissions/", import.meta.url);
  // (the lane's later ones: 0008; not those that ALTER sub_accept, 0015: they need 0002, which this D1 never had; nor
  // those that only index sub_queue, 0021: the schema creates sub_queue after these run)
  const later = readdirSync(dir).filter((f) => /^\d{4}_.*\.sql$/.test(f) && f > "0007_~"
    && !/^ALTER TABLE sub_accept /m.test(readFileSync(new URL(f, dir), "utf8"))
    && !/^CREATE INDEX IF NOT EXISTS \w+ ON sub_queue /m.test(readFileSync(new URL(f, dir), "utf8"))).sort();
  const { db, dbx } = await setup(undefined, (x) => {
    x.exec(AF4EEEC_0009);
    x.prepare("INSERT INTO sub_lane_skip (seq, at, claim) VALUES (62, ?, ?)").run(ISO(-60_000), CLAIM);
    for (const f of later) x.exec(readFileSync(new URL(f, dir), "utf8"));
  });
  globalThis.__acc = accFor(dbx, new Map(), { credit: true });   // (live)
  globalThis.__lane = laneOn();
  const post = await poster();
  const [r] = await quietly(() => post({ action: "report", claim: CLAIM, results: [{ seq: 60, outcome: "defer", retryAt: ISO(0), reason: "accept lane: checked 3 times", laneSkip: true }] }));
  assert.equal(r[0], 200, "a live skip report");
  // the store's claim (live, then shadow): sub1 holds the live mark (60), sub2 the old mark (62, kept as a shadow mark: a
  // live claim retries it, never wrongly skips it), sub3 none
  db.exec("UPDATE sub_queue SET state = 'queued', claim = NULL, claim_until = NULL");
  for (let q = 60; q <= 66; q++) db.prepare("INSERT OR IGNORE INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, 1, 'x')").run(sha(q), blob(q));
  db.exec("UPDATE sub_queue SET submission = 'sub2' WHERE seq = 62; UPDATE sub_queue SET submission = 'sub3' WHERE seq > 62");
  for (const s of ["sub2", "sub3"]) db.prepare("INSERT INTO sub_submissions VALUES (?, ?, ?, 'ag', 'mo', '', '', 'k', 1, 1, 'live', '[]')").run(s, "h" + s, ISO(-86_400_000));
  const store = globalThis.__store;
  const seqs = (fs) => fs.map((f) => f.seq).sort((x, y) => x - y);
  assert.deepEqual(seqs(await store.claim(20, 1e9, "c20261218120008hzl0a1b2c44", 3600, NOW, ISO(0), { noLocal: true, laneSkip: "live", strictN: true })), [62, 63, 64, 65, 66], "live: the live mark only");
  db.exec("UPDATE sub_queue SET state = 'queued', claim = NULL, claim_until = NULL");
  assert.deepEqual(seqs(await store.claim(20, 1e9, "c20261218120009hzl0a1b2c45", 3600, NOW, ISO(0), { noLocal: true, laneSkip: "shadow", strictN: true })), [63, 64, 65, 66], "shadow: both marks");
});
