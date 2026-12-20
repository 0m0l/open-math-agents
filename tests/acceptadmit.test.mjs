// The accept lane's admission (lib/acceptadmit.ts, Julian's decision of 19 Dec 2026): for a lane-key accept the site
// decides admit and envOnMain itself, from data it trusts (the hz1-signed receipt, main_sync and its history
// main_sync_hist, main_files); whatever admit or envOnMain the lane sends is ignored. Over real tables (node:sqlite),
// POST /api/queue (app/api/queue/route.ts), the Worker's settings stubbed (lib/acceptenv.ts).
// Run: node --experimental-strip-types --no-warnings --test tests/acceptadmit.test.mjs   (Node 22.15+, module.registerHooks)
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { createHash } from "node:crypto";
import { DatabaseSync } from "node:sqlite";
import { D1SubmitStore } from "../lib/submitstore.ts";
import { PR_LEDGER_SCHEMA, acceptShadow, acceptSummary, resetAcceptSchema, resetAcceptUnmirrored } from "../lib/acceptshadow.ts";
import { ACCEPT_ENV_WINDOW_MS, laneAdmit } from "../lib/acceptadmit.ts";
import { lanePolicy, parseLaneKeys } from "../lib/acceptlane.ts";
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
  "@/lib/ghoidc": `export const PR_INGEST_FILE = "pr-ingest.yml";
    export const verifyWorkflowToken = async (t, allowed = ["verdict.yml", "backlog.yml", "batch-pr.yml"]) => {
      const w = { good: "batch-pr.yml", ingest: "pr-ingest.yml" }[t];
      return w && allowed.includes(w) ? { repository: "o/r", workflow_ref: "o/r/.github/workflows/" + w + "@refs/heads/main" } : null;
    };`,
  "@/lib/submissions": "export const getPrList = async () => null;",
  "@/lib/edgecache": "export const cachedJSON = async (k, t, f) => f();",
  "@/lib/submitenv": `export const submitStore = () => globalThis.__store; export const submitLive = async () => true;
    export const submitLiveStrict = async () => true; export const submitRestoreGuard = async () => ({});
    export const submitRestoreGuardStrict = async () => ({ closed: false, checkpoint: null }); export const mainIndexMaxAgeMs = () => 1800000;
    export const submitSeqMark = { floor: async () => 0, seen: async () => {}, strictFloor: async () => 0 };`,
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
const H = (t) => createHash("sha256").update(t).digest("hex");
const CLAIM = "c20261219120000hzl0a1b2c3d";
const MAIN = "a".repeat(40), STMT = "statements/s1.lean", STMT_BLOB = "5".repeat(40);
const sha = (n) => String(n % 10).repeat(64), blob = (n) => String(n % 10).repeat(40);

async function setup(rows = [[70, "proofs/a.lean"], [71, "proofs/b.lean"], [72, "proofs/c.lean"], [73, "proofs/d.lean"]]) {
  resetAcceptSchema(); resetAcceptUnmirrored();
  const db = new DatabaseSync(":memory:"), dbx = d1(db);
  globalThis.__store = new D1SubmitStore(dbx);
  await globalThis.__store.init();
  db.prepare("INSERT INTO sub_submissions VALUES ('sub1', 'alice', ?, 'ag', 'mo', '', '', 'k', 1, 1, 'live', '[]')").run(ISO(-86_400_000));
  // the site's index of main: MAIN, published a minute ago (main_sync), its statement on main (main_files)
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, obs_commit, gen, load_gen) VALUES (1, ?, ?, ?, ?, 3, 2)")
    .run(MAIN, ISO(-60_000), ISO(-60_000), MAIN);
  db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(STMT, STMT_BLOB);
  for (const [seq, path] of rows) {
    db.prepare("INSERT INTO sub_receipts VALUES (?, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(seq, ISO(-86_400_000), path, blob(seq), sha(seq));
    db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (?, 'sub1', 'claimed', ?, ?, ?)").run(seq, CLAIM, ISO(3600_000), ISO(-60_000));
  }
  for (const q of PR_LEDGER_SCHEMA) db.exec(q);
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
  const sign = async (rec) => {
    const record = canonicalJson({ ...rec, key_id: id });
    return { record, sig: Buffer.from(await crypto.subtle.sign({ name: "Ed25519" }, kp.privateKey, new TextEncoder().encode(record))).toString("base64"), key_id: id };
  };
  return { id, pub: Buffer.from(raw).toString("base64"), sign };
}
const record = (seq, path, o = {}) => ({
  alg: "ed25519", attempt: 1, bytes: 12, checker_sha256: "c".repeat(64), checks: ["compile", "guard", "axioms"], env_commit: MAIN,
  expires: Math.floor(NOW.getTime() / 1000) + 3600, failed_check: null, git_blob: blob(seq), issued: Math.floor(NOW.getTime() / 1000) - 60,
  job_id: `j_${seq}`, lts_check_commit: "1".repeat(40), path, prereqs: [{ path: STMT, blob: STMT_BLOB, module: "M" }], seq, sha256: sha(seq),
  toolchain: "lean-4.33.1", v: 1, verdict: "accepted", ...o,
});
// (the lane's file as tools/accept_lane.py sends it: no admit, no envOnMain)
const laneFile = (seq, path, receipt, o = {}) => ({ seq, path, sha256: sha(seq), gitBlob: blob(seq), envCommit: MAIN, verdict: "accepted",
  prereqs: [{ path: STMT, blob: STMT_BLOB }], receipt, ...o });
async function poster() {
  const { POST } = await import("../app/api/queue/route.ts");
  return async (b, token = TOKEN) => {
    const r = await POST(new Request("https://x.y/api/queue", { method: "POST", headers: { authorization: `Bearer ${token}` }, body: JSON.stringify(b) }));
    return [r.status, await r.json()];
  };
}
async function laneSite(dbx, o = {}) {
  const k = await makeKey();
  const keys = await parseReceiptKeys({ [k.id]: k.pub });
  globalThis.__acc = { db: dbx, maxAgeMs: 1800000, credit: o.credit ?? true, kill: false, verify: (rc, e, now) => verifyReceipt(rc, keys, e, now) };
  globalThis.__lane = { keys: parseLaneKeys({ "hz1-lane-1": H(TOKEN) }), policy: lanePolicy(undefined, undefined, "600"), db: null };
  return { k, post: await poster() };
}

// main_sync_hist rows (lib/submitstore.ts; what a sync's publish writes): the index commit MAIN published a minute ago,
// with its facts (no land stop, the rules' blobs RULES, nothing flagged), unless told otherwise
const RULES = `tools/lint.py=${"6".repeat(40)};tools/large_proofs.txt=${"7".repeat(40)}`;
function hist(db, commit, agoMs, o = {}) {
  db.prepare("INSERT OR REPLACE INTO main_sync_hist (commit_sha, first_at, last_at, land_stop, rules, flagged) VALUES (?, ?, ?, ?, ?, ?)")
    .run(commit, ISO(-agoMs), ISO(-agoMs), "landStop" in o ? o.landStop : 0, "rules" in o ? o.rules : RULES, "flagged" in o ? o.flagged : "[]");
}
const marks = (db) => db.prepare("SELECT COUNT(*) AS n FROM sub_lane_skip2").get().n;
const states = (db) => Object.fromEntries(db.prepare("SELECT seq, state FROM sub_queue ORDER BY seq").all().map((r) => [r.seq, r.state]));
const quietly = async (f) => { const logs = []; const ol = console.log; console.log = (...x) => logs.push(x.map((v) => JSON.stringify(v)).join(" ")); try { return [await f(), logs]; } finally { console.log = ol; } };

test("r7: a lane accept with a valid receipt and no admit is admitted by the site's own checks (r6: refused not_admitted)", async () => {
  const { db, dbx } = await setup();
  const { k, post } = await laneSite(dbx);
  // before the index's history has the index commit's facts (as right after migration 0010): deferred, nothing marked
  const [[st0, b0], logs0] = await quietly(async () => post({ action: "accept", claim: CLAIM, files: [laneFile(70, "proofs/a.lean", null)] }));
  assert.equal(st0, 200);
  // (r8: no signed env_commit, so no envOnMain from the site: env_commit_unknown too, the accept pinned to the admission's commit)
  assert.deepEqual(b0.results.map((r) => [r.seq, r.credited, r.refuse.filter((x) => x !== "unsigned")]), [[70, false, ["not_admitted", "admit:receipt_refused", "env_commit_unknown"]]]);
  const [[, b1]] = await quietly(async () => post({ action: "accept", claim: CLAIM, files: [laneFile(70, "proofs/a.lean", await k.sign(record(70, "proofs/a.lean")))] }));
  assert.deepEqual(b1.results.map((r) => [r.seq, r.credited, r.sigOk, r.refuse]), [[70, false, true, ["not_admitted", "admit:land_stop_unknown"]]]);
  assert.deepEqual([states(db)[70], marks(db)], ["claimed", 0], "deferred: no mark, no rejection");
  // the sync recorded MAIN with its facts: the same accept is admitted and credited (the lane sent no admit, no envOnMain)
  hist(db, MAIN, 60_000);
  const [[, b2], logs] = await quietly(async () => post({ action: "accept", claim: CLAIM, files: [laneFile(70, "proofs/a.lean", await k.sign(record(70, "proofs/a.lean")))] }));
  assert.deepEqual(b2.results.map((r) => [r.seq, r.credited, r.sigOk, r.refuse]), [[70, true, true, []]]);
  assert.equal(states(db)[70], "accepted");
  assert.ok(logs.some((l) => l.includes('"event":"queue_lane_admit"') && l.includes('"ok":1')), logs.join("\n"));
  assert.ok(logs0.some((l) => l.includes('"receipt_refused":1')), logs0.join("\n"));
});

test("a lane's admit and envOnMain are ignored: asserting 'ok' never admits a file that fails a site check", async () => {
  const { db, dbx } = await setup([[70, "proofs/a.lean"], [71, "proofs/b.lean"], [72, "proofs/c.lean"], [73, "proofs/flg.lean"], [74, "proofs/e.lean"]]);
  const { k, post } = await laneSite(dbx);
  hist(db, MAIN, 60_000, { flagged: '["flg"]' });
  db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES ('proofs/b.lean', ?, 2)").run("9".repeat(40));   // (b: a replacement)
  const OLD = "0".repeat(40);   // (a commit the site never recorded)
  const ok = { admit: "ok" };
  const [[, body]] = await quietly(async () => post({ action: "accept", claim: CLAIM, files: [
    // the lane says it is not admitted: the site decides, and admits it
    laneFile(70, "proofs/a.lean", await k.sign(record(70, "proofs/a.lean")), { admit: "land_stop", envOnMain: { env: OLD, main: MAIN } }),
    laneFile(71, "proofs/b.lean", await k.sign(record(71, "proofs/b.lean")), ok),   // (a replacement: the header rule)
    laneFile(72, "proofs/c.lean", await k.sign(record(72, "proofs/c.lean", { env_commit: OLD })), { ...ok, envCommit: OLD, envOnMain: { env: OLD, main: MAIN } }),
    laneFile(73, "proofs/flg.lean", await k.sign(record(73, "proofs/flg.lean")), ok),   // (its statement flagged in review)
  ] }));
  assert.deepEqual(body.results.map((r) => [r.seq, r.credited, r.refuse]), [
    [70, true, []],
    [71, false, ["not_admitted", "admit:headers_unverifiable", "path_on_main"]],   // (stack s1: r3's path_on_main too)
    [72, false, ["not_admitted", "admit:env_unknown", "env_commit_unknown"]],
    [73, false, ["not_admitted", "admit:flagged_in_review"]],
  ]);
  // the land audit's stop on the index commit: nothing admitted, whatever the lane says
  hist(db, MAIN, 60_000, { landStop: 1 });
  const [[, b2]] = await quietly(async () => post({ action: "accept", claim: CLAIM, files: [laneFile(74, "proofs/e.lean", await k.sign(record(74, "proofs/e.lean")), ok)] }));
  assert.deepEqual(b2.results.map((r) => [r.seq, r.credited, r.refuse]), [[74, false, ["not_admitted", "admit:land_stop"]]]);
  assert.deepEqual(states(db), { 70: "accepted", 71: "claimed", 72: "claimed", 73: "claimed", 74: "claimed" });
  assert.equal(marks(db), 0);
});

test("envOnMain from the history: a recorded env_commit within the window is admitted; unknown, too old, recorded after the index commit or under other rules: not", async () => {
  const { db, dbx } = await setup([[70, "proofs/a.lean"], [71, "proofs/b.lean"], [72, "proofs/c.lean"], [73, "proofs/d.lean"], [74, "proofs/e.lean"], [75, "statements/t1.lean"], [76, "proofs/f.lean"]]);
  const { k, post } = await laneSite(dbx);
  const E1 = "1".repeat(40), E2 = "2".repeat(40), E3 = "3".repeat(40), E4 = "4".repeat(40), E5 = "5".repeat(40), E6 = "6".repeat(40);
  hist(db, MAIN, 60_000);
  hist(db, E1, 3600_000);                                     // an hour before MAIN, the same rules
  hist(db, E2, ACCEPT_ENV_WINDOW_MS + 60_000);                // past the window
  hist(db, E3, 30_000);                                       // recorded AFTER MAIN (main rolled back since): not its ancestor
  hist(db, E4, 3600_000, { rules: `tools/lint.py=${"8".repeat(40)};tools/large_proofs.txt=${"7".repeat(40)}` });   // lint.py changed since
  hist(db, E5, 3600_000, { rules: null });                    // its rules not recorded
  const f = async (seq, path, env) => laneFile(seq, path, await k.sign(record(seq, path, { env_commit: env })), { envCommit: env });
  const [[, body]] = await quietly(async () => post({ action: "accept", claim: CLAIM, files: [
    await f(70, "proofs/a.lean", E1), await f(71, "proofs/b.lean", E2), await f(72, "proofs/c.lean", E3),
    await f(73, "proofs/d.lean", E4), await f(74, "proofs/e.lean", E5), await f(75, "statements/t1.lean", E5), await f(76, "proofs/f.lean", E6),
  ] }));
  assert.deepEqual(body.results.map((r) => [r.seq, r.credited, r.refuse]), [
    [70, true, []],
    [71, false, ["not_admitted", "admit:env_unknown", "env_commit_unknown"]],
    [72, false, ["not_admitted", "admit:env_unknown", "env_commit_unknown"]],
    [73, false, ["not_admitted", "admit:proof_rules_changed"]],
    [74, false, ["not_admitted", "admit:rules_unknown"]],
    [75, true, []],   // (a statement: the proof rules are a proofs/ check only, as accept_admit)
    [76, false, ["not_admitted", "admit:env_unknown", "env_commit_unknown"]],   // (never recorded)
  ]);
  assert.equal(marks(db), 0, "deferred: no mark");
});

test("an unknown env_commit is deferred and retryable: given back, then admitted once the site has recorded it", async () => {
  const { db, dbx } = await setup();
  const { k, post } = await laneSite(dbx);
  hist(db, MAIN, 60_000);
  const NEW = "b".repeat(40);
  const file = async () => laneFile(70, "proofs/a.lean", await k.sign(record(70, "proofs/a.lean", { env_commit: NEW })), { envCommit: NEW });
  const [[, b1]] = await quietly(async () => post({ action: "accept", claim: CLAIM, files: [await file()] }));
  assert.deepEqual(b1.results.map((r) => [r.credited, r.refuse]), [[false, ["not_admitted", "admit:env_unknown", "env_commit_unknown"]]]);
  // the lane gives it back (live: a defer with a delay, no mark), and it is queued again, never rejected
  const [[st]] = await quietly(() => post({ action: "report", claim: CLAIM, results: [{ seq: 70, outcome: "defer", retryAt: ISO(600_000), reason: "accept lane: not credited at acceptance" }] }));
  assert.equal(st, 200);
  assert.deepEqual([states(db)[70], marks(db)], ["queued", 0]);
  // main moved to NEW and the site's sync published it (main_sync and its history): the same receipt, claimed again, credits
  const store = globalThis.__store;
  db.prepare("UPDATE main_sync SET commit_sha = ?, obs_commit = ?").run(NEW, NEW);
  hist(db, NEW, 10_000);
  db.prepare("UPDATE sub_queue SET state = 'claimed', claim = ?, claim_until = ?, retry_at = NULL WHERE seq = 70").run(CLAIM, ISO(3600_000));
  const [[, b2]] = await quietly(async () => post({ action: "accept", claim: CLAIM, files: [await file()] }));
  assert.deepEqual(b2.results.map((r) => [r.credited, r.refuse]), [[true, []]]);
  assert.ok(store);
});

test("the index moved between the admission and the accept's batch: refused (env_commit_unknown), never credited", async () => {
  const { db, dbx } = await setup();
  const { k } = await laneSite(dbx, { credit: true });
  hist(db, MAIN, 60_000);
  const verify = globalThis.__acc.verify;
  const ad = await laneAdmit(dbx, [{ ...laneFile(70, "proofs/a.lean", await k.sign(record(70, "proofs/a.lean"))), admit: null, envOnMain: null }], NOW, verify);
  assert.deepEqual(ad.files.map((f) => [f.admit, f.envOnMain]), [["ok", { env: MAIN, main: MAIN }]]);
  db.prepare("UPDATE main_sync SET commit_sha = ?, obs_commit = ?").run("c".repeat(40), "c".repeat(40));   // (a sync published meanwhile)
  const r = await acceptShadow(dbx, CLAIM, ad.files, NOW, { verify, maxAgeMs: 1800000 });
  // (stack s1: the pin is r3's admitAt, so admit_stale too)
  assert.deepEqual(r.map((x) => [x.wouldCredit, x.refuse.filter((y) => y !== "prereq_changed")]), [[false, ["env_commit_unknown", "admit_stale"]]]);
});

test("shadow: not_admitted is recorded with its reason code, and the summary counts the would-credit rows per code", async () => {
  const { db, dbx } = await setup([[70, "proofs/a.lean"], [71, "proofs/b.lean"], [72, "proofs/c.lean"], [73, "proofs/d.lean"]]);
  const { k, post } = await laneSite(dbx, { credit: false });   // (shadow)
  hist(db, MAIN, 60_000, { rules: null, flagged: null });
  db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES ('proofs/b.lean', ?, 2)").run("9".repeat(40));
  const OLD = "0".repeat(40);
  const [[, body]] = await quietly(async () => post({ action: "accept", claim: CLAIM, files: [
    laneFile(70, "proofs/a.lean", await k.sign(record(70, "proofs/a.lean"))),                                  // flags_unknown
    laneFile(71, "proofs/b.lean", await k.sign(record(71, "proofs/b.lean"))),                                  // headers_unverifiable
    laneFile(72, "proofs/c.lean", await k.sign(record(72, "proofs/c.lean", { env_commit: OLD })), { envCommit: OLD }),   // env_unknown (+ env_commit_unknown)
    laneFile(73, "proofs/d.lean", await k.sign(record(73, "proofs/d.lean", { verdict: "rejected" }))),         // flags_unknown, and not_accepted
  ] }));
  assert.equal(body.shadow, true);
  assert.deepEqual(body.results.map((r) => [r.seq, r.credited, r.refuse]), [
    [70, false, ["not_admitted", "admit:flags_unknown"]],
    [71, false, ["not_admitted", "admit:headers_unverifiable", "path_on_main"]],   // (stack s1: r3's path_on_main too)
    [72, false, ["not_admitted", "admit:env_unknown", "env_commit_unknown"]],
    [73, false, ["not_accepted", "not_admitted", "admit:flags_unknown"]],
  ]);
  // a GitHub lane's (OIDC) accept_admit code is recorded the same way, its own word as before
  db.prepare("INSERT INTO sub_receipts VALUES (80, ?, 'alice', 'proofs/g.lean', ?, ?, 'sub1', 'd', 'p', 'h')").run(ISO(-86_400_000), blob(80), sha(80));
  db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (80, 'sub1', 'claimed', 'c2026121912000099', ?, ?)").run(ISO(3600_000), ISO(-60_000));
  const { POST } = await import("../app/api/queue/route.ts");
  const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify({ action: "accept", oidc: "good", claim: "c2026121912000099",
    files: [{ ...laneFile(80, "proofs/g.lean", await k.sign(record(80, "proofs/g.lean"))), admit: "headers_removed", envOnMain: { env: MAIN, main: MAIN }, admitAt: MAIN, replacesBlob: null }] }) }));
  assert.deepEqual((await r.json()).results.map((x) => [x.seq, x.refuse]), [[80, ["not_admitted", "admit:headers_removed"]]]);
  const sum = await acceptSummary(dbx, NOW);
  assert.deepEqual(sum.notAdmitted, {
    flags_unknown: { rows: 2, wouldCredit: 1, wouldCreditSansLedger: 1 },
    headers_unverifiable: { rows: 1, wouldCredit: 0, wouldCreditSansLedger: 0 },   // (stack s1: path_on_main besides)
    env_unknown: { rows: 1, wouldCredit: 0, wouldCreditSansLedger: 0 },
    headers_removed: { rows: 1, wouldCredit: 1, wouldCreditSansLedger: 1 },
  });
  assert.equal(sum.wouldCredit, 0);
});

test("the GitHub lanes' (OIDC) accept is unchanged: their own admit 'ok' and envOnMain are taken, no history needed", async () => {
  const { db, dbx } = await setup([[80, "proofs/g.lean"]]);
  const { k } = await laneSite(dbx, { credit: true });
  db.prepare("UPDATE sub_queue SET claim = 'c2026121912000099'").run();
  const OLDER = "d".repeat(40);
  const { POST } = await import("../app/api/queue/route.ts");
  const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify({ action: "accept", oidc: "good", claim: "c2026121912000099",
    files: [{ ...laneFile(80, "proofs/g.lean", await k.sign(record(80, "proofs/g.lean", { env_commit: OLDER }))), envCommit: OLDER, admit: "ok", envOnMain: { env: OLDER, main: MAIN }, admitAt: MAIN, replacesBlob: null }] }) }));
  assert.deepEqual((await r.json()).results.map((x) => [x.seq, x.credited, x.refuse]), [[80, true, []]]);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM main_sync_hist").get().n, 0);
});

// ---- r8: Julian's review of r7 (P1: a path on main; P2: the accept pinned to the admission's commit, main_sync_hist
// emptied when main may have been rewritten or rolled back) ----

test("r8 P1: a path on main is checked first for every path: a statement or reduction in any version, a proof with its own blob, never admitted (already_on_main, as site_batch.sh)", async () => {
  const S9 = "statements/s9.lean", R9 = "reductions/s9.R1.lean", PA = "proofs/a.lean", NEWS = "statements/n1.lean";
  const { db, dbx } = await setup([[70, S9], [71, R9], [72, PA], [73, NEWS]]);
  const { k, post } = await laneSite(dbx);
  hist(db, MAIN, 60_000);
  // on main: the statement in another version, the reduction and the proof with the very blob the receipt names
  const onMain = db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)");
  onMain.run(S9, "9".repeat(40)); onMain.run(R9, blob(71)); onMain.run(PA, blob(72));
  const f = async (seq, path) => laneFile(seq, path, await k.sign(record(seq, path)));
  const [[, body], logs] = await quietly(async () => post({ action: "accept", claim: CLAIM, files: [await f(70, S9), await f(71, R9), await f(72, PA), await f(73, NEWS)] }));
  assert.deepEqual(body.results.map((r) => [r.seq, r.credited, r.refuse]), [
    [70, false, ["not_admitted", "admit:already_on_main", "path_on_main"]],   // (r7: credited, admit "ok"; stack s1: r3's path_on_main too)
    [71, false, ["not_admitted", "admit:already_on_main", "path_on_main"]],   // (r7: credited, admit "ok"; stack s2: r5's path_on_main, any occupant)
    [72, false, ["not_admitted", "admit:already_on_main", "path_on_main"]],   // (r7: headers_unverifiable; stack s2: r5's path_on_main)
    [73, true, []],
  ]);
  assert.deepEqual(states(db), { 70: "claimed", 71: "claimed", 72: "claimed", 73: "accepted" });
  assert.equal(marks(db), 0, "never marked: the lane gives it back, the GitHub lanes reject it");
  assert.ok(logs.some((l) => l.includes('"already_on_main":3')), logs.join("\n"));
  // checked before every landing rule: with the facts unknown too, already_on_main
  hist(db, MAIN, 60_000, { landStop: null, rules: null, flagged: null });
  const ad = await laneAdmit(dbx, [{ ...(await f(70, S9)), admit: null, envOnMain: null }], NOW, globalThis.__acc.verify);
  assert.deepEqual(ad.files.map((x) => x.admit), ["already_on_main"]);
});

test("r8 P2: the accept is pinned to the commit the admission was decided at: an index moved meanwhile to env_commit itself refuses it", async () => {
  const { db, dbx } = await setup();
  const { k } = await laneSite(dbx, { credit: true });
  const E1 = "1".repeat(40);
  hist(db, MAIN, 60_000);
  hist(db, E1, 3600_000, { landStop: 1 });   // (env_commit, recorded before MAIN: its own facts are not MAIN's)
  const verify = globalThis.__acc.verify;
  const ad = await laneAdmit(dbx, [{ ...laneFile(70, "proofs/a.lean", await k.sign(record(70, "proofs/a.lean", { env_commit: E1 })), { envCommit: E1 }), admit: null, envOnMain: null }], NOW, verify);
  assert.deepEqual(ad.files.map((f) => [f.admit, f.envOnMain, f.admitAt, f.replaces]), [["ok", { env: E1, main: MAIN }, MAIN, { declared: true, blob: null }]]);
  // the index moved to E1 between the admission and the accept's batch (r7: credited, env_commit = the index commit)
  db.prepare("UPDATE main_sync SET commit_sha = ?, obs_commit = ?").run(E1, E1);
  const r = await acceptShadow(dbx, CLAIM, ad.files, NOW, { verify, maxAgeMs: 1800000 });
  // (stack s1: the pin is r3's admitAt, so admit_stale too)
  assert.deepEqual(r.map((x) => [x.wouldCredit, x.refuse.filter((y) => y !== "prereq_changed")]), [[false, ["env_commit_unknown", "admit_stale"]]]);
  // back on the admission's commit: credited
  db.prepare("UPDATE main_sync SET commit_sha = ?, obs_commit = ?").run(MAIN, MAIN);
  const r2 = await acceptShadow(dbx, CLAIM, ad.files, NOW, { verify, maxAgeMs: 1800000 });
  assert.deepEqual(r2.map((x) => [x.wouldCredit, x.refuse]), [[true, []]]);
  // (a pin of no commit, admitAt null: refused whatever the index holds)
  const r3 = await acceptShadow(dbx, CLAIM, ad.files.map((f) => ({ ...f, admitAt: null })), NOW, { verify, maxAgeMs: 1800000 });
  assert.deepEqual(r3.map((x) => [x.refuse.includes("env_commit_unknown"), x.refuse.includes("admit_stale")]), [[true, true]]);
  // (stack s1: the lane's own admitAt and pre-state are never used: laneAdmit sets the commit it read and main_files' blob there)
  const { parseAcceptFiles } = await import("../lib/acceptshadow.ts");
  const sent = parseAcceptFiles([{ ...laneFile(70, "proofs/a.lean", await k.sign(record(70, "proofs/a.lean", { env_commit: E1 })), { envCommit: E1 }),
    admitAt: E1, replacesBlob: "e".repeat(40) }]);
  assert.deepEqual([sent[0].admitAt, sent[0].replaces], [E1, { declared: true, blob: "e".repeat(40) }]);
  const ad2 = await laneAdmit(dbx, sent, NOW, verify);
  assert.deepEqual(ad2.files.map((f) => [f.admitAt, f.replaces]), [[MAIN, { declared: true, blob: null }]]);
});

const FACTS = { landStop: false, rules: RULES, flagged: [] };
const syncChunk = (o) => ({ base: null, expect: null, expectSync: null, seq: 1, more: false, added: [], removed: [], facts: FACTS, ...o,
  reset: (o.base ?? null) === null && (o.seq ?? 1) === 1 });
let syncN = 0;
const syncId = () => `r8sync-${++syncN}-xxxx`;

test("r8 P2: main rewritten (a full load that replaces the index): main_sync_hist starts again, a dropped commit is never taken for an ancestor", async () => {
  const { db, dbx } = await setup();
  const { k } = await laneSite(dbx);
  const s = globalThis.__store, D = "d".repeat(40), C = "c".repeat(40);
  const at = (ms) => new Date(NOW.getTime() - ms);
  // MAIN, then D (a delta from it), published with their facts
  assert.equal(await s.mainSync(syncChunk({ commit: MAIN, base: MAIN, syncId: syncId(), observedAt: ISO(-50_000) }), at(50_000)), "ok");
  assert.equal(await s.mainSync(syncChunk({ commit: D, base: MAIN, syncId: syncId(), observedAt: ISO(-40_000) }), at(40_000)), "ok");
  const rows = () => db.prepare("SELECT commit_sha FROM main_sync_hist ORDER BY first_at").all().map((r) => r.commit_sha);
  assert.deepEqual(rows(), [MAIN, D]);
  // main rewritten: D is not on main any more; the job loads the new tip C in full (a reset expecting D), in two chunks
  const sid = syncId();
  assert.equal(await s.mainSync(syncChunk({ commit: C, expect: D, syncId: sid, more: true, observedAt: ISO(-30_000) }), at(30_000)), "ok");
  assert.deepEqual(rows(), [], "emptied at the load's first chunk (r7: MAIN and D kept)");
  assert.equal(await s.mainSync(syncChunk({ commit: C, syncId: sid, seq: 2, observedAt: ISO(-30_000) }), at(20_000)), "ok");
  assert.deepEqual(rows(), [C]);
  // an accept checked at D (env_commit D, recorded before C): not admitted (r7: "ok", D taken for an ancestor of C)
  const ad = await laneAdmit(dbx, [{ ...laneFile(70, "proofs/a.lean", await k.sign(record(70, "proofs/a.lean", { env_commit: D })), { envCommit: D }), admit: null, envOnMain: null }], NOW, globalThis.__acc.verify);
  assert.deepEqual(ad.files.map((f) => [f.admit, f.envOnMain, f.admitAt]), [["env_unknown", null, C]]);
});

test("r8 P2: main rolled back (an invalidation): main_sync_hist emptied in the same transaction, the commits after the older tip never ancestors", async () => {
  const { db, dbx } = await setup();
  const { k } = await laneSite(dbx);
  const s = globalThis.__store, D = "d".repeat(40), B2 = "b".repeat(40);
  const at = (ms) => new Date(NOW.getTime() - ms);
  assert.equal(await s.mainSync(syncChunk({ commit: MAIN, base: MAIN, syncId: syncId(), observedAt: ISO(-50_000) }), at(50_000)), "ok");
  assert.equal(await s.mainSync(syncChunk({ commit: D, base: MAIN, syncId: syncId(), observedAt: ISO(-40_000) }), at(40_000)), "ok");
  const rows = () => db.prepare("SELECT commit_sha FROM main_sync_hist ORDER BY first_at").all().map((r) => r.commit_sha);
  const gen = (await s.mainSyncState()).gen;
  // (a refused invalidation, another generation: nothing emptied)
  assert.equal(await s.mainInvalidate({ commit: D, gen: gen - 1, main: B2, observedAt: ISO(-35_000) }, at(35_000)), "base_mismatch");
  assert.deepEqual(rows(), [MAIN, D]);
  // main rolled back to B2, an ancestor of D the index never published: invalidated, the history emptied (r7: kept)
  assert.equal(await s.mainInvalidate({ commit: D, gen, main: B2, observedAt: ISO(-35_000) }, at(35_000)), "ok");
  assert.deepEqual(rows(), []);
  assert.equal(await s.mainInvalidate({ commit: D, gen, main: B2, observedAt: ISO(-35_000) }, at(35_000)), "ok", "a retry");
  // B2 loaded in full and published: D (first published before B2) is not taken for its ancestor
  assert.equal(await s.mainSync(syncChunk({ commit: B2, syncId: syncId(), observedAt: ISO(-30_000) }), at(30_000)), "ok");
  assert.deepEqual(rows(), [B2]);
  const ad = await laneAdmit(dbx, [{ ...laneFile(70, "proofs/a.lean", await k.sign(record(70, "proofs/a.lean", { env_commit: D })), { envCommit: D }), admit: null, envOnMain: null }], NOW, globalThis.__acc.verify);
  assert.deepEqual(ad.files.map((f) => [f.admit, f.envOnMain]), [["env_unknown", null]]);
});

test("hz1's own seq (prod 19 Dec): a lane accept whose record carries hz1's counter is admitted and credited through its claim's batch only", async () => {
  const { db, dbx } = await setup();
  const { k, post } = await laneSite(dbx);
  hist(db, MAIN, 60_000);
  // (another claim's batch: receipt_refused at the admission, receipt_mismatch at the accept; never credited)
  const [[, b0]] = await quietly(async () => post({ action: "accept", claim: CLAIM, files: [laneFile(71, "proofs/b.lean",
    await k.sign(record(71, "proofs/b.lean", { seq: 1713, client_batch_id: "c20261219120000hzl0a1b2c3e-p1" })))] }));
  assert.deepEqual(b0.results.map((r) => [r.seq, r.credited, r.sigOk, r.refuse.includes("receipt_mismatch"), r.refuse.includes("admit:receipt_refused")]), [[71, false, false, true, true]]);
  const [[, b1]] = await quietly(async () => post({ action: "accept", claim: CLAIM, files: [laneFile(70, "proofs/a.lean",
    await k.sign(record(70, "proofs/a.lean", { seq: 1712, client_batch_id: `${CLAIM}-p1` })))] }));
  assert.deepEqual(b1.results.map((r) => [r.seq, r.credited, r.sigOk, r.refuse]), [[70, true, true, []]]);
  assert.equal(states(db)[70], "accepted");
});
