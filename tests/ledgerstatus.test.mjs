// GET /api/ledger-status (app/api/ledger-status/route.ts, lib/ledgerstatus.ts; docs/ledger-status.md) over real tables
// (node:sqlite), the Worker's env stubbed (cloudflare:workers, read by the real lib/ledgerstatusenv.ts): every field
// present, missing and fail-closed (a read error makes that part null; ledger_known {known: false, reason: "unreadable"});
// ledger_known agrees with the accept's own reader (prLedgerRead) on fixtures; the ledger state is one statement (no
// torn read); the snapshots pass allowlisted fields only; the answer is cached 30 s under one key whatever the query;
// the 503 keeps CORS; no DDL or write; no secret; GET only.
// Run: node --experimental-strip-types --no-warnings --test tests/ledgerstatus.test.mjs   (Node 22.15+, module.registerHooks)
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";

// every SQL the code under test sends, in order; FAIL: a regex, any statement matching it throws (a read error)
const SENT = [];
let FAIL = null;
function d1(db) {
  const guard = (sql) => { SENT.push(sql); if (FAIL && FAIL.test(sql)) throw new Error("D1_ERROR: injected"); };
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => { guard(sql); return db.prepare(sql).get(...args) ?? null; },
    all: async () => { guard(sql); return { results: db.prepare(sql).all(...args) }; },
    run: async () => { guard(sql); return db.prepare(sql).run(...args); },
    _run: () => { guard(sql); return /^\s*(SELECT|WITH)/i.test(sql) ? { results: db.prepare(sql).all(...args) } : db.prepare(sql).run(...args); },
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
  "server-only": "export {};",
  // (the Worker's env: globalThis.__env, secrets included, so the test sees that none of them is passed on)
  "cloudflare:workers": "export const env = new Proxy({}, { get: (_, k) => globalThis.__env?.[k], has: (_, k) => k in (globalThis.__env ?? {}) });",
  // (the route's cache: a pass-through that records its keys, or with globalThis.__realCache the real lib/edgecache.ts;
  // globalThis.__cacheThrow makes it throw, as a failed computation does)
  "@/lib/edgecache": `import * as real from ${JSON.stringify(new URL("../lib/edgecache.ts", import.meta.url).href)};
    export const cachedJSON = async (key, ttl, compute, opts) => {
      if (globalThis.__cacheThrow) throw new Error("injected");
      (globalThis.__cacheKeys ??= []).push([key, ttl]);
      return globalThis.__realCache ? real.cachedJSON(key, ttl, compute, opts) : compute();
    };`,
  "next/server": `export const NextResponse = { json: (b, init = {}) => new Response(JSON.stringify(b),
    { status: init.status ?? 200, headers: { "content-type": "application/json", ...(init.headers ?? {}) } }) };`,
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

const { D1SubmitStore } = await import("../lib/submitstore.ts");
const { ensureAcceptSchema, ensurePrLedgerSchema, prLedgerRead, resetAcceptSchema, resetAcceptUnmirrored, resetPrLedgerSchema, PR_LEDGER_CONTRACT } =
  await import("../lib/acceptshadow.ts");
const route = await import("../app/api/ledger-status/route.ts");

const SECRETS = ["SECRET-LANE-KEY-0001", "SECRET-OIDC-0002", "SECRET-SYNC-ID-0003", "SECRET-KILL-DETAIL-0004",
  "SECRET-LEASE-0005", "SECRET-CLAIM-0006", "SECRET-HEADCOL-0007", "alice@example.com", "SECRET-OP-0008"];
const env = (db, o = {}) => ({
  SUBMISSIONS: db, OMA_ACCEPT_SHADOW: "1", OMA_ACCEPT_CREDIT: "0", OMA_ACCEPT_KILL: "0",
  OMA_ACCEPT_LANE_KEYS: JSON.stringify({ lane: SECRETS[0] }), OMA_HZ1_RECEIPT_KEYS: "{}", GITHUB_TOKEN: SECRETS[1], ...o,
});
const NOW = new Date();
const ISO = (ms) => new Date(NOW.getTime() + ms).toISOString();
const get = async () => {
  const res = await route.GET(new Request("https://example.test/api/ledger-status"));
  return { res, body: await res.json() };
};
const SENDER = { updated_at: ISO(-20_000), rewind_hold: false, caught_up_through: ISO(-60_000), from_sweep: ISO(-7 * 86_400_000),
  caught_up_sweep: ISO(-60_000), last_run: { at: ISO(-90_000), exit_code: 0, owed_doubts: [] } };
const CHECK = { updated_at: ISO(-10_000), since: ISO(-86_400_000), rows_checked: 40, bad_count: 1,
  bad: [{ scope: "receipt", path: "proofs/a.lean", seq: 5, expected: 1, actual: 0 }], awards_last_hour: 3, red: true, error: null };

const acceptRow = (db, seq, at, wc, mirror) => db.prepare(`INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit,
    would_credit_sans_ledger, mirror_state) VALUES (?, ?, ?, ?, ?, ?, ?, ?)`).run(seq, `proofs/p${seq}.lean`, "1".repeat(64), at, at, wc, wc, mirror);

async function fullDb() {
  resetPrLedgerSchema(); resetAcceptSchema(); resetAcceptUnmirrored(); FAIL = null;
  const db = new DatabaseSync(":memory:"), dbx = d1(db);
  await new D1SubmitStore(dbx).init();
  await ensurePrLedgerSchema(dbx);
  await ensureAcceptSchema(dbx);
  db.prepare("DELETE FROM pr_ledger_c9_head").run();
  db.prepare(`INSERT INTO pr_ledger_c9_head (k, gen, next_part, gen_parts, gen_seed, gen_base, done_gen, seeded, through_at, op,
      invalid_reason, invalid_at, updated_at, epoch, from_at, c12_gen) VALUES (1, 7, NULL, 3, 1, NULL, 7, 1, ?, ?, NULL, NULL, ?, 1766200000000, ?, 7)`)
    .run(ISO(-60_000), SECRETS[8], ISO(-30_000), ISO(-7 * 86_400_000));
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('accept_kill', ?)")
    .run(JSON.stringify({ at: ISO(-5_000), seq: 9, why: "runner re-check mismatch", detail: SECRETS[3] }));
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('credit_check_last', ?)").run(JSON.stringify(CHECK));
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('sender_status', ?)").run(JSON.stringify(SENDER));
  db.prepare("DELETE FROM main_sync").run();
  db.prepare(`INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, gen, load_gen, pending, pending_at, sync_id, seq)
      VALUES (1, ?, ?, ?, 4, 1, NULL, NULL, ?, 3)`).run("a".repeat(40), ISO(-120_000), ISO(-60_000), SECRETS[2]);
  // (the last hour: 3 rows, 2 would credit, 1 credited at acceptance (mirror done); 2 rows older than the hour)
  acceptRow(db, 11, ISO(-10 * 60_000), 1, null); acceptRow(db, 12, ISO(-20 * 60_000), 1, "done"); acceptRow(db, 13, ISO(-30 * 60_000), 0, null);
  acceptRow(db, 14, ISO(-2 * 3600_000), 1, null); acceptRow(db, 15, ISO(-3 * 3600_000), 1, "pending");
  db.prepare("INSERT INTO sub_accept_alert (seq, kind, path, at) VALUES (11, 'would_double_credit', 'proofs/p11.lean', ?), (12, 'drill', 'proofs/p12.lean', ?), (14, 'would_double_credit', 'proofs/p14.lean', ?)")
    .run(ISO(-60_000), ISO(-60_000), ISO(-2 * 3600_000));
  return { db, dbx };
}

test("tables present: every field", async () => {
  const { db, dbx } = await fullDb();
  db.prepare("UPDATE sub_accept SET mirror_state = 'done' WHERE seq = 15").run();   // (no row pending: path_reserve from the switches)
  globalThis.__env = env(dbx, { CF_VERSION_METADATA: { id: "0f1e2d3c-aaaa-bbbb-cccc-1234567890ab", tag: "", timestamp: "x" } });
  SENT.length = 0;
  const { res, body } = await get();
  assert.equal(res.status, 200);
  assert.equal(res.headers.get("cache-control"), "public, max-age=30");
  assert.ok(Math.abs(Date.parse(body.now) - Date.now()) < 60_000);
  assert.deepEqual(Object.keys(body), ["now", "worker", "ledger", "ledger_known", "switches", "would_credit_last_hour", "sender", "credit_check", "main"]);
  assert.deepEqual(body.worker, { contract: PR_LEDGER_CONTRACT, version_id: "0f1e2d3c-aaaa-bbbb-cccc-1234567890ab" });
  assert.deepEqual(body.ledger, { epoch: 1766200000000, gen: 7, done_gen: 7, c12_gen: 7, seeded: true, next_part: null, gen_parts: 3, gen_seed: 1,
    gen_base: null, from_at: ISO(-7 * 86_400_000), through_at: ISO(-60_000), invalid_reason: null, invalid_at: null, updated_at: ISO(-30_000),
    contract: PR_LEDGER_CONTRACT, seeded_c12: true, idle: true });
  assert.ok(!("op" in body.ledger));
  assert.deepEqual(body.ledger_known, { known: true, reason: "ok", receipts_from: ISO(-7 * 86_400_000), receipts_through: ISO(-60_000) });
  assert.deepEqual(body.switches, { accept_shadow: true, accept_credit: false, accept_kill_env: false,
    kill: { present: true, at: ISO(-5_000) }, path_reserve: { required: false, active: true, unmirrored: false } });
  const h = body.would_credit_last_hour;
  assert.ok(Math.abs(Date.parse(h.since) - (Date.now() - 3600_000)) < 60_000);
  assert.deepEqual({ ...h, since: null }, { since: null, accepted: 3, would_credit: 2, credited: 1, would_double_credit_alerts: 1 });
  // (allowlisted fields: owed_doubts as its count; the bad rows only as bad_count)
  assert.deepEqual(body.sender, { ...SENDER, last_run: { ...SENDER.last_run, owed_doubts: 0 } });
  const { bad: _bad, ...checkShown } = CHECK;
  assert.deepEqual(body.credit_check, checkShown);
  assert.deepEqual(body.main, { commit: "a".repeat(40), synced_at: ISO(-120_000), observed_at: ISO(-60_000), loading: false, usable: true });
  // (point SELECTs only, a few)
  assert.ok(SENT.length <= 9, SENT.join("\n"));
  for (const s of SENT) assert.match(s, /^\s*SELECT\b/i, s);
  // (the ledger state: ONE statement reads the head, main_sync and the gate together)
  const state = SENT.filter((s) => /pr_ledger_c9_head|main_sync/.test(s));
  assert.equal(state.length, 1, state.join("\n"));
  assert.match(state[0], /LEFT JOIN pr_ledger_c9_head/); assert.match(state[0], /LEFT JOIN main_sync/);
});

test("switches: OMA_ACCEPT_KILL / OMA_ACCEPT_CREDIT / a pending mirror make the path reservation required; no version binding: null", async () => {
  const { dbx } = await fullDb();   // (row 15: mirror pending)
  globalThis.__env = env(dbx, { OMA_ACCEPT_SHADOW: "0" });
  let b = (await get()).body;
  assert.equal(b.worker.version_id, null);
  assert.deepEqual(b.switches.path_reserve, { required: true, active: true, unmirrored: true });
  const { db, dbx: d2 } = await fullDb();
  db.prepare("UPDATE sub_accept SET mirror_state = 'done' WHERE seq = 15").run();
  globalThis.__env = env(d2, { OMA_ACCEPT_SHADOW: "0", OMA_ACCEPT_KILL: "1" });
  b = (await get()).body;
  assert.equal(b.switches.accept_kill_env, true);
  assert.deepEqual(b.switches.path_reserve, { required: true, active: true, unmirrored: false });
  globalThis.__env = env(d2, { OMA_ACCEPT_SHADOW: "0", OMA_ACCEPT_CREDIT: "1", OMA_ACCEPT_KILL: "0" });
  b = (await get()).body;
  assert.equal(b.switches.accept_credit, true); assert.equal(b.switches.path_reserve.required, true);
  resetAcceptUnmirrored();
  globalThis.__env = env(d2, { OMA_ACCEPT_SHADOW: "0", OMA_ACCEPT_CREDIT: "0", OMA_ACCEPT_KILL: "0", CF_VERSION_METADATA: { id: "bad id; drop" } });
  b = (await get()).body;
  assert.deepEqual(b.switches.path_reserve, { required: false, active: false, unmirrored: false });
  assert.equal(b.worker.version_id, null);
});

// (each fixture: a change to the full database and the reason expected; known only for "ok")
const GATE = [
  ["ok", () => {}],
  ["not_seeded", (db) => db.prepare("UPDATE pr_ledger_c9_head SET seeded = 0").run()],
  ["c12_gen_not_done_gen", (db) => db.prepare("UPDATE pr_ledger_c9_head SET c12_gen = 6").run()],
  ["c12_gen_not_done_gen", (db) => db.prepare("UPDATE pr_ledger_c9_head SET c12_gen = NULL").run()],
  ["gen_in_flight", (db) => db.prepare("UPDATE pr_ledger_c9_head SET gen = 8, next_part = 1").run()],
  ["no_through_at", (db) => db.prepare("UPDATE pr_ledger_c9_head SET through_at = NULL").run()],
  ["through_at_stale", (db) => db.prepare("UPDATE pr_ledger_c9_head SET through_at = ?").run(ISO(-61 * 60_000))],
  ["no_from_at", (db) => db.prepare("UPDATE pr_ledger_c9_head SET from_at = NULL").run()],
  ["through_before_from", (db) => db.prepare("UPDATE pr_ledger_c9_head SET from_at = ?").run(ISO(-30_000))],
  ["main_unusable", (db) => db.prepare("UPDATE main_sync SET pending = 'b'").run()],
  ["main_unusable", (db) => db.prepare("UPDATE main_sync SET observed_at = ?").run(ISO(-31 * 60_000))],
  ["main_unusable", (db) => db.prepare("UPDATE main_sync SET observed_at = ?").run(ISO(120_000))],
  ["main_unusable", (db) => db.prepare("UPDATE main_sync SET observed_at = NULL").run()],
  ["main_unusable", (db) => db.prepare("DELETE FROM main_sync").run()],
  ["no_head", (db) => db.prepare("DELETE FROM pr_ledger_c9_head").run()],
];
test("ledger_known: the read gate's answer and reason, agreeing with the accept's own reader (prLedgerRead) on every fixture", async () => {
  for (const [want, change] of GATE) {
    const { db, dbx } = await fullDb();
    change(db);
    globalThis.__env = env(dbx);
    const { body } = await get();
    const lk = body.ledger_known;
    assert.equal(lk.reason, want, want);
    assert.equal(lk.known, want === "ok", want);
    // (the accept's reader, for a receipt received at the head's through_at: null = unknown)
    const t = db.prepare("SELECT through_at FROM pr_ledger_c9_head WHERE k = 1").get()?.through_at ?? ISO(-60_000);
    const read = await prLedgerRead(dbx, [], t, new Date());
    assert.equal(read !== null, lk.known, `prLedgerRead disagrees on ${want}`);
    if (want === "no_head") assert.equal(body.ledger, null);
  }
});

test("fail closed: each read error makes its part null; ledger_known unreadable; nothing thrown", async () => {
  const cases = [
    // (the head and main_sync are one read: either failing makes the ledger, main and the interval null)
    [/pr_ledger_c9_head/, (b) => { assert.equal(b.ledger, null); assert.equal(b.main, null); assert.deepEqual(b.ledger_known, { known: false, reason: "unreadable", receipts_from: null, receipts_through: null }); }],
    [/FROM main_sync/, (b) => { assert.equal(b.main, null); assert.equal(b.ledger, null); assert.deepEqual(b.ledger_known, { known: false, reason: "unreadable", receipts_from: null, receipts_through: null }); }],
    [/FROM sub_meta WHERE k IN/, (b) => { assert.equal(b.switches.kill, null); assert.equal(b.sender, null); assert.equal(b.credit_check, null); assert.equal(b.ledger_known.known, true); }],
    [/FROM sub_accept INDEXED BY/, (b) => { assert.equal(b.would_credit_last_hour, null); }],
    [/FROM sub_accept_alert/, (b) => { assert.equal(b.would_credit_last_hour.would_double_credit_alerts, null); assert.equal(b.would_credit_last_hour.accepted, 3); }],
    [/mirror_state = 'pending'/, (b) => { assert.deepEqual(b.switches.path_reserve, { required: true, active: true, unmirrored: true }); }],
    [/./, (b) => {
      assert.deepEqual({ ...b, now: null }, { now: null, worker: { contract: PR_LEDGER_CONTRACT, version_id: null }, ledger: null,
        ledger_known: { known: false, reason: "unreadable", receipts_from: null, receipts_through: null },
        switches: { accept_shadow: true, accept_credit: false, accept_kill_env: false, kill: null, path_reserve: { required: true, active: true, unmirrored: true } },
        would_credit_last_hour: null, sender: null, credit_check: null, main: null });
    }],
  ];
  for (const [re, check] of cases) {
    const { dbx } = await fullDb();
    globalThis.__env = env(dbx);
    FAIL = re;
    const { res, body } = await get();
    FAIL = null;
    assert.equal(res.status, 200, String(re));
    check(body);
  }
});

test("tables missing: every D1 part null, no CREATE/ALTER/write issued, nothing created", async () => {
  resetPrLedgerSchema(); resetAcceptUnmirrored(); FAIL = null;
  const db = new DatabaseSync(":memory:"), dbx = d1(db);
  globalThis.__env = env(dbx);
  SENT.length = 0;
  const { res, body } = await get();
  assert.equal(res.status, 200);
  assert.equal(body.ledger, null); assert.equal(body.credit_check, null); assert.equal(body.sender, null); assert.equal(body.main, null);
  assert.equal(body.would_credit_last_hour, null);
  assert.deepEqual(body.ledger_known, { known: false, reason: "unreadable", receipts_from: null, receipts_through: null });
  // (no sub_accept: nothing unmirrored, as acceptUnmirroredExist reads it; the shadow keeps the reservation active)
  assert.deepEqual(body.switches, { accept_shadow: true, accept_credit: false, accept_kill_env: false, kill: null,
    path_reserve: { required: false, active: true, unmirrored: false } });
  for (const s of SENT) assert.doesNotMatch(s, /\b(CREATE|ALTER|INSERT|UPDATE|DELETE|REPLACE|DROP)\b/i, s);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sqlite_master").get().n, 0);
  // (an old head without the later columns, main_sync missing: the one read fails, so nothing of it is shown)
  db.exec("CREATE TABLE pr_ledger_c9_head (k INTEGER PRIMARY KEY, gen INTEGER NOT NULL, done_gen INTEGER NOT NULL, seeded INTEGER NOT NULL, updated_at TEXT NOT NULL)");
  db.prepare("INSERT INTO pr_ledger_c9_head VALUES (1, 2, 2, 1, ?)").run(ISO(0));
  const { body: b2 } = await get();
  assert.equal(b2.ledger, null); assert.equal(b2.main, null);
  assert.deepEqual(b2.ledger_known, { known: false, reason: "unreadable", receipts_from: null, receipts_through: null });
  // (main_sync there, the head still without c12_gen: the same)
  db.exec("CREATE TABLE main_sync (k INTEGER PRIMARY KEY, commit_sha TEXT, synced_at TEXT, observed_at TEXT, pending TEXT)");
  db.prepare("INSERT INTO main_sync VALUES (1, ?, ?, ?, NULL)").run("a".repeat(40), ISO(0), ISO(0));
  const { body: b3 } = await get();
  assert.equal(b3.ledger, null); assert.equal(b3.ledger_known.known, false); assert.equal(b3.ledger_known.reason, "unreadable");
});

test("no D1 binding: every D1 part null; the switches still answer", async () => {
  globalThis.__env = { OMA_ACCEPT_SHADOW: "1", OMA_ACCEPT_CREDIT: "1", OMA_ACCEPT_KILL: "1" };
  const { res, body } = await get();
  assert.equal(res.status, 200);
  assert.deepEqual({ ...body, now: null }, { now: null, worker: { contract: PR_LEDGER_CONTRACT, version_id: null }, ledger: null,
    ledger_known: { known: false, reason: "unreadable", receipts_from: null, receipts_through: null },
    switches: { accept_shadow: true, accept_credit: true, accept_kill_env: true, kill: null, path_reserve: null },
    would_credit_last_hour: null, sender: null, credit_check: null, main: null });
});

test("no secret in the answer: no env value, lease, claim, sync id, op, kill detail or unknown head column", async () => {
  const { db, dbx } = await fullDb();
  db.exec("ALTER TABLE pr_ledger_c9_head ADD COLUMN secret_col TEXT");
  db.prepare("UPDATE pr_ledger_c9_head SET secret_col = ? WHERE k = 1").run(SECRETS[6]);
  db.prepare("INSERT INTO sub_path_reserve (path, kind, holder, seq, at, expires_at, op) VALUES ('proofs/a.lean', 'publish', ?, NULL, ?, ?, ?)")
    .run(SECRETS[7], ISO(0), ISO(60_000), SECRETS[4]);
  db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (5, 'sub1', 'claimed', ?, ?, ?)")
    .run(SECRETS[5], ISO(3600_000), ISO(0));
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('accept_lease', ?)").run(SECRETS[4]);
  globalThis.__env = env(dbx);
  const text = await (await route.GET(new Request("https://example.test/api/ledger-status"))).text();
  for (const s of SECRETS) assert.ok(!text.includes(s), `leaked ${s}`);
  assert.ok(!/OMA_|GITHUB|TOKEN|lane/i.test(text), text);
  const b = JSON.parse(text);
  assert.ok(!("secret_col" in b.ledger)); assert.ok(!("op" in b.ledger));
});

test("snapshots: missing -> null; not JSON, not an object or too large -> an error object, never thrown", async () => {
  const { db, dbx } = await fullDb();
  globalThis.__env = env(dbx);
  db.prepare("DELETE FROM sub_meta WHERE k = 'sender_status'").run();
  assert.equal((await get()).body.sender, null);
  for (const [k, part] of [["credit_check_last", "credit_check"], ["sender_status", "sender"]]) {
    db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES (?, 'not json')").run(k);
    assert.deepEqual((await get()).body[part], { error: "unparsable" });
    db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES (?, '7')").run(k);
    assert.deepEqual((await get()).body[part], { error: "not_an_object" });
    db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES (?, '[1, \"x\"]')").run(k);
    assert.deepEqual((await get()).body[part], { error: "not_an_object" });
    db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES (?, ?)").run(k, JSON.stringify({ updated_at: ISO(-1), pad: "x".repeat(70_000) }));
    const big = (await get()).body[part];
    assert.equal(big.error, "too_large"); assert.ok(big.chars > 64_000);
  }
  db.prepare("UPDATE sub_meta SET v = 'not json' WHERE k = 'accept_kill'").run();
  assert.deepEqual((await get()).body.switches.kill, { present: true, at: null });
  db.prepare("DELETE FROM sub_meta WHERE k = 'accept_kill'").run();
  assert.deepEqual((await get()).body.switches.kill, { present: false, at: null });
});

// (what a failed upstream read may leave in a snapshot: a connection string with its password)
const PSQL_SECRET = "SECRET-PSQL-PW-0009";
// (a token-shaped string: matches ^[a-z0-9_]{1,40}$, so a spelling check alone passed it)
const GHP = "ghp_1234567890abcdefghijklmnopqrstuvwxyz";
const PSQL_ERROR = `psql: error: connection to server at "db.example" failed: FATAL: password authentication failed for user "x" (postgresql://x:${PSQL_SECRET}@db.example:5432/postgres)`;
test("snapshots: allowlisted fields only, each of its kind; upstream text never shown, only a code of the field's set", async () => {
  const { db, dbx } = await fullDb();
  globalThis.__env = env(dbx);
  const check = { updated_at: ISO(-10_000), since: ISO(-86_400_000), rows_checked: 40, bad_count: 0, awards_last_hour: "3", red: "false",
    green: true, status: "Red: " + PSQL_ERROR, error: PSQL_ERROR, errors: ["d1_unreadable", PSQL_ERROR, 7, "github_unreadable"], notes: [PSQL_ERROR, "x"],
    bad: [{ scope: "receipt", path: PSQL_ERROR }], dsn: PSQL_ERROR, nested: { secret: PSQL_SECRET }, since_raw: PSQL_SECRET };
  const sender = { updated_at: "not a time " + PSQL_SECRET, rewind_hold: 1, caught_up_through: ISO(-60_000), error: "writer_store_unreadable",
    last_run: { at: ISO(-90_000), exit_code: 7.5, owed_doubts: [PSQL_ERROR, "y"], stderr: PSQL_ERROR, error: PSQL_ERROR }, log: PSQL_ERROR };
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('credit_check_last', ?)").run(JSON.stringify(check));
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('sender_status', ?)").run(JSON.stringify(sender));
  const res = await route.GET(new Request("https://example.test/api/ledger-status"));
  const text = await res.text();
  assert.ok(!text.includes(PSQL_SECRET), "leaked the password: " + text);
  assert.ok(!/psql|postgres|FATAL|password/i.test(text), text);
  const b = JSON.parse(text);
  // (a code of the other job's set is "other" too: each field has its own set)
  assert.deepEqual(b.credit_check, { updated_at: ISO(-10_000), red: null, error: "other", errors: ["d1_unreadable", "other", "other", "other"],
    since: ISO(-86_400_000), rows_checked: 40, bad_count: 0, awards_last_hour: null, notes: 2 });
  assert.deepEqual(b.sender, { updated_at: null, error: "writer_store_unreadable", rewind_hold: null, caught_up_through: ISO(-60_000),
    last_run: { at: ISO(-90_000), exit_code: null, owed_doubts: 2, error: "other" } });
  // (a code that only LOOKS like one (a token's shape, ^[a-z0-9_]+$) is "other"; null stays null; last_run not an object: null)
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('sender_status', ?)").run(JSON.stringify({ error: GHP, red: false,
    last_run: "exit 1 " + PSQL_SECRET, errors: Array.from({ length: 30 }, () => "no_finished_run") }));
  const s2 = (await get()).body.sender;
  assert.deepEqual(s2, { red: false, error: "other", errors: Array(20).fill("no_finished_run"), last_run: null });
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('credit_check_last', ?)").run(JSON.stringify({ error: GHP, errors: [GHP] }));
  const c2 = await (await route.GET(new Request("https://example.test/api/ledger-status"))).text();
  assert.ok(!c2.includes(GHP), c2);
  assert.deepEqual(JSON.parse(c2).credit_check, { error: "other", errors: ["other"] });
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('sender_status', ?)").run(JSON.stringify({ error: null }));
  assert.deepEqual((await get()).body.sender, { error: null });
});

test("meaning, not spelling: invalid_reason from its set, every time strict ISO (head, main, kill), else other / null", async () => {
  // (today's reason, and each of the set, is shown as is)
  for (const r of ["no-complete-sweep", "publish-failed", "run-aborted", "deadline", "contract-11"]) {
    const { db, dbx } = await fullDb();
    db.prepare("UPDATE pr_ledger_c9_head SET invalid_reason = ?, invalid_at = ? WHERE k = 1").run(r, ISO(-1000));
    globalThis.__env = env(dbx);
    const l = (await get()).body.ledger;
    assert.equal(l.invalid_reason, r); assert.equal(l.invalid_at, ISO(-1000));
  }
  const { db, dbx } = await fullDb();
  globalThis.__env = env(dbx);
  for (const bad of [PSQL_ERROR, GHP, "ghp-secret-token", "No-Complete-Sweep", "no-complete-sweep " + PSQL_SECRET, ""]) {
    db.prepare("UPDATE pr_ledger_c9_head SET invalid_reason = ? WHERE k = 1").run(bad);
    const text = await (await route.GET(new Request("https://example.test/api/ledger-status"))).text();
    assert.equal(JSON.parse(text).ledger.invalid_reason, "other", bad);
    assert.ok(!text.includes(PSQL_SECRET) && !text.includes(GHP) && !text.includes("ghp-secret"), text);
  }
  db.prepare("UPDATE pr_ledger_c9_head SET invalid_reason = NULL WHERE k = 1").run();
  assert.equal((await get()).body.ledger.invalid_reason, null);
  // (free text in a time column or the kill row's time: null, never echoed; Date.parse alone accepts "ghp_... 9")
  const FREE = "ghp_secrettoken 9";
  assert.ok(Number.isFinite(Date.parse(FREE)));
  db.prepare("UPDATE pr_ledger_c9_head SET invalid_at = ?, updated_at = ? WHERE k = 1").run(FREE, PSQL_ERROR);
  db.prepare("UPDATE main_sync SET synced_at = ? WHERE k = 1").run(FREE);
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('accept_kill', ?)").run(JSON.stringify({ at: FREE, detail: PSQL_SECRET }));
  const text = await (await route.GET(new Request("https://example.test/api/ledger-status"))).text();
  assert.ok(!text.includes("secrettoken") && !text.includes(PSQL_SECRET), text);
  const b = JSON.parse(text);
  assert.equal(b.ledger.invalid_at, null); assert.equal(b.ledger.updated_at, null);
  assert.equal(b.main.synced_at, null);
  assert.deepEqual(b.switches.kill, { present: true, at: null });
  // (the interval vouched for is a time too: free text there reads null and never known)
  db.prepare("UPDATE pr_ledger_c9_head SET from_at = ? WHERE k = 1").run("x " + ISO(-7 * 86_400_000).slice(0, 4) + " 9");
  const lk = (await get()).body.ledger_known;
  assert.equal(lk.known, false); assert.equal(lk.receipts_from, null);
});

test("no torn read: known only with the interval of the same read; the one statement failing reads unreadable", async () => {
  // (a D1 that answers the state statement with the gate open but no interval: never known)
  const row = { k: 1, gen: 7, done_gen: 7, c12_gen: 7, seeded: 1, next_part: null, from_at: null, through_at: null, ls__head: 1, ls__main: 1,
    ls__commit_sha: "a".repeat(40), ls__synced_at: ISO(-1000), ls__observed_at: ISO(-1000), ls__pending: null, ls__known: 1 };
  const fake = (r) => ({ prepare: (sql) => { const st = { bind: () => st, first: async () => { if (/LEFT JOIN pr_ledger_c9_head/.test(sql)) return r; throw new Error("D1_ERROR: x"); },
    all: async () => { throw new Error("D1_ERROR: x"); } }; return st; } });
  globalThis.__env = env(fake(row));
  let b = (await get()).body;
  assert.equal(b.ledger_known.known, false); assert.equal(b.ledger_known.receipts_through, null);
  globalThis.__env = env(fake({ ...row, from_at: ISO(-7 * 86_400_000) }));
  assert.equal((await get()).body.ledger_known.known, false);
  // (with both: known, and the interval shown is the one that read said)
  globalThis.__env = env(fake({ ...row, from_at: ISO(-7 * 86_400_000), through_at: ISO(-60_000) }));
  b = (await get()).body;
  assert.deepEqual(b.ledger_known, { known: true, reason: "ok", receipts_from: ISO(-7 * 86_400_000), receipts_through: ISO(-60_000) });
  assert.deepEqual(b.main, { commit: "a".repeat(40), synced_at: ISO(-1000), observed_at: ISO(-1000), loading: false, usable: true });
  for (const k of Object.keys(b.ledger)) assert.ok(!k.startsWith("ls__"), k);
  // (the gate closed in that read: not known, whatever the interval)
  globalThis.__env = env(fake({ ...row, from_at: ISO(-7 * 86_400_000), through_at: ISO(-60_000), ls__known: 0 }));
  assert.equal((await get()).body.ledger_known.known, false);
  // (no row back, or no answer for the gate: unreadable)
  for (const r of [null, { ...row, ls__known: null }]) {
    globalThis.__env = env(fake(r));
    b = (await get()).body;
    assert.deepEqual(b.ledger_known, { known: false, reason: "unreadable", receipts_from: null, receipts_through: null });
    assert.equal(b.ledger, null); assert.equal(b.main, null);
  }
});

test("cache: 30 s under one key, whatever the query string; the reads run once; recomputed after 30 s", async () => {
  globalThis.__cacheKeys = [];
  const { db, dbx } = await fullDb();
  globalThis.__env = env(dbx);
  await get();
  assert.deepEqual(globalThis.__cacheKeys, [["ledger-status:v1", 30]]);
  globalThis.__realCache = true;
  const realNow = Date.now;
  try {
    SENT.length = 0;
    const r1 = await route.GET(new Request("https://example.test/api/ledger-status?_=1"));
    const b1 = await r1.json();
    const n = SENT.length;
    assert.ok(n > 0);
    assert.equal(r1.headers.get("cache-control"), "public, max-age=30");
    db.prepare("DELETE FROM pr_ledger_c9_head").run();
    for (const q of ["?_=2", "?_=3&x=y", ""]) {
      const r = await route.GET(new Request(`https://example.test/api/ledger-status${q}`));
      assert.deepEqual(await r.json(), b1, q);
    }
    assert.equal(SENT.length, n, "a cached hit ran a read");
    // (30 s later: read again)
    const t0 = realNow();
    Date.now = () => t0 + 31_000;
    const b2 = (await get()).body;
    assert.ok(SENT.length > n);
    assert.equal(b2.ledger, null); assert.equal(b2.ledger_known.reason, "no_head");
  } finally {
    Date.now = realNow;
    globalThis.__realCache = false;
  }
});

test("503 (the computation failed): no-store, CORS kept, no detail", async () => {
  globalThis.__cacheThrow = true;
  const origError = console.error;
  console.error = () => {};
  try {
    const res = await route.GET(new Request("https://example.test/api/ledger-status"));
    assert.equal(res.status, 503);
    assert.equal(res.headers.get("cache-control"), "no-store");
    assert.equal(res.headers.get("access-control-allow-origin"), "*");
    assert.deepEqual(await res.json(), { error: "unavailable" });
  } finally {
    globalThis.__cacheThrow = false;
    console.error = origError;
  }
});

test("GET only: the route exports GET (and its dynamic flag), no other method", () => {
  assert.deepEqual(Object.keys(route).sort(), ["GET", "dynamic"]);
  assert.equal(route.dynamic, "force-dynamic");
  for (const m of ["POST", "PUT", "PATCH", "DELETE", "HEAD", "OPTIONS"]) assert.equal(route[m], undefined);
});
