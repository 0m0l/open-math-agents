// GET /api/ledger-status (app/api/ledger-status/route.ts, lib/ledgerstatus.ts) over real tables (node:sqlite), the
// Worker's env stubbed (cloudflare:workers, read by the real lib/ledgerstatusenv.ts): the head's fields, the switches and
// the kill row, the stored credit check; every table missing reads null and no DDL or write is issued; no secret in the
// answer; GET only.
// Run: node --experimental-strip-types --no-warnings --test tests/ledgerstatus.test.mjs   (Node 22.15+, module.registerHooks)
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";

// every SQL the code under test sends, in order
const SENT = [];
function d1(db) {
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => { SENT.push(sql); return db.prepare(sql).get(...args) ?? null; },
    all: async () => { SENT.push(sql); return { results: db.prepare(sql).all(...args) }; },
    run: async () => { SENT.push(sql); return db.prepare(sql).run(...args); },
    _run: () => { SENT.push(sql); return /^\s*(SELECT|WITH)/i.test(sql) ? { results: db.prepare(sql).all(...args) } : db.prepare(sql).run(...args); },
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
const { ensureAcceptSchema, ensurePrLedgerSchema, resetAcceptSchema, resetPrLedgerSchema, PR_LEDGER_CONTRACT } = await import("../lib/acceptshadow.ts");
const route = await import("../app/api/ledger-status/route.ts");

const SECRETS = ["SECRET-LANE-KEY-0001", "SECRET-OIDC-0002", "SECRET-SYNC-ID-0003", "SECRET-KILL-DETAIL-0004",
  "SECRET-LEASE-0005", "SECRET-CLAIM-0006", "SECRET-HEADCOL-0007", "alice@example.com"];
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

async function fullDb() {
  resetPrLedgerSchema();
  const db = new DatabaseSync(":memory:"), dbx = d1(db);
  await new D1SubmitStore(dbx).init();
  await ensurePrLedgerSchema(dbx);
  db.prepare("DELETE FROM pr_ledger_c9_head").run();
  db.prepare(`INSERT INTO pr_ledger_c9_head (k, gen, next_part, gen_parts, gen_seed, gen_base, done_gen, seeded, through_at, op,
      invalid_reason, invalid_at, updated_at, epoch, from_at, c12_gen) VALUES (1, 7, NULL, 3, 1, NULL, 7, 1, ?, 'op-uuid', NULL, NULL, ?, 1766200000000, ?, 7)`)
    .run(ISO(-60_000), ISO(-30_000), ISO(-7 * 86_400_000));
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('accept_kill', ?)")
    .run(JSON.stringify({ at: ISO(-5_000), seq: 9, why: "runner re-check mismatch", detail: SECRETS[3] }));
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('credit_check_last', ?)")
    .run(JSON.stringify({ updated_at: ISO(-10_000), paths: { ok: 12, bad: 0 }, receipts: [{ seq: 5, ok: true }] }));
  db.prepare("DELETE FROM main_sync").run();
  db.prepare(`INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, gen, load_gen, pending, pending_at, sync_id, seq)
      VALUES (1, ?, ?, ?, 4, 1, NULL, NULL, ?, 3)`).run("a".repeat(40), ISO(-120_000), ISO(-60_000), SECRETS[2]);
  return { db, dbx };
}

test("tables present: the head's fields, the switches, the kill row's time, the credit check and main", async () => {
  const { dbx } = await fullDb();
  globalThis.__env = env(dbx);
  SENT.length = 0;
  const { res, body } = await get();
  assert.equal(res.status, 200);
  assert.equal(res.headers.get("cache-control"), "public, max-age=30");
  assert.ok(Math.abs(Date.parse(body.now) - Date.now()) < 60_000);
  assert.deepEqual(Object.keys(body).sort(), ["credit_check", "ledger", "main", "now", "switches"]);
  const L = body.ledger;
  assert.equal(L.contract, PR_LEDGER_CONTRACT);
  assert.equal(L.epoch, 1766200000000);
  assert.equal(L.gen, 7); assert.equal(L.done_gen, 7); assert.equal(L.c12_gen, 7);
  assert.equal(L.seeded, true); assert.equal(L.seeded_c12, true); assert.equal(L.idle, true);
  assert.equal(L.next_part, null); assert.equal(L.gen_parts, 3);
  assert.equal(L.from_at, ISO(-7 * 86_400_000)); assert.equal(L.through_at, ISO(-60_000)); assert.equal(L.updated_at, ISO(-30_000));
  assert.equal(L.op, "op-uuid"); assert.equal(L.invalid_reason, null); assert.equal(L.invalid_at, null);
  assert.deepEqual(body.switches, { accept_shadow: true, accept_credit: false, kill: { present: true, at: ISO(-5_000) } });
  assert.deepEqual(body.credit_check, { updated_at: ISO(-10_000),
    value: { updated_at: ISO(-10_000), paths: { ok: 12, bad: 0 }, receipts: [{ seq: 5, ok: true }] } });
  assert.deepEqual(body.main, { commit: "a".repeat(40), synced_at: ISO(-120_000), observed_at: ISO(-60_000), loading: false, usable: true });
  // (a few point SELECTs, nothing else)
  assert.ok(SENT.length <= 3, SENT.join("\n"));
  for (const s of SENT) assert.match(s, /^\s*SELECT\b/i);
});

test("the c12 seed not done / a generation in flight / an invalidated head read as such; the kill row absent", async () => {
  const { db, dbx } = await fullDb();
  db.prepare("UPDATE pr_ledger_c9_head SET seeded = 0, c12_gen = 6, gen = 8, next_part = 1, invalid_reason = 'main-rewind', invalid_at = ? WHERE k = 1").run(ISO(-1000));
  db.prepare("DELETE FROM sub_meta WHERE k IN ('accept_kill', 'credit_check_last')").run();
  db.prepare("UPDATE main_sync SET pending = 'b', observed_at = ?").run(ISO(-3 * 3600_000));
  globalThis.__env = env(dbx, { OMA_ACCEPT_SHADOW: "0", OMA_ACCEPT_CREDIT: "1" });
  const { body } = await get();
  assert.equal(body.ledger.seeded, false); assert.equal(body.ledger.seeded_c12, false); assert.equal(body.ledger.idle, false);
  assert.equal(body.ledger.next_part, 1); assert.equal(body.ledger.invalid_reason, "main-rewind");
  assert.deepEqual(body.switches, { accept_shadow: false, accept_credit: true, kill: { present: false, at: null } });
  assert.equal(body.credit_check, null);
  assert.equal(body.main.loading, true); assert.equal(body.main.usable, false);
});

test("tables missing: every D1 part null, no CREATE/ALTER/write issued, nothing created", async () => {
  resetPrLedgerSchema();
  const db = new DatabaseSync(":memory:"), dbx = d1(db);
  globalThis.__env = env(dbx);
  SENT.length = 0;
  const { res, body } = await get();
  assert.equal(res.status, 200);
  assert.equal(body.ledger, null); assert.equal(body.credit_check, null); assert.equal(body.main, null);
  assert.deepEqual(body.switches, { accept_shadow: true, accept_credit: false, kill: null });
  for (const s of SENT) assert.doesNotMatch(s, /\b(CREATE|ALTER|INSERT|UPDATE|DELETE|REPLACE|DROP)\b/i, s);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sqlite_master").get().n, 0);
  // (an old head without the later columns: only the columns that exist are shown)
  db.exec("CREATE TABLE pr_ledger_c9_head (k INTEGER PRIMARY KEY, gen INTEGER NOT NULL, done_gen INTEGER NOT NULL, seeded INTEGER NOT NULL, updated_at TEXT NOT NULL)");
  db.prepare("INSERT INTO pr_ledger_c9_head VALUES (1, 2, 2, 1, ?)").run(ISO(0));
  const { body: b2 } = await get();
  assert.deepEqual(b2.ledger, { gen: 2, done_gen: 2, seeded: true, updated_at: ISO(0), contract: PR_LEDGER_CONTRACT, seeded_c12: false, idle: true });
});

test("no D1 binding: every D1 part null; the switches still answer", async () => {
  globalThis.__env = { OMA_ACCEPT_SHADOW: "1", OMA_ACCEPT_CREDIT: "1" };
  const { res, body } = await get();
  assert.equal(res.status, 200);
  assert.deepEqual({ ...body, now: null }, { now: null, ledger: null, credit_check: null, main: null,
    switches: { accept_shadow: true, accept_credit: true, kill: null } });
});

test("no secret in the answer: no env value, lease, claim, sync id, kill detail or unknown head column", async () => {
  const { db, dbx } = await fullDb();
  db.exec("ALTER TABLE pr_ledger_c9_head ADD COLUMN secret_col TEXT");
  db.prepare("UPDATE pr_ledger_c9_head SET secret_col = ? WHERE k = 1").run(SECRETS[6]);
  resetAcceptSchema(); await ensureAcceptSchema(dbx);
  db.prepare("INSERT INTO sub_path_reserve (path, kind, holder, seq, at, expires_at, op) VALUES ('proofs/a.lean', 'publish', ?, NULL, ?, ?, ?)")
    .run(SECRETS[7], ISO(0), ISO(60_000), SECRETS[4]);
  db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (5, 'sub1', 'claimed', ?, ?, ?)")
    .run(SECRETS[5], ISO(3600_000), ISO(0));
  db.prepare("INSERT OR REPLACE INTO sub_meta (k, v) VALUES ('accept_lease', ?)").run(SECRETS[4]);
  globalThis.__env = env(dbx);
  const text = await (await route.GET(new Request("https://example.test/api/ledger-status"))).text();
  for (const s of SECRETS) assert.ok(!text.includes(s), `leaked ${s}`);
  assert.ok(!/OMA_|GITHUB|TOKEN|lane/i.test(text), text);
  assert.ok(!("secret_col" in JSON.parse(text).ledger));
});

test("a stored credit check that is not JSON, not an object or too large is reported as such, never thrown", async () => {
  const { db, dbx } = await fullDb();
  globalThis.__env = env(dbx);
  db.prepare("UPDATE sub_meta SET v = 'not json' WHERE k = 'credit_check_last'").run();
  assert.deepEqual((await get()).body.credit_check, { updated_at: null, value: { error: "unparsable" } });
  db.prepare("UPDATE sub_meta SET v = '[1,2]' WHERE k = 'credit_check_last'").run();
  assert.deepEqual((await get()).body.credit_check, { updated_at: null, value: [1, 2] });
  db.prepare("UPDATE sub_meta SET v = ? WHERE k = 'credit_check_last'").run(JSON.stringify({ at: ISO(-1), pad: "x".repeat(70_000) }));
  const big = (await get()).body.credit_check;
  assert.equal(big.updated_at, null); assert.equal(big.value.error, "too_large");
  db.prepare("UPDATE sub_meta SET v = 'not json' WHERE k = 'accept_kill'").run();
  assert.deepEqual((await get()).body.switches.kill, { present: true, at: null });
});

test("GET only: the route exports GET (and its dynamic flag), no other method", () => {
  assert.deepEqual(Object.keys(route).sort(), ["GET", "dynamic"]);
  assert.equal(route.dynamic, "force-dynamic");
  for (const m of ["POST", "PUT", "PATCH", "DELETE", "HEAD", "OPTIONS"]) assert.equal(route[m], undefined);
});
