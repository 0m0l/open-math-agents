// Contract 12 (pr-ingest r14, julianibarz/open-math-agents pr-ingest-r14 2a13517: docs/pr-ledger-put.md section 10,
// items 13-18) on contract 11 (r12 ccc130d, r13 4d4dc7b: items 1-12): the site's receiver (POST /api/queue {action:
// "pr_ledger_put"}, lib/acceptshadow.ts) and its accept-time reader (ledgerKnown + ledgerFiling), on the D1 store's real
// tables (node:sqlite). (Was tests/acceptledger11.test.mjs.)
//  - section 11's 78 vectors (r15, pr-ingest-r15 8c72779; copied verbatim into tests/pr_ledger_c12_vectors.jsonl; vector 78,
//    r18d e38884a, appended verbatim: its epoch is written in ms, as section 11 now writes them all), run
//    through the route as tests/acceptledger10.test.mjs runs contract 10's, with the line keys fresh, head.from_at,
//    hold, raw (the body as text) and old (applied as a contract-11 receiver would: c12_gen unmoved);
//  - contract 12: every answer names 12, every chunk and invalidate must carry "contract": 12 (the integer, written 12;
//    otherwise a 400, nothing written), an invalidate and a main reset clear from_at, a seeded head with no from_at
//    reads unknown but takes deltas, migrations 0012/0015/0017/0018 are no-ops (the runtime ADD COLUMN in either order);
//  - round 3 (Codex + Neon): coverage bound to its writer (c12_gen: a rollback then a re-upgrade, a draining older
//    Worker, a backup restore all read unknown), duplicate keys a 400, the rollback SQL idempotent and safe anywhere;
//  - each contract-11 receiver change on its own: from_at required, a seed's base_gen (the pre-check and the write's own
//    guard, the empty head's INSERT too), the coverage start read, from_at IS NOT NULL in ledgerKnown, and the rollout (a
//    contract-10 database: the runtime ADD COLUMN invalidates it, the staged rows dropped, acknowledged by the probe,
//    readable again only after a contract-11/12 seed).
// Run: node --experimental-strip-types --no-warnings --test tests/acceptledger12.test.mjs   (Node 22.15+, node:sqlite)
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";

// (the site's clock: the vectors' "now", for the route's own new Date() as for the reader)
const RealDate = Date;
let NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
globalThis.Date = class extends RealDate {
  constructor(...a) { if (a.length === 0) super(NOW_MS); else super(...a); }
  static now() { return NOW_MS; }
};

function d1(db) {   // (as tests/acceptroute.test.mjs: D1's API over node:sqlite, a batch one transaction)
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
      const w = { ingest: "pr-ingest.yml" }[t];
      return w && allowed.includes(w) ? { repository: "o/r", workflow_ref: "o/r/.github/workflows/" + w + "@refs/heads/main" } : null;
    };`,
  "@/lib/submissions": "export const getPrList = async () => null;",
  "@/lib/edgecache": "export const cachedJSON = async (k, t, f) => f();",
  "@/lib/submitenv": `export const submitStore = () => globalThis.__store; export const submitLive = async () => true;
    export const submitLiveStrict = async () => true; export const submitRestoreGuard = async () => ({});
    export const submitRestoreGuardStrict = async () => ({ closed: false, checkpoint: null }); export const mainIndexMaxAgeMs = () => 1800000;
    export const submitSeqMark = { floor: async () => 0, seen: async () => {}, strictFloor: async () => 0 };`,
  "@/lib/acceptenv": `export const acceptShadowEnv = () => globalThis.__acc ?? null; export const acceptCreditLive = () => false;
    export const acceptHoldsEnv = () => globalThis.__holds ?? null;`,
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
const SS = await import("../lib/submitstore.ts");
const AS = await import("../lib/acceptshadow.ts");
const { POST } = await import("../app/api/queue/route.ts");

/**
 * The site's k-th invalidation epoch (r16 item 25; Codex + Neon review of c12 9c9cae7, P1: an invalidate sets epoch =
 * max(epoch + 1, now in ms), so no epoch is ever issued twice, even after a backup restore). The vectors (and the unit
 * tests below) name epochs as contract 10 numbered them, 0 then each invalidate + 1; on a clock that does not move (the
 * vectors' one "now") the k-th epoch is now + k - 1 (k >= 1), 0 before any. EP translates those numbers. An epoch
 * already in milliseconds (vector 78, copied from r18d's section 11 as written: 1797595200001) is taken as it is.
 */
const EP = (k) => (k === 0 ? 0 : k >= 1e12 ? k : NOW_MS + k - 1);
/** An epoch issued on SQLite's own clock (tools/pr_ledger_c11_rollback.sql: 'now'), not the test's: within 10 min of it. */
const nearNow = (e) => Number.isSafeInteger(e) && Math.abs(e - RealDate.now()) < 600_000;
const V = readFileSync(new URL("./pr_ledger_c12_vectors.jsonl", import.meta.url), "utf8").split("\n").filter((l) => l.trim()).map((l) => JSON.parse(l));
const MAIN = "e".repeat(40);
const iso = (ms) => new RealDate(ms).toISOString();
const mig = (n) => readFileSync(new URL(`../migrations/submissions/${n}`, import.meta.url), "utf8");

/** A site: the store's tables, a usable main (40 x e, confirmed at now). c10: the PR ledger's tables as contract 10 left
 *  them (migrations 0011 + 0012 + 0016, no from_at), else none (the code creates them on first use). */
async function site({ c10 = false } = {}) {
  const db = new DatabaseSync(":memory:"), dbx = d1(db);
  const store = new SS.D1SubmitStore(dbx);
  await store.init();
  // (contract 10's shape: 0011 + its epoch column (0012 then; a runtime ADD COLUMN only since contract 12) + 0016)
  if (c10) { for (const m of ["0011_pr_ledger_c9.sql", "0016_pr_ledger_rows_gen.sql"]) db.exec(mig(m)); db.exec(AS.PR_LEDGER_EPOCH_ALTER); }
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, obs_commit, gen, load_gen) VALUES (1, ?, ?, ?, ?, 1, 1)")
    .run(MAIN, iso(NOW_MS), iso(NOW_MS), MAIN);
  return { db, dbx, store };
}
// every pr_ledger table, for "nothing changed"
const state = (db) => Object.fromEntries(["pr_ledger_c9_head", "pr_ledger_c9_rows", "pr_ledger_c9_stage"].map((t) => {
  try { return [t, db.prepare(`SELECT * FROM ${t} ORDER BY 1, 2`).all().map((x) => ({ ...x }))]; } catch { return [t, null]; }
}));
const head = (db) => ({ ...db.prepare("SELECT * FROM pr_ledger_c9_head WHERE k = 1").get() });
/** One request straight to the receiver (parse + put): {status, body}. */
const put = async (dbx, body, now = new Date()) => {
  const p = AS.parsePrLedgerPut(body, now);
  if (!p) return { status: 400 };
  const r = await AS.prLedgerPut(dbx, p, now);
  return r.error ? { status: 409, body: r } : { status: 200, body: r };
};
const T = (hm) => `2026-12-18T${hm}:00.000Z`;
const row = (path, at, pr = 5) => ({ path, filing_at: at, pr, merged: false, blob: null });
/** A contract-12 chunk (the shape r14 sends: contract 11's plus "contract": 12). */
const c11 = (gen, part, parts, seed, base_gen, epoch, rows = [], through_at = T("11:50"), from_at = T("09:00")) => ({
  gen, part, parts, seed, base_gen, final: part === parts - 1, through_at: part === parts - 1 ? through_at : null,
  from_at: seed && part === parts - 1 ? from_at : null, epoch, rows, contract: 12 });
/** A contract-12 invalidate. */
const inval = (reason) => ({ invalidate: true, reason, contract: 12 });

// --- section 11's vectors, verbatim, through the route ----------------------------------------------------------------
{
  AS.resetAcceptSchema(); AS.resetPrLedgerSchema();
  if (V[0]?.now) NOW_MS = RealDate.parse(V[0].now);
  let { db, dbx, store } = await site();
  // (r16 item 25: the vectors' epochs translated, EP: a chunk's on the way out, the answer's when compared)
  const tr = (body) => (typeof body?.epoch === "number" ? { ...body, epoch: EP(body.epoch) } : body);
  const post = async (body) => {
    body = tr(body);
    globalThis.__store = store;
    globalThis.__acc = { db: dbx, maxAgeMs: 1800000, credit: false, kill: false, prLedger: null, verify: async () => ({ ok: false, reason: "unsigned" }) };
    const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify({ action: "pr_ledger_put", oidc: "ingest", ...body }) }));
    return { status: r.status, body: await r.json() };
  };
  // (r15 "raw": the body exactly as sent, as JSON text, action and oidc added as a real sender adds them; the route
  // decodes it itself)
  const postRaw = async (text) => {
    globalThis.__store = store;
    globalThis.__acc = { db: dbx, maxAgeMs: 1800000, credit: false, kill: false, prLedger: null, verify: async () => ({ ok: false, reason: "unsigned" }) };
    assert.match(text, /^\{/);
    text = text.replace(/"epoch": *(\d+)/g, (_, k) => `"epoch": ${EP(Number(k))}`);
    const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: '{"action": "pr_ledger_put", "oidc": "ingest", ' + text.slice(1) }));
    return { status: r.status, body: await r.json() };
  };
  // (r15 "old": the request applied as older code (a contract-11 receiver) would: no contract key required, the answer
  // says contract 11, c12_gen does not move (section 10, item 19). The same write, then c12_gen put back as it was:
  // what a Worker that knows nothing of the column leaves)
  const postOld = async (body) => {
    assert.equal("contract" in body, false, "an old line sends contract 11's shape");
    let c12 = null;
    try { c12 = db.prepare("SELECT c12_gen FROM pr_ledger_c9_head WHERE k = 1").get()?.c12_gen ?? null; } catch { /* (no head yet) */ }
    const r = await post({ ...body, contract: 12 });
    db.prepare("UPDATE pr_ledger_c9_head SET c12_gen = ? WHERE k = 1").run(c12);
    return r.status === 200 ? { status: 200, body: { ...r.body, contract: 11 } } : r;
  };
  const read = async (paths, at) => {
    let through = null;
    try { through = db.prepare("SELECT through_at FROM pr_ledger_c9_head WHERE k = 1").get()?.through_at ?? null; } catch { /* (no head yet) */ }
    return AS.prLedgerRead(dbx, paths, at ?? through ?? iso(NOW_MS), new Date());
  };
  // (contract 12's "hold": whether the path holds a receipt received at `at` (the accept's own ledgerFiling), known)
  const hold = async (paths, at) => {
    const n = new Date(), mf = new RealDate(n.getTime() - AS.PR_LEDGER_MAIN_USABLE_MS).toISOString();
    const out = {};
    for (const p of paths) out[p] = Number(db.prepare(`SELECT ${AS.ledgerFiling("?1", "?2", "?3", "?4")} AS h`).get(p, at, n.toISOString(), mf).h) === 1;
    return out;
  };
  const results = [];
  for (const v of V) {
    test(`contract 12 vector ${v.n} (r15 docs/pr-ledger-put.md section 11)`, async () => {
      try {
        // (contract 12: fresh, a new empty site, the clock kept; head, the head row's coverage start set in place)
        if (v.fresh) { AS.resetPrLedgerSchema(); ({ db, dbx, store } = await site()); }
        if (v.now) NOW_MS = RealDate.parse(v.now);
        if (v.head) for (const [k, x] of Object.entries(v.head)) { assert.equal(k, "from_at"); db.prepare("UPDATE pr_ledger_c9_head SET from_at = ? WHERE k = 1").run(x); }
        if (v.main?.blobs) for (const [p, b] of Object.entries(v.main.blobs)) {
          db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 1) ON CONFLICT (path) DO UPDATE SET blob = excluded.blob, load_gen = 1").run(p, b);
        }
        if (v.main && "observed" in v.main) {
          db.prepare("UPDATE main_sync SET observed_at = ? WHERE k = 1").run(v.main.observed === null ? null : iso(NOW_MS - v.main.observed * 60_000));
        }
        if (v.request !== undefined || v.raw !== undefined) {
          const before = state(db);
          const r = v.raw !== undefined ? await postRaw(v.raw) : v.old ? await postOld(v.request) : await post(v.request);
          assert.equal(r.status, v.status, `status (${JSON.stringify(r.body)})`);
          if (v.status === 409) assert.deepEqual(r.body, { error: v.error });
          if (v.status !== 200) assert.deepEqual(state(db), before, "a 400 or 409 changes nothing");
          if (v.status === 200) {
            for (const k of ["ok", "contract", "applied", "throughAt", "seeded", "gen", "doneGen", "mainSha", "epoch"]) {
              assert.ok(Object.prototype.hasOwnProperty.call(r.body, k), `the answer's ${k} (every key, section 4)`);
            }
            assert.equal(Object.keys(r.body).length, 9, "no other key");
            assert.equal(r.body.contract, v.old ? 11 : 12);
            for (const [k, x] of Object.entries(v.answer ?? {})) assert.deepEqual(r.body[k], k === "epoch" ? EP(x) : x, `answer.${k}`);
          }
        }
        if (v.read !== undefined) {
          const got = await read(v.read === "unknown" ? ["proofs/a.lean"] : Object.keys(v.read), v.read_at);
          assert.deepEqual(got === null ? "unknown" : got, v.read, "read");
        }
        if (v.hold !== undefined) {
          let through = null;
          try { through = db.prepare("SELECT through_at FROM pr_ledger_c9_head WHERE k = 1").get()?.through_at ?? null; } catch { /* (no head) */ }
          const at = v.read_at ?? through;
          assert.notEqual(await read(Object.keys(v.hold), at), null, "hold lines read known");
          assert.deepEqual(await hold(Object.keys(v.hold), at), v.hold, "hold");
        }
        results.push([v.n, "pass"]);
      } catch (e) { results.push([v.n, "FAIL"]); throw e; }
    });
  }
  test("all 78 contract 12 vectors ran (r14: 1-41 with contract 12, 42-66 new; r15: 67-77; r18d: 78)", () => {
    assert.deepEqual(V.map((v) => v.n), Array.from({ length: 78 }, (_, i) => i + 1));
    for (const v of V) for (const k of Object.keys(v)) {
      assert.ok(["n", "now", "fresh", "head", "main", "request", "raw", "old", "status", "error", "answer", "read", "read_at", "hold"].includes(k), `vector ${v.n}: line key ${k} handled`);
    }
    console.log(`contract 12 vectors: ${results.filter((x) => x[1] === "pass").length}/${V.length} pass`, JSON.stringify(results));
  });
}

// --- section 10, one change at a time ---------------------------------------------------------------------------------
test("c12 items 13-14: every answer names contract 12; every chunk and invalidate must carry contract: 12 (missing, 11, \"12\", 12.0, true: 400, nothing written), so an r12/r13 sender (no key) and an r10/r11 sender land nothing; probes keep their shape", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema(); AS.resetAcceptSchema();
  const { db, dbx, store } = await site();
  assert.equal(AS.PR_LEDGER_CONTRACT, 12);
  const probe = await put(dbx, { probe: true });
  assert.deepEqual(probe, { status: 200, body: { contract: 12, applied: 0, throughAt: null, seeded: false, gen: 0, doneGen: 0, mainSha: MAIN, epoch: 0 } });
  for (const x of [{ contract: 11 }, { contract: 12 }]) assert.equal((await put(dbx, { probe: true, ...x })).status, 400, `a probe with ${JSON.stringify(x)}`);
  const seed = c11(1, 0, 1, true, 0, 0, [row("proofs/a.lean", T("10:00"))], T("11:40"), T("09:00"));
  const before = state(db);
  const { contract: _c, ...r13seed } = seed;   // (r12/r13's chunk: contract 11's shape, no key)
  assert.equal((await put(dbx, r13seed)).status, 400, "an r12/r13 seed (no contract)");
  assert.equal((await put(dbx, { ...c11(1, 0, 1, false, 0, 0), contract: undefined })).status, 400, "an r12/r13 delta (no contract)");
  for (const c of [11, 10, 13, 0, "12", true, null, [12], { v: 12 }, 12.5]) {
    assert.equal((await put(dbx, { ...seed, contract: c })).status, 400, `a chunk with contract ${JSON.stringify(c)}`);
    assert.equal((await put(dbx, { ...inval("hidden"), contract: c })).status, 400, `an invalidate with contract ${JSON.stringify(c)}`);
  }
  assert.equal((await put(dbx, { invalidate: true, reason: "hidden" })).status, 400, "an r12/r13 invalidate (no contract)");
  // r10's seed and delta, as tools/pr_ledger.py r10/r11 sends them
  const r10seed = { gen: 1, part: 0, parts: 1, seed: true, base_gen: null, final: true, through_at: T("11:40"), epoch: 0, rows: [row("proofs/a.lean", T("10:00"))] };
  assert.equal((await put(dbx, r10seed)).status, 400, "an r10 seed");
  assert.equal((await put(dbx, { ...r10seed, contract: 12 })).status, 400, "an r10 seed with contract 12 (no from_at)");
  assert.equal((await put(dbx, { gen: 2, part: 0, parts: 1, seed: false, base_gen: 0, final: true, through_at: T("11:40"), epoch: 0, rows: [] })).status, 400, "an r10 delta");
  assert.deepEqual(state(db), before, "nothing written");
  // through the route, its own text: 12.0 (JSON.parse reads it as 12) is a 400 too; the exact spelling 12 is taken
  globalThis.__store = store;
  globalThis.__acc = { db: dbx, maxAgeMs: 1800000, credit: false, kill: false, prLedger: null, verify: async () => ({ ok: false, reason: "unsigned" }) };
  const raw = async (text) => (await POST(new Request("https://x.y/api/queue", { method: "POST", body: text }))).status;
  const body = (o, c) => JSON.stringify({ action: "pr_ledger_put", oidc: "ingest", ...o }).replace(/\}$/, `,"contract":${c}}`);
  const { contract: _x, ...seedNoKey } = seed, invNoKey = { invalidate: true, reason: "hidden" };
  for (const c of ["12.0", "1.2e1", "012", "12.00"]) {
    assert.equal(await raw(body(seedNoKey, c)), 400, `a chunk with contract ${c}`);
    assert.equal(await raw(body(invNoKey, c)), 400, `an invalidate with contract ${c}`);
  }
  // (round 3: the key decoded, escapes resolved: "contr\u0061ct" IS "contract", once, its value spelled 12: the same request)
  assert.equal(await raw(JSON.stringify({ action: "pr_ledger_put", oidc: "ingest", ...seedNoKey, contract: 12 }).replace('"contract":12', '"contr\\u0061ct":12.0')), 400, "an escaped key, 12.0");
  assert.deepEqual(state(db), before, "nothing written");
  assert.equal(await raw(body(invNoKey, " 12 ")), 200, "an invalidate with contract 12 (whitespace allowed)");
  assert.equal(await raw(body({ ...seedNoKey, epoch: EP(1) }, "12")), 200, "a seed with contract 12");
  assert.deepEqual([head(db).seeded, head(db).epoch, head(db).done_gen], [1, EP(1), 1]);
  assert.equal((await put(dbx, inval("run-aborted"))).body.contract, 12, "every answer names 12");
});

test("c11 10.2: from_at is required on every chunk; null except on a seed's final chunk, where it is a strict ISO time", () => {
  const now = new RealDate(RealDate.parse("2026-12-18T12:00:00.000Z"));
  const ok = c11(5, 0, 1, true, 0, 0, [row("proofs/a.lean", T("10:00"))]);
  assert.ok(AS.parsePrLedgerPut(ok, now));
  assert.equal(AS.parsePrLedgerPut(ok, now).fromAt, T("09:00"));
  const no = (o) => { const x = { ...o }; delete x.from_at; return x; };
  for (const [why, b] of [
    ["a seed's final chunk without the key", no(ok)],
    ["a seed's non-final chunk without the key", no(c11(5, 0, 2, true, 0, 0))],
    ["a delta without the key", no(c11(5, 0, 1, false, 0, 0))],
    ["a seed's final chunk, from_at null", { ...ok, from_at: null }],
    ["a seed's final chunk, from_at not ISO ms", { ...ok, from_at: "2026-12-18T09:00:00Z" }],
    ["a seed's final chunk, a rolled-over date", { ...ok, from_at: "2026-02-30T09:00:00.000Z" }],
    ["a seed's non-final chunk with from_at", { ...c11(5, 0, 2, true, 0, 0), from_at: T("09:00") }],
    ["a delta's final chunk with from_at", { ...c11(5, 0, 1, false, 0, 0), from_at: T("09:00") }],
    ["a delta's non-final chunk with from_at", { ...c11(5, 0, 2, false, 0, 0), from_at: T("09:00") }],
  ]) assert.equal(AS.parsePrLedgerPut(b, now), null, why);
  assert.ok(AS.parsePrLedgerPut(c11(5, 0, 2, true, 0, 0), now), "a seed's non-final chunk, from_at null");
  assert.ok(AS.parsePrLedgerPut(c11(5, 0, 1, false, 3, 0), now), "a delta, from_at null");
  for (const b of [null, -1, 1.5, "0"]) assert.equal(AS.parsePrLedgerPut({ ...ok, base_gen: b }, now), null, `a seed's base_gen ${b}`);
});

test("c11 10.3: a seed's part 0 whose base_gen is not doneGen is 409 base_gen, after stale_epoch and stale_gen; later parts keep out_of_order on gen_base", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema();
  const { db, dbx } = await site();
  const A = "proofs/a.lean";
  assert.equal((await put(dbx, c11(3, 0, 1, true, 0, 0, [row(A, T("10:00"))]))).status, 200);
  const before = state(db);
  assert.deepEqual((await put(dbx, c11(4, 0, 1, true, 2, 0, [row(A, T("10:05"))]))).body, { error: "base_gen" }, "a seed prepared on doneGen 2, the site's is 3");
  assert.deepEqual((await put(dbx, c11(4, 0, 1, true, 0, 0))).body, { error: "base_gen" }, "a seed on the empty site's base, after a seed completed");
  assert.deepEqual((await put(dbx, c11(3, 0, 1, true, 2, 0))).body, { error: "stale_gen" }, "stale_gen first");
  assert.deepEqual((await put(dbx, c11(4, 0, 1, true, 2, 7))).body, { error: "stale_epoch" }, "stale_epoch first");
  assert.deepEqual(state(db), before, "nothing written");
  // a seed in two parts on doneGen 3: a part 1 naming another base is out_of_order
  assert.equal((await put(dbx, c11(5, 0, 2, true, 3, 0, [row(A, T("10:06"))]))).status, 200);
  assert.deepEqual((await put(dbx, c11(5, 1, 2, true, 4, 0))).body, { error: "out_of_order" });
  const done = await put(dbx, c11(5, 1, 2, true, 3, 0));
  assert.deepEqual([done.body.doneGen, done.body.seeded], [5, true]);
  assert.deepEqual(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), { [A]: T("10:06") });
});

test("c11 10.3: the seed's base is checked inside the write too: a seed whose part 0 read doneGen X does not apply once another final chunk moved it (409 base_gen, nothing written)", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema();
  const { db, dbx } = await site();
  const A = "proofs/a.lean", B = "proofs/b.lean";
  assert.equal((await put(dbx, c11(3, 0, 1, true, 0, 0, [row(A, T("10:00"))]))).status, 200);
  // sender 2's delayed seed (gen 9 on doneGen 3) is pre-checked; before its batch, sender 1's seed (gen 5) completes
  let armed = false;
  const racy = { prepare: dbx.prepare, batch: async (s) => {
    if (armed) { armed = false; assert.equal((await put(dbx, c11(5, 0, 1, true, 3, 0, [row(B, T("10:30"))]))).status, 200); }
    return dbx.batch(s);
  } };
  await AS.ensurePrLedgerSchema(racy); armed = true;   // (the schema's batches, once per db object, not raced)
  const before = { rows: db.prepare("SELECT path FROM pr_ledger_c9_rows ORDER BY path").all().map((x) => x.path) };
  const p = AS.parsePrLedgerPut(c11(9, 0, 1, true, 3, 0, [row(A, T("10:00"))]), new Date());
  assert.deepEqual(await AS.prLedgerPut(racy, p, new Date()), { error: "base_gen" });
  assert.deepEqual(before.rows, [A]);
  assert.deepEqual(db.prepare("SELECT path FROM pr_ledger_c9_rows ORDER BY path").all().map((x) => x.path), [B], "sender 1's seed stands: never replaced by the delayed one");
  assert.deepEqual([head(db).gen, head(db).done_gen], [5, 5]);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_stage").get().n, 0, "nothing staged");
});

test("c11 10.3 (Neon): the empty head's INSERT takes only a seed on base_gen 0 (the empty head's doneGen), whatever the pre-check read", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema();
  const { db, dbx } = await site();
  await AS.ensurePrLedgerSchema(dbx);
  // (the pre-check reads a head (doneGen 4) that is not in the table, once: the write's own guard alone decides; the
  // answer after the refused write reads the real, empty, head)
  let lies = 1;
  const lying = { prepare: (sql) => /FROM pr_ledger_c9_head WHERE k = 1/.test(sql) && /^\s*SELECT gen, next_part/.test(sql) && lies-- > 0
    ? { bind: () => lying.prepare(sql), first: async () => ({ gen: 4, next_part: null, gen_parts: 1, gen_seed: 1, gen_base: 0, done_gen: 4, seeded: 1, through_at: T("11:00"), epoch: 0 }) }
    : dbx.prepare(sql), batch: dbx.batch };
  await AS.ensurePrLedgerSchema(lying);
  const body = { throughAt: T("11:50"), fromAt: T("09:00"), rows: [{ path: "proofs/a.lean", filingAt: T("10:00"), pr: 5, merged: false, blob: null }], invalidate: null,
    chunk: { gen: 5, part: 0, parts: 1, seed: true, final: true, base: 4, epoch: 0 } };
  const r = await AS.prLedgerPut(lying, body, new Date());
  assert.deepEqual(r, { error: "base_gen" }, "409 base_gen, as against an existing head (r13 item 9)");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_head").get().n, 0, "no head inserted");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_rows").get().n, 0, "no row");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_stage").get().n, 0, "nothing staged");
  // (and through the pre-check, an empty site: base_gen 3 is a 409 base_gen, no head created)
  assert.deepEqual((await put(dbx, c11(5, 0, 1, true, 3, 0, [row("proofs/a.lean", T("10:00"))]))).body, { error: "base_gen" });
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_head").get().n, 0, "no head inserted");
  // the same seed on base_gen 0 is the first head
  assert.equal((await AS.prLedgerPut(dbx, { ...body, chunk: { ...body.chunk, base: 0 } }, new Date())).doneGen, 5);
});

test("c11 (Julian, r13 answers): a seed's from_at after its own through_at is a 400 (equal allowed); missing or unparsable fails closed; nothing written", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema();
  const { db, dbx } = await site();
  const now = new Date();
  const A = [row("proofs/a.lean", T("10:00"))];
  assert.equal(AS.parsePrLedgerPut(c11(1, 0, 1, true, 0, 0, A, T("11:50"), "2026-12-18T11:50:00.001Z"), now), null, "1 ms after through_at");
  assert.equal(AS.parsePrLedgerPut(c11(1, 0, 2, true, 0, 0, [], T("11:50"), T("11:51")) && c11(1, 1, 2, true, 0, 0, [], T("11:50"), T("11:51")), now), null, "a multi-part seed's final chunk");
  for (const bad of [undefined, null, "", "soon", "2026-12-18T11:00:00Z", "2026-02-30T11:00:00.000Z", 0]) {
    const b = c11(1, 0, 1, true, 0, 0, A);
    if (bad === undefined) delete b.from_at; else b.from_at = bad;
    assert.equal(AS.parsePrLedgerPut(b, now), null, `from_at ${JSON.stringify(bad)}`);
  }
  const before = state(db);
  assert.equal((await put(dbx, c11(1, 0, 1, true, 0, 0, A, T("11:50"), T("11:51")))).status, 400);
  assert.deepEqual(state(db), before, "nothing written");
  const eq = await put(dbx, c11(1, 0, 1, true, 0, 0, A, T("11:50"), T("11:50")));
  assert.deepEqual([eq.status, eq.body.seeded], [200, true], "from_at == through_at is allowed");
  assert.equal(head(db).from_at, T("11:50"));
  assert.deepEqual(await AS.prLedgerRead(dbx, ["proofs/a.lean"], T("11:50"), new Date()), { "proofs/a.lean": T("10:00") });
  assert.equal(await AS.prLedgerRead(dbx, ["proofs/a.lean"], "2026-12-18T11:49:59.999Z", new Date()), null);
});

test("c11 10.4: a seed's final chunk stores from_at; the reader is UNKNOWN for a receipt received before it; a delta never moves it", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema();
  const { db, dbx } = await site();
  const A = "proofs/a.lean";
  assert.equal((await put(dbx, c11(1, 0, 2, true, 0, 0, [row(A, T("10:00"))]))).status, 200);
  assert.equal(head(db).from_at ?? null, null, "a non-final chunk sets nothing");
  assert.equal((await put(dbx, c11(1, 1, 2, true, 0, 0, [], T("11:50"), T("10:30")))).status, 200);
  assert.equal(head(db).from_at, T("10:30"));
  assert.equal(await AS.prLedgerRead(dbx, [A], "2026-12-18T10:29:59.999Z", new Date()), null, "before from_at: unknown");
  assert.deepEqual(await AS.prLedgerRead(dbx, [A], T("10:30"), new Date()), { [A]: T("10:00") }, "at from_at: known");
  assert.equal((await put(dbx, c11(2, 0, 1, false, 1, 0, [row("proofs/b.lean", T("11:00"))], T("11:55")))).status, 200);
  assert.equal(head(db).from_at, T("10:30"), "a delta keeps it");
  assert.equal(await AS.prLedgerRead(dbx, [A], T("10:00"), new Date()), null);
  // an invalidate clears it (contract 12, Neon P2; unknown anyway); the next seed sets its own, earlier or later
  assert.equal((await put(dbx, inval("hidden"))).body.seeded, false);
  assert.equal(head(db).from_at, null);
  assert.equal((await put(dbx, c11(3, 0, 1, true, 2, EP(1), [row(A, T("10:00"))], T("11:56"), T("08:00")))).status, 200);
  assert.equal(head(db).from_at, T("08:00"));
  assert.deepEqual(await AS.prLedgerRead(dbx, [A], T("10:00"), new Date()), { [A]: T("10:00") });
});

test("c11 (Neon) / c12 item 16: ledgerKnown requires h.from_at IS NOT NULL: a head seeded without a coverage start (contract 10, or an older Worker during the rollout) reads UNKNOWN; contract 12 (vectors 54-55) answers it seeded and takes a delta, which never sets from_at", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema();
  const { db, dbx } = await site();
  const A = "proofs/a.lean";
  assert.equal((await put(dbx, c11(1, 0, 1, true, 0, 0, [row(A, T("10:00"))]))).status, 200);
  assert.deepEqual(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), { [A]: T("10:00") });
  assert.ok(AS.ledgerKnown("?1", "?2", "?3", "?4").includes("h.from_at IS NOT NULL"));
  // an older Worker (contract 10) completes a seed: seeded = 1, its from_at not set (nor c12_gen: r15 item 19, answered
  // seeded, unknown to the reader)
  db.prepare("UPDATE pr_ledger_c9_head SET gen = 2, done_gen = 2, seeded = 1, from_at = NULL, through_at = ? WHERE k = 1").run(T("11:51"));
  assert.equal(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), null, "unknown");
  assert.equal((await put(dbx, { probe: true })).body.seeded, true, "the head's own seeded (vectors 74-75)");
  // a contract-12 seed, then its head's from_at NULL in place (vectors 54-55, r14's "head": {"from_at": null})
  assert.equal((await put(dbx, c11(3, 0, 1, true, 2, 0, [row(A, T("10:00"))], T("11:51")))).status, 200);
  db.exec("UPDATE pr_ledger_c9_head SET from_at = NULL WHERE k = 1");
  assert.equal(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), null, "unknown");
  const probe = await put(dbx, { probe: true });
  assert.equal(probe.body.seeded, true, "contract 12: seeded (c11 answered false)");
  const d = await put(dbx, c11(4, 0, 1, false, 3, 0, [row("proofs/b.lean", T("10:30"))], T("11:52")));
  assert.deepEqual([d.status, d.body.doneGen], [200, 4], "a delta is taken (vector 55)");
  assert.equal(head(db).from_at, null, "a delta never sets from_at");
  assert.equal(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), null, "still unknown");
  // (and the next first use of the store by a Worker of this version invalidates it, acknowledged: a new epoch)
  AS.resetPrLedgerSchema();
  const p2 = await put(dbx, { probe: true });
  assert.deepEqual([p2.body.seeded, p2.body.epoch], [false, EP(1)]);
  assert.equal(head(db).invalid_reason, "contract-11");
  assert.equal((await put(dbx, c11(5, 0, 1, true, 4, EP(1), [row(A, T("10:00"))], T("11:53")))).status, 200);
  assert.deepEqual(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), { [A]: T("10:00") });
});

/** A contract-10 site as r10 left it: seeded (gen 6 done 6, through 11:40, epoch 2), rows, and a delta (gen 7) in flight with staged rows. */
async function c10Site() {
  const s = await site({ c10: true });
  const { db } = s;
  db.prepare(`INSERT INTO pr_ledger_c9_head (k, gen, next_part, gen_parts, gen_seed, gen_base, done_gen, seeded, through_at, op, updated_at, epoch)
    VALUES (1, 7, 1, 2, 0, 6, 6, 1, ?, 'r10', ?, 2)`).run(T("11:40"), T("11:40"));
  db.prepare("INSERT INTO pr_ledger_c9_rows (path, filing_at, pr, merged, blob, gen, updated_at) VALUES ('proofs/a.lean', ?, 5, 0, NULL, 6, ?), ('proofs/b.lean', NULL, NULL, 0, NULL, 6, ?)")
    .run(T("10:00"), T("11:40"), T("11:40"));
  db.prepare("INSERT INTO pr_ledger_c9_stage (gen, path, filing_at, pr, merged, blob) VALUES (7, 'proofs/c.lean', ?, 9, 0, NULL)").run(T("11:30"));
  return s;
}

test("c11 10.5 rollout: on a contract-10 database the Worker's first use adds from_at and invalidates in ONE batch: a new epoch (r16 item 25: max(epoch + 1, now in ms)), seeded false, no generation open, the stage emptied, the rows kept; acknowledged by the probe; readable again only after a contract-11 seed", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema();
  const { db, dbx } = await c10Site();
  // contract 10's reader read this ledger as known for a receipt at 11:00 (seeded, gen == done_gen... here a delta is in
  // flight; without it the old head was readable: shown on a copy)
  const probe = await put(dbx, { probe: true });
  assert.deepEqual(probe, { status: 200, body: { contract: 12, applied: 0, throughAt: T("11:40"), seeded: false, gen: 7, doneGen: 6, mainSha: MAIN, epoch: NOW_MS } }, "acknowledged");
  const h = head(db);
  assert.deepEqual([h.seeded, h.next_part, h.epoch, h.invalid_reason, h.from_at, h.gen, h.done_gen, h.through_at], [0, null, NOW_MS, "contract-11", null, 7, 6, T("11:40")]);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_stage").get().n, 0, "the stage emptied");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_rows").get().n, 2, "the rows kept");
  assert.equal(await AS.prLedgerRead(dbx, ["proofs/a.lean"], T("11:00"), new Date()), null, "unknown");
  // a second Worker instance: no second invalidation (the column is there, the head unseeded)
  AS.resetPrLedgerSchema();
  assert.equal((await put(dbx, { probe: true })).body.epoch, NOW_MS);
  // the r10 delta's later part, and a chunk prepared on epoch 2 (or 3, contract 10's next), are refused
  assert.deepEqual((await put(dbx, c11(7, 1, 2, false, 6, NOW_MS, [], T("11:45")))).body, { error: "out_of_order" });
  assert.deepEqual((await put(dbx, c11(8, 0, 1, true, 6, 2))).body, { error: "stale_epoch" });
  assert.deepEqual((await put(dbx, c11(8, 0, 1, true, 6, 3))).body, { error: "stale_epoch" });
  assert.deepEqual((await put(dbx, c11(8, 0, 1, false, 6, NOW_MS))).body, { error: "seed_required" });
  // the r12 sender: a seed on doneGen 6, the new epoch, from_at set
  const s = await put(dbx, c11(8, 0, 1, true, 6, NOW_MS, [row("proofs/a.lean", T("10:00"))], T("11:55"), T("09:00")));
  assert.deepEqual([s.status, s.body.seeded, s.body.doneGen, s.body.epoch], [200, true, 8, NOW_MS]);
  assert.deepEqual(await AS.prLedgerRead(dbx, ["proofs/a.lean", "proofs/b.lean"], T("11:00"), new Date()), { "proofs/a.lean": T("10:00"), "proofs/b.lean": null });
  // a later instance leaves a contract-11 seed alone
  AS.resetPrLedgerSchema();
  assert.deepEqual([(await put(dbx, { probe: true })).body.epoch, head(db).seeded], [NOW_MS, 1]);
});

test("c11 10.5 rollout: a seeded contract-10 head with no generation in flight (readable under contract 10) is unknown under contract 11 from the first use", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema();
  const { db, dbx } = await c10Site();
  db.prepare("UPDATE pr_ledger_c9_head SET gen = 6, next_part = NULL, gen_parts = 1, gen_seed = 1, gen_base = NULL WHERE k = 1").run();
  db.exec("DELETE FROM pr_ledger_c9_stage");
  // contract 10's reader (main's ledgerKnown, without from_at) would read it: seeded, gen == done_gen, fresh, main usable
  const c10known = db.prepare(`SELECT EXISTS (SELECT 1 FROM pr_ledger_c9_head h WHERE h.k = 1 AND h.seeded = 1 AND h.gen = h.done_gen
    AND h.through_at IS NOT NULL AND julianday(h.through_at) >= julianday(?)) AS k`).get(T("11:00")).k;
  assert.equal(c10known, 1, "contract 10 read it as known");
  assert.equal(await AS.prLedgerRead(dbx, ["proofs/a.lean"], T("11:00"), new Date()), null, "contract 11: unknown");
  assert.deepEqual([head(db).seeded, head(db).epoch, head(db).invalid_reason], [0, NOW_MS, "contract-11"]);
});

test("c11 10.5 rollout: two Worker instances adding the column at once invalidate once (the losing ADD COLUMN's batch fails as a whole)", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema();
  const { db, dbx } = await c10Site();
  // instance 2 saw no from_at column, then instance 1 added it (and invalidated) before instance 2's ALTER
  let raced = false;
  const late = { prepare: (sql) => {
    if (!raced && /SELECT from_at FROM pr_ledger_c9_head/.test(sql)) return { all: async () => { raced = true; throw new Error("no such column: from_at"); } };
    return dbx.prepare(sql);
  }, batch: async (s) => dbx.batch(s) };
  await AS.ensurePrLedgerSchema(dbx);   // instance 1
  assert.equal(head(db).epoch, NOW_MS);
  await AS.ensurePrLedgerSchema(late);  // instance 2: its ALTER batch fails (duplicate column), nothing else
  assert.ok(raced);
  assert.equal(head(db).epoch, NOW_MS, "one invalidation");
});

test("c12 (review): migration 0017 is a no-op, safe in both orders: before the Worker (the Worker's first use then adds from_at and invalidates), after it (no duplicate column), twice; the DDL in lib/submitstore.ts and lib/acceptshadow.ts agree", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  const norm = (s) => s.replace(/\s+/g, " ").trim();
  const headDDL = AS.PR_LEDGER_SCHEMA.find((s) => s.includes("TABLE IF NOT EXISTS pr_ledger_c9_head"));
  assert.match(headDDL, /from_at TEXT, c12_gen INTEGER\)$/);
  assert.equal(norm(SS.PR_LEDGER_HEAD_DDL), norm(headDDL), "PR_LEDGER_HEAD_DDL synced");
  assert.equal(norm(SS.PR_LEDGER_STAGE_DDL), norm(AS.PR_LEDGER_SCHEMA.find((s) => s.includes("TABLE IF NOT EXISTS pr_ledger_c9_stage"))));
  assert.equal(SS.PR_LEDGER_FROM_ALTER_SQL, AS.PR_LEDGER_FROM_ALTER, "the same ADD COLUMN");
  assert.equal(SS.PR_LEDGER_C12_ALTER_SQL, AS.PR_LEDGER_C12_ALTER, "the same ADD COLUMN (c12_gen)");
  assert.doesNotMatch(mig("0017_pr_ledger_c11_from.sql").replace(/^--.*$/gm, ""), /ALTER|UPDATE|DELETE|INSERT|CREATE|DROP/i, "0017 changes nothing");
  const cols = (db) => db.prepare("SELECT name, type, \"notnull\", dflt_value FROM pragma_table_info('pr_ledger_c9_head') ORDER BY cid").all().map((x) => ({ ...x }));
  const fresh = new DatabaseSync(":memory:");
  for (const q of AS.PR_LEDGER_SCHEMA) fresh.exec(q);
  const fromSS = new DatabaseSync(":memory:");
  fromSS.exec(SS.PR_LEDGER_HEAD_DDL);
  assert.deepEqual(cols(fromSS), cols(fresh), "lib/submitstore.ts's head = the code's head");
  // (wrangler's file import: one transaction)
  const run0017 = (db) => { db.exec("BEGIN"); try { db.exec(mig("0017_pr_ledger_c11_from.sql")); db.exec("COMMIT"); } catch (e) { db.exec("ROLLBACK"); throw e; } };
  // order 1: the migration first, on a contract-10 database: nothing changes; then the Worker adds from_at and invalidates
  {
    AS.resetPrLedgerSchema();
    const { db, dbx } = await c10Site();
    const before = state(db);
    run0017(db);
    assert.deepEqual(state(db), before, "0017 first: nothing changed");
    assert.equal(cols(db).some((c) => c.name === "from_at"), false, "no column yet");
    const p = await put(dbx, { probe: true });
    assert.deepEqual([p.status, p.body.seeded, p.body.epoch, p.body.contract], [200, false, NOW_MS, 12], "the Worker: invalidated, acknowledged");
    assert.deepEqual(cols(db), cols(fresh), "0011 + 0012 + 0016 + 0017 + the Worker = the code's head");
    const h = head(db);
    assert.deepEqual([h.seeded, h.next_part, h.epoch, h.invalid_reason, h.from_at], [0, null, NOW_MS, "contract-11", null]);
    assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_stage").get().n, 0, "the stage emptied");
    assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_rows").get().n, 2, "the rows kept");
    // and 0017 again, after the Worker: no duplicate column, nothing changed
    const after = state(db);
    assert.doesNotThrow(() => run0017(db));
    assert.doesNotThrow(() => run0017(db), "twice");
    assert.deepEqual(state(db), after);
  }
  // order 2: the Worker first (its runtime ADD COLUMN), then the migration: no "duplicate column name: from_at"
  {
    AS.resetPrLedgerSchema();
    const { db, dbx } = await c10Site();
    assert.equal((await put(dbx, { probe: true })).body.epoch, NOW_MS);
    assert.equal((await put(dbx, c11(8, 0, 1, true, 6, NOW_MS, [row("proofs/a.lean", T("10:00"))], T("11:55"), T("09:00")))).status, 200, "a contract-12 seed");
    const after = state(db);
    assert.doesNotThrow(() => run0017(db));
    assert.deepEqual(state(db), after, "nothing changed: the seed and its from_at stand");
    AS.resetPrLedgerSchema();
    assert.deepEqual([(await put(dbx, { probe: true })).body.epoch, head(db).seeded, head(db).from_at], [NOW_MS, 1, T("09:00")], "a later Worker instance: no second invalidation");
    assert.deepEqual(await AS.prLedgerRead(dbx, ["proofs/a.lean"], T("11:00"), new Date()), { "proofs/a.lean": T("10:00") });
  }
  // order 3: lib/submitstore.ts first (a main reset adds the column, with the same invalidation), then the Worker, then 0017
  {
    AS.resetPrLedgerSchema();
    const { db, dbx, store } = await c10Site();
    db.prepare("UPDATE main_sync SET observed_at = ? WHERE k = 1").run(T("11:30"));
    assert.equal(await store.mainSync({ commit: "1".repeat(40), base: null, expect: MAIN, expectSync: null, syncId: "sync-c12-1", seq: 1, reset: true,
      more: false, observedAt: T("11:45"), added: [], removed: [], facts: null }, new Date()), "ok");
    assert.deepEqual(cols(db), cols(fresh), "added by lib/submitstore.ts ensureLedgerHead");
    const h = head(db);
    assert.deepEqual([h.seeded, h.next_part, h.epoch, h.invalid_reason, h.from_at], [0, null, NOW_MS + 1, "main-reload", null], "the rollout's invalidation (now in ms), then the reload's (+ 1)");
    assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_stage").get().n, 0);
    assert.equal((await put(dbx, { probe: true })).body.epoch, NOW_MS + 1, "the Worker: no second rollout");
    const after = state(db);
    assert.doesNotThrow(() => run0017(db));
    assert.deepEqual(state(db), after);
  }
});

test("c12 (review): two modules adding from_at at once (lib/submitstore.ts's main reset and the Worker's first use) invalidate once: the losing ADD COLUMN's batch fails as a whole, \"duplicate column\" ignored", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema();
  const { db, dbx, store } = await c10Site();
  let raced = false;
  const late = { prepare: (sql) => {
    if (!raced && /SELECT from_at FROM pr_ledger_c9_head/.test(sql)) return { all: async () => { raced = true; throw new Error("no such column: from_at"); } };
    return dbx.prepare(sql);
  }, batch: async (s) => dbx.batch(s) };
  await AS.ensurePrLedgerSchema(dbx);   // the Worker added it (and invalidated: epoch max(3, now in ms))
  assert.equal(head(db).epoch, NOW_MS);
  const store2 = new SS.D1SubmitStore(late);
  await store2.init();
  db.prepare("UPDATE main_sync SET observed_at = ? WHERE k = 1").run(T("11:30"));
  assert.equal(await store2.mainSync({ commit: "1".repeat(40), base: null, expect: MAIN, expectSync: null, syncId: "sync-c12-2", seq: 1, reset: true,
    more: false, observedAt: T("11:45"), added: [], removed: [], facts: null }, new Date()), "ok", "the store's own ALTER lost: ignored, the reset done");
  assert.ok(raced);
  assert.deepEqual([head(db).epoch, head(db).invalid_reason], [NOW_MS + 1, "main-reload"], "one rollout invalidation (now in ms) and the reload's (+ 1)");
  void store;
});

test("c11 r13 item 8 (one schema) / c12 item 17: the head created by the code's DDL, by lib/submitstore.ts's DDL, and by the Worker's runtime upgrade of every older shape (0011 alone, 0011 + epoch, + 0016, + 0012 and 0017, no-ops since contract 12) is the same table; no migration fails on a column the Worker added", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  const cols = (db) => db.prepare("SELECT name, type, \"notnull\", dflt_value, pk FROM pragma_table_info('pr_ledger_c9_head') ORDER BY name").all().map((x) => ({ ...x }));
  const want = (() => { const d = new DatabaseSync(":memory:"); for (const q of AS.PR_LEDGER_SCHEMA) d.exec(q); return cols(d); })();
  for (const n of ["from_at", "epoch", "gen_base", "c12_gen"]) assert.ok(want.some((c) => c.name === n), n);
  const ss = new DatabaseSync(":memory:"); ss.exec(SS.PR_LEDGER_HEAD_DDL);
  assert.deepEqual(cols(ss), want, "PR_LEDGER_HEAD_DDL");
  const migrated = new DatabaseSync(":memory:");
  for (const m of ["0011_pr_ledger_c9.sql", "0012_pr_ledger_epoch.sql", "0016_pr_ledger_rows_gen.sql", "0017_pr_ledger_c11_from.sql", "0018_pr_ledger_c12_gen.sql"]) migrated.exec(mig(m));
  assert.deepEqual(cols(migrated), want.filter((c) => !["from_at", "epoch", "c12_gen"].includes(c.name)), "migrated: every column but epoch, from_at and c12_gen (the Worker adds them)");
  migrated.exec(AS.PR_LEDGER_EPOCH_ALTER); migrated.exec(AS.PR_LEDGER_FROM_ALTER); migrated.exec(AS.PR_LEDGER_C12_ALTER);
  assert.deepEqual(cols(migrated), want, "migrated, then the Worker's ADD COLUMNs");
  const EPOCH = "(epoch)";   // (a database where the old 0012 ran: the column, as the runtime adds it now)
  for (const shape of [["0011_pr_ledger_c9.sql"], ["0011_pr_ledger_c9.sql", EPOCH], ["0011_pr_ledger_c9.sql", EPOCH, "0016_pr_ledger_rows_gen.sql"],
    ["0011_pr_ledger_c9.sql", "0012_pr_ledger_epoch.sql", "0016_pr_ledger_rows_gen.sql", "0017_pr_ledger_c11_from.sql", "0018_pr_ledger_c12_gen.sql"],
    ["0011_pr_ledger_c9.sql", EPOCH, "0016_pr_ledger_rows_gen.sql", "(from_at)"]]) {
    AS.resetPrLedgerSchema();
    const { db, dbx } = await site();
    for (const m of shape) db.exec(m === EPOCH ? AS.PR_LEDGER_EPOCH_ALTER : m === "(from_at)" ? AS.PR_LEDGER_FROM_ALTER : mig(m));
    const c11 = shape.includes("(from_at)");   // (a contract-11 database: a seed with its coverage start)
    db.prepare(`INSERT INTO pr_ledger_c9_head (k, gen, next_part, gen_parts, gen_seed, gen_base, done_gen, seeded, through_at, updated_at)
      VALUES (1, 4, NULL, 1, 1, NULL, 4, 1, ?, ?)`).run(T("11:40"), T("11:40"));
    if (c11) db.prepare("UPDATE pr_ledger_c9_head SET from_at = ? WHERE k = 1").run(T("09:00"));
    const p = await put(dbx, { probe: true });
    assert.deepEqual(cols(db), want, shape.join(" + ") + ", upgraded by the Worker");
    // (contract 10: invalidated by the contract-11 rollout; contract 11: no invalidation, c12_gen NULL: unknown)
    assert.deepEqual([p.body.seeded, p.body.epoch], [c11, c11 ? 0 : EP(1)], shape.join(" + ") + (c11 ? ": not invalidated" : ": invalidated"));
    assert.equal(await AS.prLedgerRead(dbx, ["proofs/a.lean"], T("11:00"), new Date()), null);
  }
  // (the r5 name collision's class, item 17: 0012 and 0017 after the Worker added their columns, any number of times: no
  // "duplicate column", nothing changed; and the Worker never fails on a column a migration made either)
  for (const m of ["0012_pr_ledger_epoch.sql", "0017_pr_ledger_c11_from.sql", "0018_pr_ledger_c12_gen.sql", "0012_pr_ledger_epoch.sql", "0017_pr_ledger_c11_from.sql", "0018_pr_ledger_c12_gen.sql"]) {
    assert.doesNotThrow(() => migrated.exec(mig(m)), m + " after the column: a no-op (contract 12)");
  }
  assert.deepEqual(cols(migrated), want);
  assert.doesNotMatch(mig("0012_pr_ledger_epoch.sql").replace(/^--.*$/gm, ""), /ALTER|UPDATE|DELETE|INSERT|CREATE|DROP/i, "0012 changes nothing");
  assert.doesNotMatch(mig("0018_pr_ledger_c12_gen.sql").replace(/^--.*$/gm, ""), /ALTER|UPDATE|DELETE|INSERT|CREATE|DROP/i, "0018 changes nothing");
});

test("c11 r13 item 12 (rollback): tools/pr_ledger_c11_rollback.sql invalidates (a new epoch, seeded 0, no generation open, stage emptied) and clears from_at; a contract-10 reader then reads unknown; rolled forward, a seed a contract-10 sender made meanwhile is invalidated again", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema();
  const { db, dbx } = await site();
  const A = "proofs/a.lean";
  assert.equal((await put(dbx, c11(1, 0, 1, true, 0, 0, [row(A, T("10:00"))], T("11:50"), T("11:00")))).status, 200);
  assert.equal((await put(dbx, c11(2, 0, 2, true, 1, 0, [row("proofs/b.lean", T("10:00"))]))).status, 200, "a seed in flight, staged");
  // contract 10's reader (no from_at) would read the c11 seed for a receipt at 10:30, before its coverage start
  const c10known = (at) => db.prepare(`SELECT EXISTS (SELECT 1 FROM pr_ledger_c9_head h WHERE h.k = 1 AND h.seeded = 1 AND h.gen = h.done_gen
    AND h.through_at IS NOT NULL AND julianday(h.through_at) >= julianday(?)) AS k`).get(at).k;
  db.exec("UPDATE pr_ledger_c9_head SET gen = done_gen, next_part = NULL");   // (as if the seed in flight were not there)
  assert.equal(c10known(T("10:30")), 1, "a contract-10 reader would read it");
  db.exec("UPDATE pr_ledger_c9_head SET gen = 2, next_part = 1");
  db.exec(readFileSync(new URL("../tools/pr_ledger_c11_rollback.sql", import.meta.url), "utf8"));
  const h = head(db);
  assert.deepEqual([h.seeded, h.next_part, h.from_at, h.invalid_reason], [0, null, null, "contract-11-rollback"]);
  // (r16 item 25: the file's new epoch is max(epoch + 1, now in ms), its own clock: SQLite's 'now', not the test's)
  assert.ok(Number.isSafeInteger(h.epoch) && Math.abs(h.epoch - RealDate.now()) < 600_000, `the rollback's epoch is now in ms (${h.epoch})`);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_stage").get().n, 0, "staged rows deleted");
  assert.equal(c10known(T("10:30")), 0, "a contract-10 reader: unknown");
  // a contract-10 sender seeds against the rolled-back Worker (seeded 1, from_at not set) ...
  db.exec("UPDATE pr_ledger_c9_head SET gen = 3, done_gen = 3, seeded = 1, op = 'c10'");
  // ... then the contract-11 Worker again: unknown, and invalidated on its first use, acknowledged
  AS.resetPrLedgerSchema();
  const p = await put(dbx, { probe: true });
  assert.deepEqual([p.body.seeded, p.body.epoch, p.body.contract], [false, h.epoch + 1, 12]);
  assert.equal(await AS.prLedgerRead(dbx, [A], T("11:30"), new Date()), null);
});

// --- contract 12: an invalidate and a main reset clear from_at (Neon P2) -----------------------------------------------
/** A contract-10 Worker (rolled back) completes a seed: seeded = 1, gen == done_gen, through_at moved, from_at untouched. */
const c10Completes = (db, gen, through) => db.prepare("UPDATE pr_ledger_c9_head SET gen = ?, done_gen = ?, next_part = NULL, seeded = 1, through_at = ?, op = 'c10' WHERE k = 1")
  .run(gen, gen, through);

test("c12 (Neon P2): an invalidate sets from_at NULL (and the head an invalidate creates has none); after a rollback, a seed a contract-10 Worker completes is not read with the old coverage start, and the re-upgrade invalidates it", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema();
  const { db, dbx } = await site();
  const A = "proofs/a.lean";
  assert.equal((await put(dbx, c11(1, 0, 1, true, 0, 0, [row(A, T("10:00"))], T("11:50"), T("09:00")))).status, 200);
  assert.equal(head(db).from_at, T("09:00"));
  const inv = await put(dbx, inval("pr-ingest-off"));
  assert.deepEqual([inv.status, inv.body.seeded, inv.body.epoch, inv.body.contract], [200, false, EP(1), 12]);
  assert.equal(head(db).from_at, null, "the invalidate cleared from_at");
  // rolled back (no rollback SQL run): a contract-10 Worker completes its sender's seed, from_at left as the invalidate left it
  c10Completes(db, 2, T("11:52"));
  assert.equal(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), null, "never read: no coverage start");
  assert.equal((await put(dbx, { probe: true })).body.seeded, true, "answered seeded (the head's own, contract 12), read unknown");
  // re-upgraded: the first use invalidates it (it was not a no-op), acknowledged; a contract-12 seed makes it readable again
  AS.resetPrLedgerSchema();
  const p = await put(dbx, { probe: true });
  assert.deepEqual([p.body.seeded, p.body.epoch, head(db).invalid_reason], [false, EP(2), "contract-11"]);
  assert.equal((await put(dbx, c11(3, 0, 1, true, 2, EP(2), [row(A, T("10:00"))], T("11:55"), T("10:30")))).status, 200);
  assert.equal(head(db).from_at, T("10:30"));
  assert.equal(await AS.prLedgerRead(dbx, [A], T("10:00"), new Date()), null, "before the new seed's own coverage start: unknown");
  assert.deepEqual(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), { [A]: T("10:00") });
  // (the head an invalidate creates on an empty site: from_at NULL)
  AS.resetPrLedgerSchema();
  const e = await site();
  await put(e.dbx, inval("hidden"));
  assert.deepEqual([head(e.db).epoch, head(e.db).from_at, head(e.db).seeded], [EP(1), null, 0]);
});

test("c12 (Neon P2): ledgerMainReset sets from_at NULL: a full load (main_sync reset) and a main_invalidate; a retry or a refused one changes nothing; a seed a contract-10 Worker completes afterwards is invalidated by the re-upgrade", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema();
  const { db, dbx, store } = await site();
  const A = "proofs/a.lean", OLD = "1".repeat(40);
  const load = (commit, expect, syncId, observedAt) => store.mainSync({ commit, base: null, expect, expectSync: null, syncId, seq: 1, reset: true,
    more: false, observedAt, added: [], removed: [], facts: null }, new Date());
  db.prepare("UPDATE main_sync SET observed_at = ? WHERE k = 1").run(T("11:30"));
  assert.equal((await put(dbx, c11(1, 0, 1, true, 0, 0, [row(A, T("10:00"))], T("11:50"), T("09:00")))).status, 200);
  assert.equal(head(db).from_at, T("09:00"));
  // a full load of the index of main: the ledger unknown, from_at cleared
  assert.equal(await load(OLD, MAIN, "sync-c12-a", T("11:40")), "ok");
  assert.deepEqual([head(db).seeded, head(db).epoch, head(db).invalid_reason, head(db).from_at], [0, EP(1), "main-reload", null]);
  // a refused full load (an older observation): nothing
  const before = state(db);
  assert.equal(await load(MAIN, OLD, "sync-c12-b", T("11:35")), "base_mismatch");
  assert.deepEqual(state(db), before);
  // a seed again (epoch EP(1)), then main_invalidate: from_at cleared again; its retry resets nothing
  assert.equal((await put(dbx, c11(2, 0, 1, true, 1, EP(1), [row(A, T("10:00"))], T("11:51"), T("09:30")))).status, 200);
  assert.equal(head(db).from_at, T("09:30"));
  const st = await store.mainSyncState();
  const invalidate = () => store.mainInvalidate({ commit: OLD, gen: st.gen, main: MAIN, observedAt: T("11:50") }, new Date());
  assert.equal(await invalidate(), "ok");
  assert.deepEqual([head(db).seeded, head(db).epoch, head(db).invalid_reason, head(db).from_at], [0, EP(2), "main-rewind", null]);
  assert.equal(await invalidate(), "ok", "a retry");
  assert.equal(head(db).epoch, EP(2), "not reset again");
  // rolled back: a contract-10 Worker completes a seed (from_at stays NULL); never read; the re-upgrade invalidates it
  c10Completes(db, 3, T("11:53"));
  assert.equal(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), null);
  AS.resetPrLedgerSchema();
  const p = await put(dbx, { probe: true });
  assert.deepEqual([p.body.seeded, p.body.epoch, head(db).invalid_reason], [false, EP(3), "contract-11"]);
});

test("c12 round 3 rollout (no one-time invalidation, r15 rollout step 2): on a contract-11 database the contract-12 Worker's first use adds c12_gen (NULL) and invalidates nothing; the contract-11 coverage reads UNKNOWN (epoch kept, answered seeded), a delta is taken and still reads UNKNOWN; a contract-12 seed makes it readable; a later first use changes nothing", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema();
  // a contract-11 database: 0011 + epoch + 0016 + from_at; a complete seed with its coverage start (epoch 2), its rows
  const { db, dbx } = await site({ c10: true });
  db.exec(AS.PR_LEDGER_FROM_ALTER);
  const A = "proofs/a.lean";
  db.prepare(`INSERT INTO pr_ledger_c9_head (k, gen, next_part, gen_parts, gen_seed, gen_base, done_gen, seeded, through_at, op, updated_at, epoch, from_at)
    VALUES (1, 5, NULL, 1, 1, 4, 5, 1, ?, 'c11', ?, 2, ?)`).run(T("11:50"), T("11:50"), T("09:00"));
  db.prepare("INSERT INTO pr_ledger_c9_rows (path, filing_at, pr, merged, blob, gen, updated_at) VALUES (?, ?, 5, 0, NULL, 5, ?)").run(A, T("10:00"), T("11:50"));
  const p = await put(dbx, { probe: true });
  assert.deepEqual([p.body.contract, p.body.seeded, p.body.epoch, p.body.doneGen], [12, true, 2, 5], "nothing invalidated");
  assert.deepEqual([head(db).c12_gen, head(db).seeded, head(db).from_at], [null, 1, T("09:00")], "the column added, NULL; the head as it was");
  assert.equal(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), null, "unknown");
  assert.equal((await put(dbx, c11(6, 0, 1, false, 5, 2, [], T("11:52")))).status, 200, "a delta is taken (vector 75)");
  assert.deepEqual([head(db).c12_gen, head(db).done_gen], [null, 6], "it does not bind the coverage");
  assert.equal(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), null, "still unknown");
  assert.equal((await put(dbx, c11(7, 0, 1, true, 6, 2, [row(A, T("10:00"))], T("11:55"), T("09:00")))).status, 200);
  assert.equal(head(db).c12_gen, 7, "bound to its writer");
  assert.deepEqual(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), { [A]: T("10:00") });
  AS.resetPrLedgerSchema();
  const before = state(db);
  assert.deepEqual([(await put(dbx, { probe: true })).body.seeded, state(db)], [true, before], "a later first use: nothing");
  assert.equal(AS.PR_LEDGER_SCHEMA.some((q) => /c12_mark/.test(q)), false, "no mark table");
});

// --- round 3 (r14 review, Codex + Neon): coverage bound to its writer (c12_gen), duplicate keys, the rollback SQL --------
const LEDGER_TABLES = ["pr_ledger_c9_head", "pr_ledger_c9_rows", "pr_ledger_c9_stage"];
/** A backup of the ledger's tables (D1 time travel restores the whole database: every column, as it was then). */
const snap = (db) => Object.fromEntries(LEDGER_TABLES.map((t) => [t, db.prepare(`SELECT * FROM ${t}`).all().map((x) => ({ ...x }))]));
const restoreSnap = (db, s) => {
  for (const t of LEDGER_TABLES) {
    db.exec(`DELETE FROM ${t}`);
    for (const r of s[t]) {
      const k = Object.keys(r);
      db.prepare(`INSERT INTO ${t} (${k.join(", ")}) VALUES (${k.map(() => "?").join(", ")})`).run(...k.map((x) => r[x]));
    }
  }
};
/** An older Worker (contract 11: rolled back to, or still draining) completes a seed: its rows replace the ledger,
 *  done_gen = gen, seeded, through_at and from_at set (a contract-11 seed always has one); it knows nothing of c12_gen. */
const olderSeed = (db, gen, rows, through, from) => {
  db.exec("DELETE FROM pr_ledger_c9_rows");
  for (const r of rows) db.prepare("INSERT INTO pr_ledger_c9_rows (path, filing_at, pr, merged, blob, gen, updated_at) VALUES (?, ?, ?, 0, NULL, ?, ?)")
    .run(r.path, r.filing_at, r.pr, gen, through);
  db.prepare(`UPDATE pr_ledger_c9_head SET gen = ?, done_gen = ?, next_part = NULL, gen_parts = 1, gen_seed = 1, gen_base = done_gen, seeded = 1,
    through_at = ?, from_at = ?, op = 'c11-older' WHERE k = 1`).run(gen, gen, through, from);
};
const ROLLBACK_SQL = readFileSync(new URL("../tools/pr_ledger_c11_rollback.sql", import.meta.url), "utf8");

test("c12 round 3 P1-1 (rollback, then re-upgrade): c12 seeds, invalidates, the rollback SQL, a contract-11 seed (from_at set) omitting a path, the contract-12 Worker again: UNKNOWN (never free), a contract-12 delta on it taken but still UNKNOWN; a contract-12 seed makes it readable", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema();
  const { db, dbx } = await site();
  const A = "proofs/a.lean", B = "proofs/b.lean";
  assert.equal((await put(dbx, c11(1, 0, 1, true, 0, 0, [row(A, T("10:00"))], T("11:50"), T("09:00")))).status, 200);
  assert.deepEqual(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), { [A]: T("10:00") }, "held under contract 12");
  assert.equal((await put(dbx, inval("pr-ingest-off"))).body.epoch, EP(1));
  db.exec(ROLLBACK_SQL);
  const R = head(db).epoch;   // (r16 item 25: max(epoch + 1, now in ms) on SQLite's own clock)
  assert.ok(R > EP(1) && nearNow(R), "the rollback invalidated");
  // the contract-11 Worker: its sender's seed (r13) omits A, with a coverage start
  olderSeed(db, 2, [row(B, T("10:00"))], T("11:55"), T("09:00"));
  // re-upgraded: neither rollout touches it (from_at set); bound to its writer, it is unknown, never "A free"
  AS.resetPrLedgerSchema();
  const p = await put(dbx, { probe: true });
  assert.equal(await AS.prLedgerRead(dbx, [A, B], T("11:00"), new Date()), null, "an older writer's coverage is never read");
  assert.deepEqual([p.status, p.body.seeded, p.body.doneGen, p.body.epoch], [200, true, 2, R], "the head's own state (vector 74)");
  assert.equal((await put(dbx, c11(3, 0, 1, false, 2, R, [], T("11:55")))).status, 200, "a delta on it (vector 75)");
  assert.equal(await AS.prLedgerRead(dbx, [A, B], T("11:00"), new Date()), null, "still unknown: a delta never binds older coverage");
  assert.equal((await put(dbx, c11(4, 0, 1, true, 3, R, [row(A, T("10:00"))], T("11:56"), T("09:00")))).status, 200);
  assert.deepEqual(await AS.prLedgerRead(dbx, [A, B], T("11:00"), new Date()), { [A]: T("10:00"), [B]: null }, "a contract-12 seed: readable");
  assert.equal((await put(dbx, { probe: true })).body.seeded, true);
});

test("c12 round 3 P1-1 (draining): an older contract-11 Worker still serving completes a seed after the contract-12 Worker's first use: UNKNOWN by construction; a contract-12 delta then does not bind it, a contract-12 seed does; a contract-12 delta on contract-12 coverage keeps the binding", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema();
  const { db, dbx } = await site();
  const A = "proofs/a.lean", B = "proofs/b.lean";
  assert.equal((await put(dbx, c11(1, 0, 1, true, 0, 0, [row(A, T("10:00"))], T("11:50"), T("09:00")))).status, 200);
  // a contract-12 delta (A still open, B new): the coverage stays bound (a delta of contract 12 on contract-12 coverage)
  assert.equal((await put(dbx, c11(2, 0, 1, false, 1, 0, [row(B, T("10:05"))], T("11:52")))).status, 200);
  assert.deepEqual(await AS.prLedgerRead(dbx, [A, B], T("11:00"), new Date()), { [A]: T("10:00"), [B]: T("10:05") });
  olderSeed(db, 3, [row(B, T("10:05"))], T("11:55"), T("09:00"));   // (the older Worker: A omitted)
  assert.equal(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), null, "never A free");
  assert.equal((await put(dbx, c11(4, 0, 1, false, 3, 0, [row(A, T("10:00"))], T("11:56")))).status, 200, "a delta (vector 75)");
  assert.equal(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), null, "still unknown");
  assert.equal((await put(dbx, c11(5, 0, 1, true, 4, 0, [row(A, T("10:00"))], T("11:57"), T("09:00")))).status, 200);
  assert.deepEqual(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), { [A]: T("10:00") });
});

test("c12 round 3 P1-1 (restore): a backup restore bringing back an older epoch and a contract-11 seed (taken after a rollback) reads UNKNOWN; a restore of a database from before contract 12 too; a restore of contract-12 coverage is invalidated by hand (publishers stopped), as documented", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema();
  const { db, dbx } = await site();
  const A = "proofs/a.lean", B = "proofs/b.lean";
  assert.equal((await put(dbx, c11(1, 0, 1, true, 0, 0, [row(A, T("10:00"))], T("11:50"), T("09:00")))).status, 200);
  const c12era = snap(db);
  assert.equal((await put(dbx, inval("pr-ingest-off"))).body.epoch, EP(1));
  db.exec(ROLLBACK_SQL);
  const R = head(db).epoch;
  olderSeed(db, 2, [row(B, T("10:00"))], T("11:55"), T("09:00"));
  const c11era = snap(db);   // (the backup: epoch R, a contract-11 seed)
  AS.resetPrLedgerSchema();
  await put(dbx, inval("ledger-on"));
  assert.equal((await put(dbx, c11(3, 0, 1, true, 2, R + 1, [row(A, T("10:00"))], T("11:56"), T("09:00")))).status, 200);
  assert.deepEqual(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), { [A]: T("10:00") });
  restoreSnap(db, c11era);
  AS.resetPrLedgerSchema();
  assert.equal(head(db).epoch, R, "the older epoch is back");
  assert.equal(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), null, "restored contract-11 coverage: unknown");
  // a restore of contract-12 coverage: consistent in itself; the documented step (publishers stopped): an invalidate
  restoreSnap(db, c12era);
  await put(dbx, inval("restore"));
  assert.equal(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), null, "invalidated after the restore");
  // a restore of a database from before contract 12 (its head without the column): unknown
  AS.resetPrLedgerSchema();
  const old = await site({ c10: true });
  old.db.exec(AS.PR_LEDGER_FROM_ALTER);
  old.db.prepare(`INSERT INTO pr_ledger_c9_head (k, gen, next_part, gen_parts, gen_seed, gen_base, done_gen, seeded, through_at, op, updated_at, epoch, from_at)
    VALUES (1, 4, NULL, 1, 1, 3, 4, 1, ?, 'c11', ?, 3, ?)`).run(T("11:55"), T("11:55"), T("09:00"));
  old.db.prepare("INSERT INTO pr_ledger_c9_rows (path, filing_at, pr, merged, blob, gen, updated_at) VALUES (?, ?, 5, 0, NULL, 4, ?)").run(B, T("10:00"), T("11:55"));
  assert.equal(await AS.prLedgerRead(old.dbx, [A], T("11:00"), new Date()), null, "a contract-11 database: unknown under contract 12");
});

test("c12 round 3 P2 (item 14): duplicate keys are a 400, whatever the values (contract 12 then 1.2e1, 11 then 12, 12 twice, gen, reason, base_gen, action, probe, an escaped duplicate, a row's key); a key spelled with escapes is the same key", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema(); AS.resetAcceptSchema();
  const { db, dbx, store } = await site();
  globalThis.__store = store;
  globalThis.__acc = { db: dbx, maxAgeMs: 1800000, credit: false, kill: false, prLedger: null, verify: async () => ({ ok: false, reason: "unsigned" }) };
  const raw = async (text) => (await POST(new Request("https://x.y/api/queue", { method: "POST", body: text }))).status;
  const env = '{"action":"pr_ledger_put","oidc":"ingest",';
  const seedJ = JSON.stringify({ ...c11(1, 0, 1, true, 0, 0, [row("proofs/a.lean", T("10:00"))], T("11:40"), T("09:00")) }).slice(1, -1);
  const seedNo = seedJ.replace(',"contract":12', "");
  const before = state(db);
  const cases = {
    "contract 12 then 1.2e1": env + seedNo + ',"contract":12,"contract":1.2e1}',
    "contract 11 then 12": env + seedNo + ',"contract":11,"contract":12}',
    "contract 12 twice": env + seedNo + ',"contract":12,"contract":12}',
    "contract escaped twice": env + seedNo + ',"contract":12,"contr\\u0061ct":12}',
    "gen twice": env + seedJ + ',"gen":1}',
    "base_gen twice": env + seedJ + ',"base_gen":0}',
    "rows twice": env + seedJ + ',"rows":[]}',
    "a row's path twice": env + seedJ.replace('"path":"proofs/a.lean"', '"path":"proofs/b.lean","path":"proofs/a.lean"') + "}",
    "invalidate: reason twice": env + '"invalidate":true,"reason":"a","reason":"hidden","contract":12}',
    "invalidate: contract 11 then 12": env + '"invalidate":true,"reason":"hidden","contract":11,"contract":12}',
    "invalidate: invalidate twice": env + '"invalidate":true,"invalidate":true,"reason":"hidden","contract":12}',
    "action twice": '{"action":"pr_ledger_put","action":"pr_ledger_put","oidc":"ingest","invalidate":true,"reason":"hidden","contract":12}',
    "oidc twice": '{"action":"pr_ledger_put","oidc":"ingest","oidc":"ingest","invalidate":true,"reason":"hidden","contract":12}',
    "probe twice": env + '"probe":true,"probe":true}',
  };
  const taken = [];
  for (const [name, text] of Object.entries(cases)) {
    JSON.parse(text);   // (valid JSON: JSON.parse keeps the last)
    if (await raw(text) !== 400) taken.push(name);
  }
  assert.deepEqual(taken, [], "every duplicate refused");
  assert.deepEqual(state(db), before, "nothing written");
  assert.equal(await raw(env + '"probe":true}'), 200, "a probe");
  assert.equal(await raw(env + '"invalidate":true,"reason":"hidden","contr\\u0061ct":12}'), 200, "an escaped spelling of the key, once, value 12");
  assert.equal(await raw(env + '"invalidate":true,"reason":"hidden","contract":12.0}'), 400, "12.0 still refused");
  assert.equal(await raw(env + seedJ.replace('"epoch":0', `"epoch":${EP(1)}`) + "}"), 200, "the seed, each key once");
  assert.equal(head(db).done_gen, 1);
});

test("c12 round 3 P2 (rollback SQL): tools/pr_ledger_c11_rollback.sql run twice invalidates once; on a site with no head row it creates the invalid head; on a database with no ledger at all it creates it; on a contract-11 database (never contract 12) it runs", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema();
  const { db, dbx } = await site();
  assert.equal((await put(dbx, c11(1, 0, 1, true, 0, 0, [row("proofs/a.lean", T("10:00"))], T("11:50"), T("09:00")))).status, 200);
  assert.equal((await put(dbx, c11(2, 0, 2, true, 1, 0, [row("proofs/b.lean", T("10:00"))]))).status, 200, "a seed in flight");
  db.exec(ROLLBACK_SQL);
  const once = head(db);
  assert.deepEqual([once.seeded, once.next_part, once.from_at, once.invalid_reason], [0, null, null, "contract-11-rollback"]);
  assert.ok(nearNow(once.epoch), "a new epoch: max(epoch + 1, now in ms), r16 item 25");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_stage").get().n, 0);
  db.exec(ROLLBACK_SQL);
  assert.deepEqual(head(db), once, "run again: nothing changes (epoch kept)");
  // a contract-10 generation in flight after it (op moved): a run again invalidates it, its staged rows go
  db.exec("UPDATE pr_ledger_c9_head SET gen = 3, next_part = 1, op = 'c10'");
  db.prepare("INSERT INTO pr_ledger_c9_stage (gen, path, filing_at, pr, merged, blob) VALUES (3, 'proofs/c.lean', NULL, NULL, 0, NULL)").run();
  db.exec(ROLLBACK_SQL);
  assert.ok(head(db).epoch > once.epoch && nearNow(head(db).epoch), "a new epoch again");
  assert.deepEqual([head(db).next_part, db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_stage").get().n], [null, 0]);
  // no head row: the head is created invalid (epoch: now in ms), a staged row with no head goes
  AS.resetPrLedgerSchema();
  const e = await site();
  await put(e.dbx, { probe: true });   // (the tables, no head row)
  e.db.prepare("INSERT INTO pr_ledger_c9_stage (gen, path, filing_at, pr, merged, blob) VALUES (1, 'proofs/c.lean', NULL, NULL, 0, NULL)").run();
  e.db.exec(ROLLBACK_SQL);
  assert.deepEqual([head(e.db).seeded, head(e.db).next_part, head(e.db).from_at, head(e.db).invalid_reason], [0, null, null, "contract-11-rollback"]);
  assert.ok(nearNow(head(e.db).epoch));
  assert.equal(e.db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_stage").get().n, 0);
  // no ledger tables at all
  const bare = new DatabaseSync(":memory:");
  bare.exec(ROLLBACK_SQL);
  assert.deepEqual([head(bare).seeded, nearNow(head(bare).epoch)], [0, true]);
  // a contract-11 database (0011 + epoch + from_at, never contract 12)
  const c11db = new DatabaseSync(":memory:");
  c11db.exec(mig("0011_pr_ledger_c9.sql")); c11db.exec(AS.PR_LEDGER_EPOCH_ALTER); c11db.exec(AS.PR_LEDGER_FROM_ALTER);
  c11db.prepare(`INSERT INTO pr_ledger_c9_head (k, gen, next_part, gen_parts, gen_seed, gen_base, done_gen, seeded, through_at, updated_at, epoch, from_at)
    VALUES (1, 2, NULL, 1, 1, 1, 2, 1, ?, ?, 4, ?)`).run(T("11:50"), T("11:50"), T("09:00"));
  c11db.exec(ROLLBACK_SQL);
  const e5 = head(c11db).epoch;
  assert.deepEqual([head(c11db).seeded, nearNow(e5), head(c11db).from_at], [0, true, null]);
  c11db.exec(ROLLBACK_SQL);
  assert.equal(head(c11db).epoch, e5, "idempotent there too");
});

// --- r15 (pr-ingest-r15 8c72779, section 10 items 19-24) ---------------------------------------------------------------
test("r15 item 22: the rollback SQL deletes only staged rows of a generation that is not complete (gen != done_gen)", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema();
  const { db, dbx } = await site();
  assert.equal((await put(dbx, c11(1, 0, 1, true, 0, 0, [row("proofs/a.lean", T("10:00"))], T("11:50"), T("09:00")))).status, 200);
  assert.equal((await put(dbx, c11(2, 0, 2, true, 1, 0, [row("proofs/b.lean", T("10:00"))]))).status, 200, "a seed in flight (gen 2)");
  // (a row staged under the complete generation's number: not a generation in flight, not the rollback's to delete)
  db.prepare("INSERT INTO pr_ledger_c9_stage (gen, path, filing_at, pr, merged, blob) VALUES (1, 'proofs/k.lean', NULL, NULL, 0, NULL)").run();
  db.exec(ROLLBACK_SQL);
  assert.deepEqual(db.prepare("SELECT gen, path FROM pr_ledger_c9_stage ORDER BY gen, path").all().map((x) => ({ ...x })), [{ gen: 1, path: "proofs/k.lean" }],
    "gen 2's staged row deleted, the complete generation's kept");
});

test("r15 item 24: a row's pr is any positive safe integer (synthetic holds above 999,999,999), through the route; 0, negative, fractional or unsafe: 400", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema(); AS.resetAcceptSchema();
  const { db, dbx, store } = await site();
  globalThis.__store = store;
  globalThis.__acc = { db: dbx, maxAgeMs: 1800000, credit: false, kill: false, prLedger: null, verify: async () => ({ ok: false, reason: "unsigned" }) };
  const post = async (body) => (await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify({ action: "pr_ledger_put", oidc: "ingest", ...body }) }))).status;
  for (const pr of [0, -1, 1.5, 2 ** 53]) assert.equal(await post(c11(1, 0, 1, true, 0, 0, [row("proofs/a.lean", T("10:00"), pr)])), 400, `pr ${pr}`);
  const rows = [row("proofs/a.lean", T("10:00"), 1_000_000_001), row("proofs/b.lean", T("10:00"), 2 ** 53 - 1)];
  assert.equal(await post(c11(1, 0, 1, true, 0, 0, rows)), 200);
  assert.deepEqual(db.prepare("SELECT path, pr FROM pr_ledger_c9_rows ORDER BY path").all().map((x) => ({ ...x })),
    [{ path: "proofs/a.lean", pr: 1_000_000_001 }, { path: "proofs/b.lean", pr: 2 ** 53 - 1 }]);
  assert.deepEqual(await AS.prLedgerRead(dbx, ["proofs/a.lean"], T("11:00"), new Date()), { "proofs/a.lean": T("10:00") }, "a synthetic hold holds");
});

// --- r18 receiver (Codex + Neon review of the ledger pair, c12 9c9cae7): the two read-safety P1s --------------------------
test("review P1 (exact-body 404 false ack): with the accept off, the invalidate is honored (the ledger invalidated, a new epoch answered, seeded false) and the probe answered; a chunk is still the 404 and lands nothing; a seed prepared before the shutdown is refused stale_epoch once the accept is on again; no binding: the 404, nothing written", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema(); AS.resetAcceptSchema();
  const { db, dbx, store } = await site();
  const A = "proofs/a.lean";
  const ON = { db: dbx, maxAgeMs: 1800000, credit: false, kill: false, prLedger: null, verify: async () => ({ ok: false, reason: "unsigned" }) };
  const post = async (body, { acc, holds }) => {
    globalThis.__store = store; globalThis.__acc = acc; globalThis.__holds = holds;
    try {
      const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify({ action: "pr_ledger_put", oidc: "ingest", ...body }) }));
      return { status: r.status, body: await r.json() };
    } finally { globalThis.__acc = undefined; globalThis.__holds = undefined; }
  };
  const on = { acc: ON, holds: { db: dbx, credit: false, kill: false } }, off = { acc: null, holds: { db: dbx, credit: false, kill: false } };
  // the shadow on: seeded (epoch 0), readable; the sender then prepares a seed at epoch 0 (read before its shutdown), delayed
  assert.equal((await post(c11(1, 0, 1, true, 0, 0, [row(A, T("10:00"))], T("11:50"), T("09:00")), on)).status, 200);
  assert.deepEqual(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), { [A]: T("10:00") });
  const delayed = c11(2, 0, 1, true, 1, 0, [], T("11:55"), T("09:00"));   // (omits A: it would read A free)
  // the accept switched off (OMA_ACCEPT_SHADOW 0, CREDIT 0): the shutdown's probe then invalidate are answered, 200
  const pr = await post({ probe: true }, off);
  assert.deepEqual([pr.status, pr.body.ok, pr.body.contract, pr.body.seeded, pr.body.epoch], [200, true, 12, true, 0], "the probe: the epoch to exceed");
  const inv = await post(inval("pr-ingest-off"), off);
  assert.equal(inv.status, 200, `honored while off (c12: 404 accept_shadow_disabled, the ledger untouched): ${JSON.stringify(inv.body)}`);
  assert.equal(Object.keys(inv.body).length, 9, "the same answer: 9 keys");
  assert.deepEqual([inv.body.ok, inv.body.contract, inv.body.seeded, inv.body.applied], [true, 12, false, 0]);
  assert.ok(inv.body.epoch > pr.body.epoch, "acknowledged: an epoch greater than any the sender has seen");
  assert.deepEqual([head(db).seeded, head(db).epoch, head(db).from_at, head(db).invalid_reason], [0, inv.body.epoch, null, "pr-ingest-off"]);
  assert.equal(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), null, "unknown");
  // while off, a chunk is the 404 (nothing lands), the delayed seed included; a bad invalidate too (no 400 while off)
  for (const [why, b] of [["the delayed seed", delayed], ["a seed at the new epoch", { ...delayed, epoch: inv.body.epoch }],
    ["an invalidate without contract", { invalidate: true, reason: "x" }], ["a bad probe", { probe: true, x: 1 }]]) {
    const before = state(db);
    assert.deepEqual(await post(b, off), { status: 404, body: { error: "accept_shadow_disabled" } }, why);
    assert.deepEqual(state(db), before, `${why}: nothing written`);
  }
  // the accept on again: the seed prepared before the shutdown is refused (it read the epoch the invalidate voided)
  assert.deepEqual(await post(delayed, on), { status: 409, body: { error: "stale_epoch" } }, "the delayed seed: stale_epoch");
  assert.equal(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), null, "never A free");
  // an invalidate while off is idempotent in effect and always moves the epoch (the sender's every doubt posts its own)
  const inv2 = await post(inval("pr-ingest-off"), off);
  assert.deepEqual([inv2.status, inv2.body.seeded, inv2.body.epoch > inv.body.epoch], [200, false, true]);
  // no D1 binding at all (no ledger): the 404, unacknowledged, nothing written
  const before = state(db);
  assert.deepEqual(await post(inval("pr-ingest-off"), { acc: null, holds: null }), { status: 404, body: { error: "accept_shadow_disabled" } });
  assert.deepEqual(state(db), before);
});

test("review P1 (epoch reuse after a restore): every new epoch is max(epoch + 1, now in ms): a backup restored, then a fresh shutdown invalidates ABOVE every epoch issued before the restore, so a chunk prepared at one of them (delayed) is refused stale_epoch and never reads known/free; the same for a main reset and the rollout; the epoch never goes back", async () => {
  NOW_MS = RealDate.parse("2026-12-18T12:00:00.000Z");
  AS.resetPrLedgerSchema(); AS.resetAcceptSchema();
  const { db, dbx, store } = await site();
  const A = "proofs/a.lean";
  assert.equal(AS.ledgerEpochNext("x", "y"), SS.ledgerEpochNextSql("x", "y"), "lib/submitstore.ts: the same SQL");
  assert.equal((await put(dbx, c11(1, 0, 1, true, 0, 0, [row(A, T("10:00"))], T("11:50"), T("09:00")))).status, 200);
  const backup = snap(db);   // (the backup: epoch 0, seeded, A held)
  // after the backup: a shutdown (epoch E1), the sender seeds at E1, then prepares another seed at E1 that omits A (delayed),
  // and a later doubt invalidates again (E2), voiding it
  NOW_MS += 60_000;
  const E1 = (await put(dbx, inval("pr-ingest-off"))).body.epoch;
  assert.equal(E1, NOW_MS, "max(0 + 1, now in ms)");
  assert.equal((await put(dbx, c11(2, 0, 1, true, 1, E1, [row(A, T("10:00"))], T("11:51"), T("09:00")))).status, 200);
  const delayed = c11(3, 0, 1, true, 2, E1, [], T("11:52"), T("09:00"));
  const E2 = (await put(dbx, inval("hidden"))).body.epoch;
  assert.equal(E2, E1 + 1, "the same millisecond: + 1 (never the same epoch twice)");
  assert.deepEqual(await put(dbx, delayed), { status: 409, body: { error: "stale_epoch" } });
  // the restore (D1 time travel): the head is back at epoch 0; the documented step: a fresh shutdown invalidate
  NOW_MS += 5 * 60_000;
  restoreSnap(db, backup);
  AS.resetPrLedgerSchema();
  assert.equal(head(db).epoch, 0, "the restored head's old epoch");
  const E3 = (await put(dbx, inval("pr-ingest-off"))).body.epoch;
  assert.ok(E3 > E2, `above every epoch issued before the restore (c12: epoch 1, ${E3})`);
  assert.equal(E3, NOW_MS);
  // c12's repro: the delayed seed (epoch E1, as c12's epoch 1) after the restore and the fresh shutdown: refused
  for (const e of [E1, E2, 1, 0]) {
    const before = state(db);
    assert.deepEqual(await put(dbx, { ...delayed, base_gen: 1, epoch: e }), { status: 409, body: { error: "stale_epoch" } }, `a seed prepared at epoch ${e}`);
    assert.deepEqual(state(db), before);
  }
  assert.equal(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), null, "unknown, never A free");
  // a seed prepared at the new epoch, read after the restore: readable again, its rows
  assert.equal((await put(dbx, c11(3, 0, 1, true, 1, E3, [row(A, T("10:00"))], T("11:56"), T("09:00")))).status, 200);
  assert.deepEqual(await AS.prLedgerRead(dbx, [A], T("11:00"), new Date()), { [A]: T("10:00") });
  // the other epoch moves (lib/submitstore.ts ledgerMainReset, prLedgerC11Rollout) after a restore: above too
  const later = snap(db);
  restoreSnap(db, backup);
  NOW_MS += 60_000;
  db.prepare("UPDATE main_sync SET observed_at = ? WHERE k = 1").run(iso(NOW_MS - 60_000));
  assert.equal(await store.mainSync({ commit: "1".repeat(40), base: null, expect: MAIN, expectSync: null, syncId: "sync-r18-1", seq: 1, reset: true,
    more: false, observedAt: iso(NOW_MS), added: [], removed: [], facts: null }, new Date()), "ok");
  assert.deepEqual([head(db).epoch, head(db).invalid_reason, head(db).seeded], [NOW_MS, "main-reload", 0], "a full load after a restore: now in ms");
  restoreSnap(db, later);
  db.exec("UPDATE pr_ledger_c9_head SET from_at = NULL, epoch = 2");   // (a contract-10 head restored: the rollout moves it)
  AS.resetPrLedgerSchema();
  NOW_MS += 1;
  assert.equal((await put(dbx, { probe: true })).body.epoch, NOW_MS, "the rollout's invalidation: now in ms");
  // the epoch never goes back: a clock behind the stored epoch still moves it on by one
  db.prepare("UPDATE pr_ledger_c9_head SET epoch = ? WHERE k = 1").run(NOW_MS + 3_600_000);
  assert.equal((await put(dbx, inval("hidden"))).body.epoch, NOW_MS + 3_600_001);
  assert.ok(Number.isSafeInteger(NOW_MS + 3_600_001) && NOW_MS < 2 ** 53, "epochs stay safe integers");
});
