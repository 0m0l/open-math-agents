// Julian's contract 10 test vectors (pr-ingest r10, 718e5ee, docs/pr-ledger-put.md section 11, the block after
// "<!-- contract-10-vectors -->", copied verbatim into tests/pr_ledger_c10_vectors.jsonl), run against the site's
// receiver through its route: POST /api/queue {action: "pr_ledger_put", oidc} (app/api/queue/route.ts, OIDC stubbed as
// the PR ingester's pr-ingest.yml@main token, as tests/acceptroute.test.mjs does), on the D1 store's real tables
// (node:sqlite). "read" is the accept's own ledger SQL (lib/acceptshadow.ts prLedgerRead: ledgerKnown + ledgerFiling)
// for a receipt received at the site's through. One site, the 24 lines applied in order, each line its own test; every
// 400 and 409 is also checked to have changed nothing (section 3: no row, no state).
// Run: node --experimental-strip-types --no-warnings --test tests/acceptledger10.test.mjs   (Node 22.15+, node:sqlite)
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
    export const acceptHoldsEnv = () => null;`,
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
const AS = await import("../lib/acceptshadow.ts");
const { POST } = await import("../app/api/queue/route.ts");

const V = readFileSync(new URL("./pr_ledger_c10_vectors.jsonl", import.meta.url), "utf8").split("\n").filter((l) => l.trim()).map((l) => JSON.parse(l));
const MAIN = "e".repeat(40);

// the start (section 11): empty state, the site's clock at now, a usable main (40 x e, confirmed at now) without any path
AS.resetAcceptSchema(); AS.resetPrLedgerSchema();
const db = new DatabaseSync(":memory:"), dbx = d1(db);
globalThis.__store = new D1SubmitStore(dbx);
await globalThis.__store.init();
globalThis.__acc = { db: dbx, maxAgeMs: 1800000, credit: false, kill: false, prLedger: null, verify: async () => ({ ok: false, reason: "unsigned" }) };
if (V[0]?.now) NOW_MS = RealDate.parse(V[0].now);
const iso = (ms) => new RealDate(ms).toISOString();
db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, observed_at, obs_commit, gen, load_gen) VALUES (1, ?, ?, ?, ?, 1, 1)")
  .run(MAIN, iso(NOW_MS), iso(NOW_MS), MAIN);

// (contract 11, r12: the site now takes only contract 11 chunks. Contract 10's vectors are sent as an r12 sender would
// send the same chunk: from_at on a seed's final chunk (C11_FROM, before every receipt read here), null on every other;
// a seed's base_gen (null under contract 10) the site's doneGen. tests/acceptledger12.test.mjs runs contract 11's own, as contract 12.)
const C11_FROM = "2000-01-01T00:00:00.000Z";
// (contract 12, r14: and with "contract": 12 on every chunk and invalidate, as an r14 sender sends it)
const c11 = (body) => {
  if ("invalidate" in body && !("contract" in body)) return { ...body, contract: AS.PR_LEDGER_CONTRACT };
  if (!("gen" in body)) return body;
  if (!("contract" in body)) body = { ...body, contract: AS.PR_LEDGER_CONTRACT };
  let b = "from_at" in body ? body : { ...body, from_at: body.seed && body.final ? C11_FROM : null };
  if (b.seed && b.base_gen === null) {
    let done = 0;
    try { done = db.prepare("SELECT done_gen FROM pr_ledger_c9_head WHERE k = 1").get()?.done_gen ?? 0; } catch { /* (no head yet) */ }
    b = { ...b, base_gen: done };
  }
  return b;
};
/**
 * (r16 item 25; Codex + Neon review of c12 9c9cae7, P1: an invalidate sets epoch = max(epoch + 1, now in ms), never an
 * epoch issued before, even after a backup restore.) The vectors number epochs as contract 10 did, 0 then each
 * invalidate + 1; on their one clock ("now") the site's k-th epoch is now + k - 1 (k >= 1), 0 before any: EP.
 */
const EP = (k) => (k === 0 ? 0 : NOW_MS + k - 1);
const post = async (body) => {
  body = c11(body);
  const r = await POST(new Request("https://x.y/api/queue", { method: "POST", body: JSON.stringify({ action: "pr_ledger_put", oidc: "ingest", ...body }) }));
  return { status: r.status, body: await r.json() };
};
// every pr_ledger table, for "nothing changed"
const state = () => Object.fromEntries(["pr_ledger_c9_head", "pr_ledger_c9_rows", "pr_ledger_c9_stage"].map((t) => {
  try { return [t, db.prepare(`SELECT * FROM ${t} ORDER BY 1, 2`).all().map((x) => ({ ...x }))]; } catch { return [t, null]; }
}));
const read = async (paths) => {
  let through = null;
  try { through = db.prepare("SELECT through_at FROM pr_ledger_c9_head WHERE k = 1").get()?.through_at ?? null; } catch { /* (no head yet) */ }
  return AS.prLedgerRead(dbx, paths, through ?? iso(NOW_MS), new Date());
};

const results = [];
for (const v of V) {
  test(`contract 10 vector ${v.n} (docs/pr-ledger-put.md section 11)`, async () => {
    try {
      if (v.now) NOW_MS = RealDate.parse(v.now);
      if (v.main?.blobs) for (const [p, b] of Object.entries(v.main.blobs)) {
        db.prepare("INSERT INTO main_files (path, blob, load_gen) VALUES (?, ?, 1) ON CONFLICT (path) DO UPDATE SET blob = excluded.blob, load_gen = 1").run(p, b);
      }
      if (v.main && "observed" in v.main) {
        db.prepare("UPDATE main_sync SET observed_at = ? WHERE k = 1").run(v.main.observed === null ? null : iso(NOW_MS - v.main.observed * 60_000));
      }
      if (v.request) {
        const before = state();
        const r = await post(typeof v.request.epoch === "number" ? { ...v.request, epoch: EP(v.request.epoch) } : v.request);
        assert.equal(r.status, v.status, `status (${JSON.stringify(r.body)})`);
        if (v.status === 409) assert.deepEqual(r.body, { error: v.error });
        if (v.status !== 200) assert.deepEqual(state(), before, "a 400 or 409 changes nothing");
        if (v.status === 200) {
          for (const k of ["ok", "contract", "applied", "throughAt", "seeded", "gen", "doneGen", "mainSha", "epoch"]) {
            assert.ok(Object.prototype.hasOwnProperty.call(r.body, k), `the answer's ${k} (every key, section 4)`);
          }
          assert.equal(Object.keys(r.body).length, 9, "no other key");
          assert.equal(r.body.contract, AS.PR_LEDGER_CONTRACT);
          // (the vectors' contract: 10 is the site's contract now, checked above)
          for (const [k, x] of Object.entries(v.answer ?? {})) if (k !== "contract") assert.deepEqual(r.body[k], k === "epoch" ? EP(x) : x, `answer.${k}`);
        }
      }
      if (v.read !== undefined) {
        const got = await read(v.read === "unknown" ? ["proofs/a.lean"] : Object.keys(v.read));
        assert.deepEqual(got === null ? "unknown" : got, v.read, "read");
      }
      results.push([v.n, "pass"]);
    } catch (e) { results.push([v.n, "FAIL"]); throw e; }
  });
}
test("all 24 vectors ran", () => {
  assert.equal(V.length, 24);
  console.log(`contract 10 vectors: ${results.filter((x) => x[1] === "pass").length}/${V.length} pass`, JSON.stringify(results));
});

// --- beyond the vectors: the seed's replace in pieces (> PR_LEDGER_MAX_ROWS), a cut-short publish resumed, a delta never deletes
test("a seed of more than PR_LEDGER_MAX_ROWS rows in chunks replaces the ledger in the batch that completes it; a delta deletes nothing", async () => {
  const p = (i) => `proofs/z${String(i).padStart(5, "0")}.lean`;
  const row = (i, at = "2026-12-18T10:00:00.000Z") => ({ path: p(i), filing_at: at, pr: 9, merged: false, blob: null });
  const probe = (await post({ probe: true })).body;
  const ep = probe.epoch;
  let gen = probe.gen + 1;
  // a seed of 5,000 paths in three chunks
  const all = Array.from({ length: 5000 }, (_, i) => row(i));
  for (let part = 0; part < 3; part++) {
    const r = await post({ gen, part, parts: 3, seed: true, base_gen: null, final: part === 2, through_at: part === 2 ? "2026-12-18T11:50:00.000Z" : null,
      epoch: ep, rows: all.slice(part * 2000, part * 2000 + 2000) });
    assert.equal(r.status, 200, JSON.stringify(r.body));
  }
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_rows").get().n, 5000, "only the seed's rows (vector 16's c and the rest replaced)");
  // a delta adds and frees, deletes nothing
  const done = gen;
  gen++;
  assert.equal((await post({ gen, part: 0, parts: 1, seed: false, base_gen: done, final: true, through_at: "2026-12-18T11:51:00.000Z", epoch: ep,
    rows: [row(9999), { path: p(0), filing_at: null, pr: null, merged: false, blob: null }] })).status, 200);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_rows").get().n, 5001);
  // a seed of 3 paths (2 of them old) replaces 5,001 rows
  gen++;
  assert.equal((await post({ gen, part: 0, parts: 1, seed: true, base_gen: null, final: true, through_at: "2026-12-18T11:52:00.000Z", epoch: ep,
    rows: [row(1), row(2), row(77777, "2026-12-18T11:00:00.000Z")] })).status, 200);
  assert.deepEqual(db.prepare("SELECT path FROM pr_ledger_c9_rows ORDER BY path").all().map((x) => x.path), [p(1), p(2), p(77777)]);
  // an empty seed: no holds at all
  gen++;
  assert.equal((await post({ gen, part: 0, parts: 1, seed: true, base_gen: null, final: true, through_at: "2026-12-18T11:53:00.000Z", epoch: ep, rows: [] })).status, 200);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_rows").get().n, 0);
  assert.deepEqual(await read([p(1)]), { [p(1)]: null });
});

test("a seed's publish cut short keeps the old rows (unknown meanwhile); its final chunk sent again resumes and completes the replace", async () => {
  const p = (i) => `proofs/y${String(i).padStart(5, "0")}.lean`;
  const row = (i) => ({ path: p(i), filing_at: "2026-12-18T10:00:00.000Z", pr: 3, merged: false, blob: null });
  let a = (await post({ probe: true })).body;
  let gen = a.gen + 1;
  assert.equal((await post({ gen, part: 0, parts: 1, seed: true, base_gen: null, final: true, through_at: "2026-12-18T11:54:00.000Z", epoch: a.epoch, rows: [row(0), row(1)] })).status, 200);
  // the next seed (2,500 rows, one final chunk): its first piece's batch goes, the next batch fails (the Worker cut short)
  gen++;
  const rows = Array.from({ length: 2000 }, (_, i) => row(100 + i));
  // (two parts: 2,000 + 500, the final one's request publishes in two pieces)
  assert.equal((await post({ gen, part: 0, parts: 2, seed: true, base_gen: null, final: false, through_at: null, epoch: a.epoch, rows })).status, 200);
  const raw = globalThis.__acc.db;
  let n = -100;   // (contract 11: the schema's batches on a new handle, two, are not counted)
  const cut = { prepare: raw.prepare.bind(raw), batch: async (s) => { if (++n === 2) throw new Error("cut short"); return raw.batch(s); } };
  await AS.ensurePrLedgerSchema(cut); n = 0;   // (the schema's batch, once per db object, not counted)
  globalThis.__acc = { ...globalThis.__acc, db: cut };
  const last = Array.from({ length: 500 }, (_, i) => row(5000 + i));
  await assert.rejects(post({ gen, part: 1, parts: 2, seed: true, base_gen: null, final: true, through_at: "2026-12-18T11:55:00.000Z", epoch: a.epoch, rows: last }));
  globalThis.__acc = { ...globalThis.__acc, db: raw };
  assert.equal(await read([p(0)]), null, "unknown while the generation is publishing");
  assert.ok(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_rows WHERE path IN (?, ?)").get(p(0), p(1)).n === 2, "nothing deleted by the cut-short request");
  // the same final chunk sent again: resumed, completed, replaced
  const r = await post({ gen, part: 1, parts: 2, seed: true, base_gen: null, final: true, through_at: "2026-12-18T11:55:00.000Z", epoch: a.epoch, rows: last });
  assert.equal(r.status, 200, JSON.stringify(r.body));
  assert.deepEqual([r.body.doneGen, r.body.seeded], [gen, true]);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_rows").get().n, 2500);
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_rows WHERE gen != ?").get(gen).n, 0);
  assert.deepEqual(await read([p(0), p(100)]), { [p(0)]: null, [p(100)]: "2026-12-18T10:00:00.000Z" });
});

test("an invalidate during a seed's publish: the replace never runs for it (its op lost the head)", async () => {
  const p = (i) => `proofs/x${String(i).padStart(5, "0")}.lean`;
  const row = (i) => ({ path: p(i), filing_at: "2026-12-18T10:00:00.000Z", pr: 4, merged: false, blob: null });
  let a = (await post({ probe: true })).body;
  let gen = a.gen + 1;
  assert.equal((await post({ gen, part: 0, parts: 1, seed: true, base_gen: null, final: true, through_at: "2026-12-18T11:56:00.000Z", epoch: a.epoch, rows: [row(0)] })).status, 200);
  gen++;
  const rows = Array.from({ length: 2000 }, (_, i) => row(100 + i));
  assert.equal((await post({ gen, part: 0, parts: 2, seed: true, base_gen: null, final: false, through_at: null, epoch: a.epoch, rows })).status, 200);
  // the final request: its first batch goes; before its second, an invalidate lands
  let n = -100;   // (contract 11: the schema's batches on a new handle, two, are not counted)
  const raw = globalThis.__acc.db;
  const racy = { prepare: raw.prepare.bind(raw), batch: async (s) => {
    if (++n === 2) await AS.prLedgerPut(raw, AS.parsePrLedgerPut({ invalidate: true, reason: "hidden", contract: 12 }, new Date()), new Date());
    return raw.batch(s);
  } };
  await AS.ensurePrLedgerSchema(racy); n = 0;   // (the schema's batch, once per db object, not counted)
  globalThis.__acc = { ...globalThis.__acc, db: racy };
  const r = await post({ gen, part: 1, parts: 2, seed: true, base_gen: null, final: true, through_at: "2026-12-18T11:57:00.000Z", epoch: a.epoch, rows: [row(9000)] });
  globalThis.__acc = { ...globalThis.__acc, db: raw };
  assert.equal(r.status, 200);
  assert.equal(r.body.seeded, false, "the invalidate holds");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM pr_ledger_c9_rows WHERE path = ?").get(p(0)).n, 1, "the old row kept: no replace");
  assert.equal(await read([p(0)]), null, "unknown");
});
