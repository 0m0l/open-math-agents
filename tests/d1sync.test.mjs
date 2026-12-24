// Unit tests of the incremental D1 catalogue import (scripts/d1sync.mjs) against a local SQLite database: no network,
// no Cloudflare. An incremental import must leave the database exactly as a full import of the same file would, as
// far as the site's queries can tell (lib/d1.ts: rows by key, FTS5 MATCH ordered by bm25).
// Run: node --no-warnings --test tests/d1sync.test.mjs   (Node 22.13+, for node:sqlite)
import { createHash } from "node:crypto";
import { test } from "node:test";
import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import { verifyCatalogue, splitStatements, parseInsert, classify, diff, sync, packRequests } from "../scripts/d1sync.mjs";

// ---- fixtures: the same statements as scripts/build_data.mjs writes, for a handful of rows --------------------
const q = (s) => "'" + String(s).replace(/'/g, "''") + "'";
const PART = 40; // build_data splits at 12,000 characters; small here so that part counts change
const parts = (s) => { const out = []; for (let i = 0; i < s.length || i === 0; i += PART) out.push(s.slice(i, i + PART)); return out; };
const FTS_DDL = "CREATE VIRTUAL TABLE fts USING fts5(id UNINDEXED, title, statement, decl, extra, tokenize = 'unicode61 remove_diacritics 2', prefix = '2 3 4');";

function coreSql(problems, files, version, ftsDdl = FTS_DDL) {
  const out = [
    "DROP TABLE IF EXISTS problem;", "DROP TABLE IF EXISTS fts;", "DROP TABLE IF EXISTS upstream_file;",
    "CREATE TABLE problem (id TEXT NOT NULL, part INTEGER NOT NULL, data TEXT NOT NULL, PRIMARY KEY (id, part));",
    ftsDdl,
    "CREATE TABLE upstream_file (path TEXT NOT NULL, part INTEGER NOT NULL, content TEXT NOT NULL, PRIMARY KEY (path, part));",
    "CREATE TABLE IF NOT EXISTS meta (k TEXT PRIMARY KEY, v TEXT NOT NULL);",
  ];
  for (const p of problems) {
    parts(JSON.stringify({ statement: p.statement })).forEach((s, i) => out.push(`INSERT INTO problem VALUES (${q(p.id)}, ${i}, ${q(s)});`));
    out.push(`INSERT INTO fts (id, title, statement, decl, extra) VALUES (${q(p.id)}, ${q(p.title)}, ${q(p.statement)}, ${q(p.decl ?? "")}, ${q(p.extra ?? "")});`);
  }
  for (const [path, content] of Object.entries(files)) parts(content).forEach((s, i) => out.push(`INSERT INTO upstream_file VALUES (${q(path)}, ${i}, ${q(s)});`));
  version = stamp(out.join("\n") + "\n", "core", version);
  out.push(`INSERT OR REPLACE INTO meta VALUES ('version', ${q(version)});`);
  return out.join("\n") + "\n";
}

function moSql(questions, buckets, version) {
  const out = [
    "DROP TABLE IF EXISTS mo_detail;", "DROP TABLE IF EXISTS mo_fts;", "CREATE TABLE IF NOT EXISTS meta (k TEXT PRIMARY KEY, v TEXT NOT NULL);",
    "CREATE TABLE mo_detail (b INTEGER PRIMARY KEY, data TEXT NOT NULL);",
    "CREATE VIRTUAL TABLE mo_fts USING fts5(title, statement, extra, content = '', columnsize = 0, tokenize = 'unicode61 remove_diacritics 2', prefix = '2 3 4');",
  ];
  const by = new Map();
  for (const m of questions) { const b = m.qid % buckets; if (!by.has(b)) by.set(b, {}); by.get(b)[`mo-${m.qid}`] = { statement: m.statement }; }
  for (const [b, obj] of by) out.push(`INSERT INTO mo_detail VALUES (${b}, ${q(JSON.stringify(obj))});`);
  for (const m of questions) out.push(`INSERT INTO mo_fts (rowid, title, statement, extra) VALUES (${m.qid}, ${q(m.title)}, ${q(m.statement)}, ${q(m.extra)});`);
  version = stamp(out.join("\n") + "\n", "mo", version);
  out.push(`INSERT OR REPLACE INTO meta VALUES ('version_mo', ${q(version)});`);
  return out.join("\n") + "\n";
}

// rows that never change, as most of the catalogue between two deploys
const FILL = Array.from({ length: 40 }, (_, i) => ({ id: `oeis.a${1000 + i}`, title: `OEIS A${1000 + i} conjecture`, statement: `Is sequence A${1000 + i} eventually periodic? Primes ${i}.`, extra: "OEIS number theory" }));
const MFILL = Array.from({ length: 40 }, (_, i) => ({ qid: 1000 + i, title: `Question ${i} on prime graphs`, statement: `Text ${i} about colourings and primes.`, extra: "MathOverflow co.combinatorics" }));
const P1 = [
  ...FILL,
  { id: "erdos.1", title: "Erdős primes in progressions", statement: "Every set of naturals with divergent reciprocal sum contains arbitrarily long arithmetic progressions; it's open.", decl: "Erdos1 main", extra: "Erdős Problems number theory erdos 1" },
  { id: "erdos.1.variants.a", title: "Erdős primes in progressions", statement: "Variant; same title on purpose (bm25 ties).", decl: "Erdos1 variants a", extra: "Erdős Problems" },
  { id: "collatz", title: "Collatz conjecture", statement: "Does 3n+1 always reach 1?", extra: "Wikipedia dynamics" },
  { id: "goldbach", title: "Goldbach's conjecture", statement: "Every even integer greater than 2 is a sum of two primes; semicolons; and 'quotes'.", extra: "Wikipedia number theory" },
  { id: "twin", title: "Twin prime conjecture", statement: "Infinitely many primes p with p+2 prime.", extra: "Wikipedia number theory" },
];
const F1 = { "FormalConjectures/A.lean": "theorem a : True := trivial -- a long enough file to take two parts", "FormalConjectures/B.lean": "def b := 1" };
const P2 = [
  ...FILL,
  { ...P1[40], statement: "Short now." },                                     // changed: fewer parts
  P1[41],                                                                     // unchanged
  { ...P1[42], title: "Collatz (3n+1) conjecture" },                          // changed: title only (fts)
  // goldbach removed
  P1[44],
  { id: "legendre", title: "Legendre's conjecture", statement: "A prime between consecutive squares, for every n; a statement long enough for two parts.", extra: "Wikipedia number theory primes" },
];
const F2 = { "FormalConjectures/A.lean": "theorem a : True := trivial", "FormalConjectures/C.lean": "def c := 2" };
const M1 = [
  ...MFILL,
  { qid: 101, title: "Prime gaps and sieves", statement: "Bounded gaps between primes?", extra: "MathOverflow nt.number-theory" },
  { qid: 202, title: "Graph colouring of planar graphs", statement: "Four colours, a proof without computers?", extra: "MathOverflow co.combinatorics" },
  { qid: 303, title: "Riemann zeta zeros", statement: "Simple zeros of zeta?", extra: "MathOverflow nt.number-theory" },
  { qid: 404, title: "Primes in short intervals", statement: "Primes between x and x + x^0.5?", extra: "MathOverflow nt.number-theory" },
];
const M2 = [
  ...MFILL,
  M1[40],
  { ...M1[41], statement: "Four colours: a human-readable proof?" },          // changed
  // 303 removed (formalized: moved to the core tables)
  M1[43],
  { qid: 505, title: "Prime factors of Fermat numbers", statement: "Are Fermat numbers squarefree?", extra: "MathOverflow nt.number-theory" },
];

// ---- a SQLite database behind the interface sync() expects ---------------------------------------------------
function sqliteDb() {
  const d = new DatabaseSync(":memory:");
  const run = (stmts) => { let n = 0; for (const s of stmts) n += Number(d.prepare(s).run().changes); return n; };
  return {
    d,
    query: async (sql, params = []) => d.prepare(sql).all(...params),
    exec: async (stmts) => run(stmts),
    importFull: async (stmts) => run(stmts),
  };
}

const CORE_QUERIES = ['"erdo"*', '"prime"*', '"co"*', '"conjecture"*', '"prime"* AND "numb"*', '"collatz"* OR "legendre"*', '"3n"*'];
const MO_QUERIES = ['"prime"*', '"pr"*', '"graph"*', '"zeta"*', '"four"* AND "colours"*', '"fermat"*'];

/** What the site can see: rows by key, and search results in bm25 order with their scores. */
function snapshot(d, part) {
  const all = (s, ...p) => d.prepare(s).all(...p).map((r) => ({ ...r }));
  if (part === "core") {
    return {
      problem: all("SELECT id, part, data FROM problem ORDER BY id, part"),
      upstream: all("SELECT path, part, content FROM upstream_file ORDER BY path, part"),
      fts: all("SELECT id, title, statement, decl, extra FROM fts ORDER BY id"),
      search: CORE_QUERIES.map((m) => all("SELECT id, round(bm25(fts, 0.0, 4.0, 1.0, 2.0, 1.5), 9) AS s FROM fts WHERE fts MATCH ? ORDER BY bm25(fts, 0.0, 4.0, 1.0, 2.0, 1.5), id LIMIT 2000", m)),
      meta: all("SELECT k, v FROM meta ORDER BY k"),
    };
  }
  return {
    detail: all("SELECT b, data FROM mo_detail ORDER BY b"),
    search: MO_QUERIES.map((m) => all("SELECT rowid AS n, round(bm25(mo_fts, 4.0, 1.0, 1.5), 9) AS s FROM mo_fts WHERE mo_fts MATCH ? ORDER BY bm25(mo_fts, 4.0, 1.0, 1.5), rowid LIMIT 2000", m)),
    meta: all("SELECT k, v FROM meta ORDER BY k"),
  };
}
const manifest = (d) => d.prepare("SELECT part, k, h FROM sync_manifest ORDER BY part, k").all().map((r) => ({ ...r }));

// ---- parsing ---------------------------------------------------------------------------------------------------
test("split: ';' and quotes inside strings do not split", () => {
  const s = splitStatements("INSERT INTO t VALUES ('a;b', 'it''s; fine');\nINSERT INTO t VALUES ('x\ny');\n");
  assert.deepEqual(s, ["INSERT INTO t VALUES ('a;b', 'it''s; fine');", "INSERT INTO t VALUES ('x\ny');"]);
  assert.throws(() => splitStatements("INSERT INTO t VALUES ('open;"));
});

test("parseInsert: literals kept verbatim, anything else refused", () => {
  assert.deepEqual(parseInsert("INSERT INTO problem VALUES ('a''b', 0, '{\"x\":\"(1, 2)\"}');"), { table: "problem", cols: null, vals: ["'a''b'", "0", "'{\"x\":\"(1, 2)\"}'"] });
  assert.deepEqual(parseInsert("INSERT INTO mo_fts (rowid, title, statement, extra) VALUES (7, 't', 's', NULL);").vals, ["7", "'t'", "'s'", "NULL"]);
  assert.equal(parseInsert("INSERT INTO problem VALUES ('a', lower('b'), 'c');"), null);
  assert.equal(parseInsert("INSERT INTO problem SELECT * FROM x;"), null);
  assert.equal(parseInsert("INSERT INTO problem VALUES ('a', 0, 'c'); DROP TABLE x;"), null);
});

test("classify: keys, version trailer, schema hash, unknown tables", () => {
  const c = classify(splitStatements(coreSql(P1, F1, "v1")), "core");
  assert.equal(c.trailer.length, 1);
  assert.ok(c.rows.has(JSON.stringify(["problem", "'collatz'", "0"])));
  assert.ok(c.rows.has(JSON.stringify(["fts", "'goldbach'"])));
  assert.ok(c.rows.has(JSON.stringify(["upstream_file", "'FormalConjectures/A.lean'", "1"])));
  // same schema whatever the rows; another FTS definition (say, without prefix indexes) is another schema
  assert.equal(classify(splitStatements(coreSql(P2, F2, "v2")), "core").schema, c.schema);
  assert.notEqual(classify(splitStatements(coreSql(P1, F1, "v1", FTS_DDL.replace(", prefix = '2 3 4'", ""))), "core").schema, c.schema);
  assert.throws(() => classify(["INSERT INTO other VALUES (1);"], "core"), /not part of core/);
  assert.throws(() => classify(["INSERT INTO mo_detail VALUES (1, 'x');"], "core"), /not part of core/);
  assert.throws(() => classify(["UPDATE problem SET data = 'x';"], "core"), /unrecognised/);
  assert.throws(() => classify(["INSERT INTO problem VALUES ('a', 0, 'x');", "INSERT INTO problem VALUES ('a', 0, 'y');"], "core"), /duplicate/);
});

test("diff: new, changed and removed rows", () => {
  const rows = new Map([["a", { h: "1" }], ["b", { h: "2" }], ["c", { h: "3" }]]);
  assert.deepEqual(diff(new Map([["a", "1"], ["b", "x"], ["d", "4"]]), rows), { add: ["c"], change: ["b"], remove: ["d"] });
});

test("packRequests: groups never split, size bounded", () => {
  const g = [["a".repeat(50), "b".repeat(50)], ["c".repeat(50)], ["d".repeat(120)]];
  assert.deepEqual(packRequests(g, 160).map((r) => r.length), [3, 1]);
});

// ---- end to end ------------------------------------------------------------------------------------------------
for (const [part, v1, v2] of [["core", coreSql(P1, F1, "v1"), coreSql(P2, F2, "v2")], ["mo", moSql(M1, 3, "m1"), moSql(M2, 3, "m2")]]) {
  test(`${part}: an incremental import leaves what a full import leaves`, async () => {
    const inc = sqliteDb();
    const r1 = await sync(inc, part, v1);
    assert.equal(r1.mode, "full");
    assert.equal(r1.reason, "no manifest yet");
    const same = await sync(inc, part, v1);
    assert.equal(same.mode, "incremental");
    assert.equal(same.add + same.change + same.remove, 0);
    const r2 = await sync(inc, part, v2);
    assert.equal(r2.mode, "incremental");
    assert.ok(r2.add > 0 && r2.change > 0 && r2.remove > 0, JSON.stringify(r2));

    const fresh = sqliteDb();
    const f = await sync(fresh, part, v2, { full: true });
    assert.equal(f.mode, "full");
    assert.deepEqual(snapshot(inc.d, part), snapshot(fresh.d, part));
    assert.deepEqual(manifest(inc.d), manifest(fresh.d));
    assert.ok(r2.writes < f.writes, `incremental ${r2.writes} rows, full ${f.writes}`);
    const hits = snapshot(inc.d, part).search.flat().map((r) => r.id ?? r.n);
    if (part === "mo") {
      inc.d.exec("INSERT INTO mo_fts (mo_fts) VALUES ('integrity-check');"); // throws if the index lost track of a row
      assert.ok(hits.includes(505) && !hits.includes(303));
    } else {
      assert.ok(hits.includes("legendre") && !hits.includes("goldbach"));
    }
  });

  test(`${part}: a run that stops after any statement is finished by the next one`, async () => {
    // D1 may run a request's statements one by one: stop after each possible statement, then run again
    for (let stopAt = 0; ; stopAt++) {
      const inc = sqliteDb();
      await sync(inc, part, v1);
      let n = 0;
      const exec = async (stmts) => { let w = 0; for (const s of stmts) { if (n++ === stopAt) throw new Error("network down"); w += await inc.exec([s]); } return w; };
      const stopped = await sync({ ...inc, exec }, part, v2).then(() => false, () => true);
      const r = await sync(inc, part, v2);
      assert.equal(r.mode, "incremental");
      const fresh = sqliteDb();
      await sync(fresh, part, v2, { full: true });
      assert.deepEqual(snapshot(inc.d, part), snapshot(fresh.d, part), `stopped after ${stopAt} statements`);
      assert.deepEqual(manifest(inc.d), manifest(fresh.d));
      if (part === "mo") inc.d.exec("INSERT INTO mo_fts (mo_fts) VALUES ('integrity-check');");
      if (!stopped) break; // every statement of the plan has been a stopping point
    }
  });
}

test("fallbacks: forced, schema change, manifest out of step, unreadable file", async () => {
  const db = sqliteDb();
  await sync(db, "core", coreSql(P1, F1, "v1"));
  assert.equal((await sync(db, "core", coreSql(P2, F2, "v2"), { full: true })).reason, "asked for");
  // dropping the prefix indexes is a schema change: full import
  const noPrefix = coreSql(P2, F2, "v3", FTS_DDL.replace(", prefix = '2 3 4'", ""));
  assert.equal((await sync(db, "core", noPrefix)).reason, "schema or importer changed");
  assert.equal((await sync(db, "core", noPrefix)).mode, "incremental");
  // a row written behind the importer's back
  db.d.exec("INSERT INTO problem VALUES ('stray', 0, '{}');");
  assert.match((await sync(db, "core", noPrefix)).reason, /out of step with problem/);
  // A file outside the supported grammar cannot authorize a rebuild.
  const body = coreSql(P2, F2, "v4").split("INSERT OR REPLACE INTO meta")[0] + "INSERT INTO problem SELECT 'x', 0, '{}';\n";
  const odd = body + `INSERT OR REPLACE INTO meta VALUES ('version', '${stamp(body, "core", "v4")}');\n`;
  await assert.rejects(sync(db, "core", odd), /unrecognised/);
  assert.equal((await sync(db, "core", noPrefix)).mode, "incremental");
});

test("most rows replaced: full import instead", async () => {
  const db = sqliteDb();
  await sync(db, "core", coreSql(P1, F1, "v1"));
  const renamed = P1.map((p) => ({ ...p, id: p.id + ".v2" }));
  assert.equal((await sync(db, "core", coreSql(renamed, { "Other.lean": "x" }, "v2"))).reason, "most rows changed");
});

test("dry run: nothing written", async () => {
  const db = sqliteDb();
  await sync(db, "mo", moSql(M1, 3, "m1"));
  const before = snapshot(db.d, "mo");
  const r = await sync(db, "mo", moSql(M2, 3, "m2"), { dryRun: true });
  assert.equal(r.mode, "incremental");
  assert.ok(r.estimate > 0);
  assert.deepEqual(snapshot(db.d, "mo"), before);
});

test("skip only a complete matching import, including when rolling back an interrupted update", async () => {
  for (const [part, sql, key] of [["core", coreSql(P1, F1, "v1"), "version"], ["mo", moSql(M1, 10, "v1"), "version_mo"]]) {
    const db = sqliteDb();
    await sync(db, part, sql);
    const before = snapshot(db.d, part);
    const opt = { ifChanged: true };
    assert.equal((await sync(db, part, sql, opt)).mode, "unchanged");
    await db.exec([`INSERT INTO meta VALUES ('sync_${part}_running','interrupted')`,
      part === "core" ? "DELETE FROM problem WHERE id='collatz'" : "DELETE FROM mo_detail"]);
    assert.equal((await sync(db, part, sql, opt)).mode, "full");
    assert.deepEqual(snapshot(db.d, part), before);
    await db.exec([`DELETE FROM meta WHERE k='sync_${part}'`]);
    assert.equal((await sync(db, part, sql, opt)).mode, "full");
    await db.exec([`UPDATE meta SET v='v0' WHERE k='${key}'`]);
    assert.equal((await sync(db, part, sql, opt)).mode, "incremental");
    assert.equal((await sync(db, part, sql, { ...opt, full: true })).mode, "full");
    db.d.close();
  }
});

test("full repair cannot reuse a stale version when completion is ambiguous", async (t) => {
  const fs = await import("node:fs");
  const { spawnSync } = await import("node:child_process");
  const d = fs.mkdtempSync((await import("node:os")).tmpdir() + "/oma-import-");
  t.after(() => fs.rmSync(d, { recursive: true, force: true }));
  fs.mkdirSync(d + "/scripts");
  fs.mkdirSync(d + "/data/gen", { recursive: true });
  for (const file of ["seed_d1.mjs", "d1sync.mjs"])
    fs.copyFileSync(new URL("../scripts/" + file, import.meta.url), d + "/scripts/" + file);
  const sql = coreSql(P1, F1, "old");
  const version = parseInsert(splitStatements(sql).at(-1)).vals[1].slice(1, -1);
  fs.writeFileSync(d + "/data/gen/version.txt", version);
  fs.writeFileSync(d + "/data/gen/catalog.sql", sql);
  fs.writeFileSync(d + "/fake.mjs", `
    globalThis.setTimeout = cb => cb();
    let receipt, checks = 0, polls = 0;
    const mode = process.env.CASE;
    globalThis.fetch = async (url, opts) => {
      if (mode === "local" && !opts) return { json: async () => [{ name: "catalog", id: "local" }] };
      if (opts.redirect !== "error") throw Error("unsafe redirect policy");
      const ok = result => ({ ok: true, json: async () => ({ success: true, result }) });
      if (mode === "local") {
        console.log("mutation");
        return { ok: false, status: 503, json: async () => ({}) };
      }
      if (opts.method === "PUT") {
        if (mode === "lost_upload") { console.log("mutation"); throw Error("private-upload-detail"); }
        receipt = opts.body.match(/'import_core', '([a-f0-9-]+)'/)?.[1];
        return ok({});
      }
      const { action, sql } = JSON.parse(opts.body);
      if (mode === "bad_init" && action === "init") return ok({ status: "error", filename: "fixture" });
      if (action === "init") return ok({ upload_url: "mock", filename: "fixture" });
      if (action === "ingest") {
        if (mode === "bad_init") console.log("unexpected ingest");
        if (mode === "bad_envelope") return ok({ status: "complete", success: "false" });
        if (mode === "bad_result") return ok({ status: "complete", result: { success: null } });
        if (mode === "active_missing") return ok({ status: "active" });
        if (mode === "active_empty") return ok({ status: "active", at_bookmark: "" });
        if (mode.startsWith("active")) return ok({ status: "active", at_bookmark: "one", success: true });
        if (mode === "missing") return ok({});
        if (mode === "unknown") return ok({ status: "unknown" });
        if (mode === "contradiction") return ok({ status: "complete", error: "failed" });
        if (mode === "pending_poll" || mode === "failed_poll") return ok({ status: "pending", at_bookmark: "test" });
        if (mode === "empty_receipt" || mode === "complete" || mode === "stale" || mode === "receipt_error") return ok({ status: "complete" });
        if (mode === "stale_poll") return ok({ status: "pending", at_bookmark: "fixture" });
        if (mode === "lost_ingest") {
          console.log("mutation");
          throw Error("lost response");
        }
        return ok({ status: mode === "failed" ? "error" : "pending" });
      }
      if (action === "poll") {
        if (mode.startsWith("active")) {
          if (JSON.parse(opts.body).current_bookmark !== "one") throw Error("wrong poll");
          if (mode === "active_changed") return ok({ status: "complete", at_bookmark: "other" });
          polls++;
          if (mode === "active_exhausted") console.log("poll");
          if (mode === "active_exhausted" || polls === 1) return ok({ status: "active", at_bookmark: "one" });
          return ok({ status: "complete", success: true });
        }
        if (mode === "pending_poll") return ok({ status: "pending" });
        if (mode === "failed_poll") return ok({ status: "complete", success: false });
        return ok({ status: "complete" });
      }
      if (sql?.startsWith("SELECT")) {
        checks++;
        if (mode === "empty_receipt") return ok([{ success: true, results: [] }]);
        if (mode === "receipt_error") return ok([{ success: true, error: "failed", results: [{ v: receipt }] }]);
        if (mode === "read_retry" && checks === 1) throw Error("transient read failure");
        const ready = (mode.startsWith("active") || mode === "bad_envelope" || mode === "bad_result") ? mode !== "active_stale" : ["missing", "unknown", "contradiction", "pending_poll", "failed_poll", "complete"].includes(mode) || (!["failed", "pending", "stale", "stale_poll"].includes(mode) && checks >= 2);
        return ok([{ success: process.env.CASE !== "bad_read", results: [{ v: ready && receipt ? receipt : "old" }] }]);
      }
      console.log("post-import");
      if (checks < (mode === "complete" || mode === "active" ? 1 : 2) || (mode === "active" && polls !== 2)) throw Error("premature post-import work");
      if (mode === "unconfirmed") return ok([{}]);
      if (mode === "write_errors") return ok([{ success: true, errors: ["failed"] }]);
      if (mode.startsWith("lost_write")) {
        console.log("mutation");
        if (mode === "lost_write") throw Error("lost response");
        return { ok: false, status: Number(mode.slice(-3)), json: async () => ({}) };
      }
      return ok([{ success: process.env.CASE !== "bad_write", meta: { rows_written: 1 } }]);
    };
  `);
  const invalid = ["bad_init", "bad_result", "bad_envelope", "active_empty", "active_missing", "active_changed", "active_exhausted", "missing", "unknown", "contradiction", "pending_poll", "failed_poll"];
  const ambiguous = ["lost_ingest", "lost_write", "lost_write_503", "lost_write_429"];
  for (const mode of ["local", "empty_receipt", "active", "active_stale", "lost_upload", ...invalid, "receipt_error", "write_errors", "failed", "pending", "bad_read", "bad_write", "unconfirmed", "finished", "read_retry", "stale", "stale_poll", "complete", ...ambiguous]) {
    const r = spawnSync(process.execPath, ["--import", "./fake.mjs", "scripts/seed_d1.mjs", mode === "local" ? "--local" : "--remote", "dummy", "dummy", "--full"],
      { cwd: d, env: { CASE: mode }, encoding: "utf8", timeout: 5000 });
    assert.ifError(r.error);
    if (mode === "local") {
      assert.notEqual(r.status, 0);
      assert.equal(r.stdout.match(/mutation/g)?.length, 1);
      assert.match(r.stderr, /unconfirmed local D1 batch/);
    } else if (mode === "lost_upload") {
      assert.notEqual(r.status, 0);
      assert.equal(r.stdout.match(/mutation/g)?.length, 1);
      assert.doesNotMatch(r.stdout, /post-import/);
      assert.doesNotMatch(r.stderr, /private-upload-detail/);
      assert.match(r.stderr, /unconfirmed upload/);
    } else if (invalid.includes(mode)) {
      assert.notEqual(r.status, 0, mode);
      if (mode === "active_exhausted") assert.equal(r.stdout.match(/^poll$/gm)?.length, 200);
      assert.doesNotMatch(r.stdout, /unexpected ingest/);
      assert.doesNotMatch(r.stdout, /post-import/, mode);
      assert.match(r.stderr, /import (error|pending)/, mode);
    } else if (mode === "empty_receipt" || mode === "active_stale" || mode === "receipt_error" || mode === "stale" || mode === "stale_poll") {
      assert.notEqual(r.status, 0);
      assert.doesNotMatch(r.stdout, /post-import/);
      assert.match(r.stderr, /missing import receipt/);
    } else if (ambiguous.includes(mode)) {
      assert.notEqual(r.status, 0);
      assert.equal(r.stdout.match(/^mutation$/gm)?.length, 1, mode);
      assert.match(r.stderr, /unconfirmed D1 request/);
    } else if (mode === "active" || mode === "finished" || mode === "read_retry" || mode === "complete") assert.equal(r.status, 0, r.stderr);
    else { assert.notEqual(r.status, 0); assert.match(r.stderr, ["bad_write", "unconfirmed", "write_errors"].includes(mode) ? /D1 query failed/ : /import (error|pending)/); }
  }
});

test("a third version cannot inherit rows left between a data write and its manifest update", async () => {
  for (const [part, a, b, c] of [
    ["core", coreSql(P1, F1, "a"), coreSql(P2, F2, "b"), coreSql(P1, F1, "c")],
    ["mo", moSql(M1, 3, "a"), moSql(M2, 3, "b"), moSql(M1, 3, "c")],
  ]) {
    const expected = sqliteDb();
    await sync(expected, part, c);
    for (let stop = 1; ; stop++) {
      const db = sqliteDb();
      await sync(db, part, a);
      let count = 0;
      const exec = async stmts => {
        for (const row of stmts) {
          if (++count === stop) throw new Error("interrupted");
          await db.exec([row]);
        }
        return 0;
      };
      try { await sync({ ...db, exec }, part, b); }
      catch (e) { assert.equal(e.message, "interrupted"); }
      await sync(db, part, c, { ifChanged: true });
      assert.deepEqual(snapshot(db.d, part), snapshot(expected.d, part), part + " interrupted at " + stop);
      assert.deepEqual(manifest(db.d), manifest(expected.d));
      db.d.close();
      if (count < stop) break;
    }
    expected.d.close();
  }
});

test("the first import after v1 rebuilds even with a clean but stale manifest", async () => {
  const { readFileSync } = await import("node:fs");
  const source = readFileSync(new URL("../scripts/d1sync.mjs", import.meta.url), "utf8");
  const legacy = source.replace(/export const IMPORTER = "[^"]+";/, 'export const IMPORTER = "d1sync-1";');
  const v1 = await import("data:text/javascript;base64," + Buffer.from(legacy).toString("base64"));
  for (const [part, sql] of [["core", coreSql(P1, F1, "same")], ["mo", moSql(M1, 3, "same")]]) {
    const db = sqliteDb();
    await v1.sync(db, part, sql);
    const intact = snapshot(db.d, part);
    const fresh = sqliteDb();
    await sync(fresh, part, sql);
    const expected = snapshot(fresh.d, part);
    fresh.d.close();
    await db.exec([part === "core" ? "DELETE FROM problem WHERE id='collatz'" : "DELETE FROM mo_detail"]);

    assert.notDeepEqual(snapshot(db.d, part), intact);
    assert.equal((await sync(db, part, sql, { ifChanged: true })).mode, "full");
    assert.deepEqual(snapshot(db.d, part), expected);
    assert.equal((await sync(db, part, sql, { ifChanged: true })).mode, "unchanged");
    db.d.close();
  }
});

function stamp(body, part, label) {
  // Keep distinct fixture revisions even when two versions have identical rows.
  const revision = parseInt(label, 36);
  return (part === "core" ? `abcdef012345-${revision}-2-` : `mo-${revision}-2-3-`) + createHash("sha256").update(body).digest("hex");
}

test("missing trailer, changed content and failed reads cannot initiate a write", async () => {
  for (const [part, sql] of [["core", coreSql(P1, F1, "v1")], ["mo", moSql(M1, 3, "m1")]]) {
    const v = parseInsert(splitStatements(sql).at(-1)).vals[1].slice(1, -1);
    verifyCatalogue(sql, part, v);
    const cut = sql.split("INSERT OR REPLACE INTO meta")[0];
    assert.throws(() => verifyCatalogue(cut, part, v));
    assert.throws(() => verifyCatalogue(sql.replace("CREATE","CReATE"), part, v), /hash/);
    assert.throws(() => verifyCatalogue(sql, part, v + "1"));
    const no = async () => assert.fail("unexpected write");
    const db = {query: async () => { throw Error("offline"); }, exec:no, importFull:no};
    await assert.rejects(sync(db, part, sql.replace("CREATE","CReATE"), {full:true}), /hash/);
    await assert.rejects(sync(db, part, sql.replace(v, "legacy"), { full: true }), /invalid catalogue version/);
    await assert.rejects(sync(db, part, sql, { expectedVersion: v.slice(0, -1) + (v.endsWith("0") ? "1" : "0") }), /trailer/);
    await assert.rejects(sync(db, part, cut, {full:true}), /trailer/);
    await assert.rejects(sync(db, part, sql), /offline/);
  }
});

test("an invalid bootstrap observation never warrants a full import", async () => {
  for (const result of [{}, [null], [{ name: "unrelated" }], [{ name: "meta" }, { name: "meta" }]]) {
    const db = { query: async () => result, importFull: async () => assert.fail("unexpected write") };
    await assert.rejects(sync(db, "core", coreSql(P1, F1, "v1")), /invalid table lookup/);
  }
});

test("reject malformed FTS high-water readings before the first write", async () => {
  const db = sqliteDb();
  await sync(db, "core", coreSql(P1, F1, "v1"));
  const before = snapshot(db.d, "core");
  const sql = coreSql(P2, F2, "v2");
  const query = db.query;
  for (const bad of [[], [{}], [{ r: 1 }], [{ r: 0 }], [{ r: 1.5 }], [{ r: "45" }],
    [{ r: 45 }, { r: 46 }], [{ r: Number.MAX_SAFE_INTEGER }]]) {
    db.query = (s, p) => s.startsWith("SELECT rowid AS r") ? bad : query(s, p);
    await assert.rejects(sync(db, "core", sql), /FTS rowid/);
    assert.deepEqual(snapshot(db.d, "core"), before);
  }
  db.query = query;
  assert.equal((await sync(db, "core", sql)).mode, "incremental");
});

test("do not send or split an indivisible group over the SQL byte budget", () => {
  assert.deepEqual(packRequests([["π", "x"]], 4), [["π", "x"]]);
  assert.throws(() => packRequests([["π", "x"]], 3), /byte budget/);
  assert.throws(() => packRequests([["ok"], ["a".repeat(90001)]]), /byte budget/);
});

test("refuse missing or repeated FTS manifest associations before writing", async () => {
  for (const r of [null, 1]) {
    const db = sqliteDb();
    await sync(db, "core", coreSql(P1, F1, "v1"));
    db.d.prepare("UPDATE sync_manifest SET r = ? WHERE r = 2").run(r);
    const before = snapshot(db.d, "core");
    await assert.rejects(sync(db, "core", coreSql(P2, F2, "v2")), /FTS rowid/);
    assert.deepEqual(snapshot(db.d, "core"), before);
  }
});

test("verify the FTS key before an update, including interrupted replay", async () => {
  for (const replay of [false, true]) {
    const db = sqliteDb();
    await sync(db, "core", coreSql(P1, F1, "v1"));
    const sql = coreSql(P2, F2, "v2");
    if (replay) db.d.prepare("INSERT INTO meta VALUES ('sync_core_running', ?)").run(createHash("sha256").update(sql).digest("base64url").slice(0, 22));
    const query = db.query;
    db.query = async (s, p) => {
      const rows = await query(s, p);
      if (s.startsWith("SELECT k, h, r FROM sync_manifest")) {
        const a = rows.find(x => x.r === 43), b = rows.find(x => x.r === 42);
        [a.r, b.r] = [b.r, a.r];
      }
      return rows;
    };
    const before = snapshot(db.d, "core");
    await assert.rejects(sync(db, "core", sql), /FTS rowid/);
    assert.deepEqual(snapshot(db.d, "core"), before);
  }
});

test("incremental plans reserve replay bytes before a dry run or a write", async () => {
  const db = sqliteDb();
  await sync(db, "core", coreSql(P1, F1, "v1"));
  const before = snapshot(db.d, "core");
  const sql = coreSql([...P1, { id: "new", title: "x".repeat(89720), statement: "ok" }], F1, "v2");
  for (const dryRun of [true, false]) {
    await assert.rejects(sync(db, "core", sql, {dryRun}), /byte budget/);
    assert.deepEqual(snapshot(db.d, "core"), before);
  }
});

test("a missing search rowid on replay does not prove that the key was removed", async () => {
  const db = sqliteDb();
  await sync(db, "core", coreSql(P1, F1, "v1"));
  const sql = coreSql(P1.slice(0, -1), F1, "v2");
  db.d.prepare("INSERT INTO meta VALUES ('sync_core_running', ?)").run(createHash("sha256").update(sql).digest("base64url").slice(0, 22));
  const query = db.query;
  db.query = async (s, p) => {
    const rows = await query(s, p);
    if (s.startsWith("SELECT k, h, r FROM sync_manifest")) rows.find(x => x.r === 45).r = 46;
    return rows;
  };
  const before = snapshot(db.d, "core");
  await assert.rejects(sync(db, "core", sql), /FTS rowid/);
  assert.deepEqual(snapshot(db.d, "core"), before);
});

test("unchanged imports only read the table and metadata, and a short response must stop", async () => {
  const db = sqliteDb();
  const sql = coreSql(P1, F1, "v1");
  await sync(db, "core", sql);
  const query = db.query;
  let reads = 0;
  db.query = (s, p) => { reads++; return query(s, p); };
  db.exec = db.importFull = async () => assert.fail("unexpected write");
  assert.equal((await sync(db, "core", sql, { ifChanged: true })).mode, "unchanged");
  assert.equal(reads, 2);
  db.d.prepare("INSERT INTO meta VALUES ('sync_core_running', ?)").run(createHash("sha256").update(sql).digest("base64url").slice(0, 22));
  for (const key of ["table", "sync_core", "sync_core_running", "version"]) {
    db.query = async (s, p) => {
      const rows = await query(s, p);
      return key === "table" && s.includes("sqlite_master") ? [] : rows.filter(row => row.k !== key);
    };
    await assert.rejects(sync(db, "core", sql, { ifChanged: true }), /invalid (table lookup|metadata response)/);
  }
  db.d.close();
});

test("a misplaced manifest entry cannot delete rows from the other partition", async () => {
  const db = sqliteDb();
  const core = coreSql(P1, F1, "v1");
  await sync(db, "core", core);
  await sync(db, "mo", moSql(M1, 3, "v1"));
  const before = snapshot(db.d, "mo");
  db.d.exec(`INSERT INTO sync_manifest SELECT 'core', k, h, r FROM sync_manifest
             WHERE part = 'mo' AND k LIKE '%mo_detail%'`);
  await assert.rejects(sync(db, "core", core), /invalid manifest partition/);
  assert.deepEqual(snapshot(db.d, "mo"), before);
  db.d.close();
});

test("reject a short manifest page or missing count even during an interrupted removal", async () => {
  for (const missing of ["page", "count"]) {
    const db = sqliteDb();
    await sync(db, "core", coreSql(P1, F1, "v1"));
    const sql = coreSql(P1.slice(0, -1), F1, "v2");
    db.d.prepare("INSERT INTO meta VALUES ('sync_core_running', ?)").run(createHash("sha256").update(sql).digest("base64url").slice(0, 22));
    const query = db.query;
    db.query = async (s, p) => {
      const rows = await query(s, p);
      if (s.includes("FROM sync_manifest") && (s.startsWith("SELECT k,") === (missing === "page"))) rows.pop();
      return rows;
    };
    db.exec = db.importFull = async () => assert.fail("unexpected write");
    await assert.rejects(sync(db, "core", sql), /incomplete manifest/);
  }
});

test("same-count edits and reversals update both search and detail", async () => {
  for (const part of ["core", "mo"]) {
    const db = sqliteDb();
    const core = part === "core";
    for (const [i, word] of ["orchards", "wisteria", "orchards"].entries()) {
      const sql = core
        ? coreSql([...FILL, { ...P1[42], statement: word }], F1, "v1")
        : moSql([...MFILL, { ...M1[40], statement: word }], 100, "m1");
      const result = await sync(db, part, sql, { ifChanged: true });
      assert.equal(result.mode, i ? "incremental" : "full");
      const detail = core
        ? JSON.parse(db.d.prepare("SELECT data FROM problem WHERE id='collatz'").get().data)
        : JSON.parse(db.d.prepare("SELECT data FROM mo_detail WHERE b=1").get().data)["mo-101"];
      assert.equal(detail.statement, word);
      const search = db.d.prepare(core ? "SELECT id FROM fts WHERE fts MATCH ?" : "SELECT rowid AS id FROM mo_fts WHERE mo_fts MATCH ?");
      for (const term of ["orchards", "wisteria"])
        assert.deepEqual(search.all(term).map(r => r.id), term === word ? [core ? "collatz" : 101] : []);
    }
    db.d.close();
  }
});
