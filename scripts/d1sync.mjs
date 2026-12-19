// Incremental D1 catalogue import: the logic behind scripts/seed_d1.mjs, with no network and no database, so it can be
// unit tested (tests/d1sync.test.mjs).
//
// data/gen/catalog.sql (and catalog-mo.sql) drop and recreate every catalogue table. A full import rewrites every row,
// and D1 bills each row written (about 100,000 for the core part and 32,000 for MathOverflow on 30 Nov 2026), on every
// deploy whose catalogue version changed, which is almost every deploy while the merger runs.
//
// Here, each INSERT of the SQL file is one row with a key (its table's primary key) and a content hash (of the
// statement). The hashes of the rows in D1 are kept in D1 itself, in `sync_manifest` (part, key, hash). An
// incremental import reads that manifest, compares it with the new file and only sends:
//   - a new row:      INSERT OR REPLACE (a full-text row without a unique key: DELETE by id, then INSERT),
//   - a changed row:  UPDATE of its non-key columns,
//   - a removed row:  DELETE by key,
// (the MathOverflow index is contentless: it can only forget a row given its exact text, so its rows also live in
// mo_fts_src, whose triggers keep mo_fts in step within each statement; mo_fts itself and its ranking are unchanged),
// each followed by the matching manifest upsert or delete, so a run that stops halfway leaves a manifest that a
// later run corrects by planning again from persisted state. The schema hash (the DROP/CREATE statements of the file and
// IMPORTER) is stored in meta as sync_<part>. A missing or different hash means a full import, which also rebuilds
// the manifest.
import crypto from "node:crypto";

/** Bump when the way rows are keyed, hashed or written changes: the next deploy then makes a full import. */
// Preflight was absent in v2. v1 may have cleared an interruption marker while leaving mixed rows. Rebuild once.
export const IMPORTER = "d1sync-3";

/**
 * Tables the incremental import knows: its key columns, its columns when an INSERT names none, whether it is FTS5,
 * and how many index rows D1 writes besides the table row when a key is inserted or deleted (a PRIMARY KEY that is
 * not the rowid has an index of its own: D1 bills 2 rows per INSERT there).
 */
export const TABLES = {
  problem: { part: "core", cols: ["id", "part", "data"], key: ["id", "part"], indexRows: 1 },
  // FTS5 with content: no index on id (a WHERE id = ? scans the whole table, and D1 bills every row read), so the
  // manifest keeps each row's rowid, and full imports give rowids explicitly (the same 1, 2, 3... as before)
  fts: { part: "core", cols: ["id", "title", "statement", "decl", "extra"], key: ["id"], byRowid: true, indexRows: 0 },
  upstream_file: { part: "core", cols: ["path", "part", "content"], key: ["path", "part"], indexRows: 1 },
  mo_detail: { part: "mo", cols: ["b", "data"], key: ["b"], indexRows: 0 },
  // contentless (content = '', columnsize = 0) and keyed by rowid: written through mo_fts_src (below)
  mo_fts: { part: "mo", cols: ["rowid", "title", "statement", "extra"], key: ["rowid"], src: "mo_fts_src", indexRows: 0 },
};

/**
 * Source tables of contentless FTS5 tables: the same rows, with triggers that add a row to the index, or remove it
 * with FTS5's 'delete' command and the old text. Columns are those of the FTS table, rowid renamed id.
 */
export const SOURCES = {
  mo_fts_src: {
    fts: "mo_fts",
    cols: ["id", "title", "statement", "extra"],
    create: "CREATE TABLE mo_fts_src (id INTEGER PRIMARY KEY, title TEXT NOT NULL, statement TEXT NOT NULL, extra TEXT NOT NULL);",
    // created after the full import has filled both tables (the import writes mo_fts itself)
    triggers: [
      "CREATE TRIGGER mo_fts_src_ai AFTER INSERT ON mo_fts_src BEGIN INSERT INTO mo_fts (rowid, title, statement, extra) VALUES (new.id, new.title, new.statement, new.extra); END;",
      "CREATE TRIGGER mo_fts_src_ad AFTER DELETE ON mo_fts_src BEGIN INSERT INTO mo_fts (mo_fts, rowid, title, statement, extra) VALUES ('delete', old.id, old.title, old.statement, old.extra); END;",
      "CREATE TRIGGER mo_fts_src_au AFTER UPDATE ON mo_fts_src BEGIN INSERT INTO mo_fts (mo_fts, rowid, title, statement, extra) VALUES ('delete', old.id, old.title, old.statement, old.extra); INSERT INTO mo_fts (rowid, title, statement, extra) VALUES (new.id, new.title, new.statement, new.extra); END;",
    ],
  },
};

export const MANIFEST_DDL =
  "CREATE TABLE IF NOT EXISTS sync_manifest (part TEXT NOT NULL, k TEXT NOT NULL, h TEXT NOT NULL, r INTEGER, PRIMARY KEY (part, k)) WITHOUT ROWID;";

const sqlq = (s) => "'" + String(s).replace(/'/g, "''") + "'";
const sha = (s) => crypto.createHash("sha256").update(s).digest("base64url").slice(0, 22);

/** Split a SQL file on ";" outside single-quoted strings ('' is an escaped quote and toggles twice). */
export function splitStatements(sql) {
  const stmts = [];
  let start = 0, inq = false;
  for (let i = 0; i < sql.length; i++) {
    const c = sql[i];
    if (c === "'") inq = !inq;
    else if (c === ";" && !inq) { const s = sql.slice(start, i + 1).trim(); if (s) stmts.push(s); start = i + 1; }
  }
  if (sql.slice(start).trim()) throw new Error("SQL file ends inside a statement (unbalanced quote or missing ';')");
  return stmts;
}

const INSERT_RE = /^INSERT\s+(?:OR\s+REPLACE\s+)?INTO\s+([A-Za-z_]\w*)\s*(?:\(([^)]*)\))?\s*VALUES\s*\(/i;

/**
 * Parse `INSERT INTO t [(cols)] VALUES (v1, v2, ...);` whose values are SQL literals ('text' or a bare number / NULL).
 * Returns { table, cols, vals } with each value kept as its literal SQL text, or null for anything else.
 */
export function parseInsert(stmt) {
  const m = INSERT_RE.exec(stmt);
  if (!m) return null;
  const table = m[1];
  const cols = m[2] ? m[2].split(",").map((c) => c.trim()) : null;
  const vals = [];
  let i = m[0].length;
  const ws = () => { while (i < stmt.length && /\s/.test(stmt[i])) i++; };
  for (;;) {
    ws();
    const s = i;
    if (stmt[i] === "'") {
      i++;
      for (;;) {
        const j = stmt.indexOf("'", i);
        if (j < 0) return null;
        if (stmt[j + 1] === "'") { i = j + 2; continue; }
        i = j + 1; break;
      }
    } else {
      while (i < stmt.length && stmt[i] !== "," && stmt[i] !== ")") i++;
      if (!/^(-?\d+(\.\d+)?|NULL)$/i.test(stmt.slice(s, i).trim())) return null;
    }
    vals.push(stmt.slice(s, i).trim());
    ws();
    if (stmt[i] === ",") { i++; continue; }
    if (stmt[i] === ")") { i++; break; }
    return null;
  }
  ws();
  if (stmt.slice(i) !== ";") return null;
  return { table, cols, vals };
}

const isDDL = stmt => /^(DROP|CREATE)\s/i.test(stmt);
const schemaHash = ddl => sha([IMPORTER, ...ddl, ...Object.values(SOURCES).flatMap(x => [x.create, ...x.triggers])].join("\n"));

/**
 * Sort the statements of one part's SQL file into
 *   ddl:     DROP / CREATE statements (their text is the schema),
 *   rows:    Map key -> { table, cols, vals, stmt, h } for every INSERT into a table of TABLES,
 *   trailer: INSERTs into meta (the version row, written last),
 * and compute the schema hash. Throws on anything else before writing.
 */
export function classify(stmts, part) {
  const ddl = [], trailer = [], rows = new Map();
  for (const stmt of stmts) {
    if (isDDL(stmt)) { ddl.push(stmt); continue; }
    const p = parseInsert(stmt);
    if (!p) throw new Error(`unrecognised statement: ${stmt.slice(0, 120)}`);
    if (p.table === "meta") { trailer.push(stmt); continue; }
    const spec = TABLES[p.table];
    if (!spec || spec.part !== part) throw new Error(`table ${p.table} is not part of ${part}`);
    const cols = p.cols ?? spec.cols;
    if (cols.length !== p.vals.length) throw new Error(`column count mismatch: ${stmt.slice(0, 120)}`);
    const kv = spec.key.map((c) => { const j = cols.indexOf(c); if (j < 0) throw new Error(`no key column ${c}: ${stmt.slice(0, 120)}`); return p.vals[j]; });
    const key = JSON.stringify([p.table, ...kv]);
    if (rows.has(key)) throw new Error(`duplicate row ${key}`);
    rows.set(key, { table: p.table, cols, vals: p.vals, stmt, h: sha(stmt) });
  }
  return { ddl, trailer, rows, schema: schemaHash(ddl) };
}

/** Compare the manifest in D1 (Map key -> hash) with the new rows. */
export function diff(prev, rows) {
  const add = [], change = [], remove = [];
  for (const [k, r] of rows) {
    const h = prev.get(k);
    if (h === undefined) add.push(k);
    else if (h !== r.h) change.push(k);
  }
  for (const k of prev.keys()) if (!rows.has(k)) remove.push(k);
  return { add, change, remove };
}

const manifestPut = (part, k, h, r = null) =>
  `INSERT INTO sync_manifest (part, k, h, r) VALUES (${sqlq(part)}, ${sqlq(k)}, ${sqlq(h)}, ${r ?? "NULL"}) ON CONFLICT (part, k) DO UPDATE SET h = excluded.h, r = excluded.r;`;
const manifestDel = (part, k) => `DELETE FROM sync_manifest WHERE part = ${sqlq(part)} AND k = ${sqlq(k)};`;

/** Where a row of `table` is written: the table itself, or the source table of a contentless index. */
function target(table) {
  const spec = TABLES[table];
  if (!spec.src) return { table, spec, col: (c) => c };
  const src = SOURCES[spec.src];
  return { table: spec.src, spec, col: (c) => src.cols[spec.cols.indexOf(c)] };
}
const whereKey = (t, kv) => t.spec.key.map((c, i) => `${t.col(c)} = ${kv[i]}`).join(" AND ");

/**
 * The statements of an incremental import, in groups that travel in the same request (a data change, then its
 * manifest entry), plus the estimated D1 rows written. Replan from the manifest after interruption. Never
 * blindly repeat a request containing an explicit FTS rowid. The trailer (version row) comes last.
 *   rowids:    Map key -> rowid of the rows of byRowid tables, from the manifest
 *   nextRowid: the first free rowid of those tables (one counter is enough: only fts is byRowid)
 *   replay:    the last run stopped halfway: a new byRowid row may already be there under another rowid, delete it
 *              by key first (a full scan, only then)
 */
export function incrementalPlan(part, cls, d, { rowids = new Map(), nextRowid = 1, replay = false } = {}) {
  const groups = [];
  let writes = 0;
  // a row of a contentless index costs its source row plus the index row(s) its trigger writes
  const cost = (t, keyed) => 1 + (keyed ? t.spec.indexRows : 0) + (t.spec.src ? 2 : 0);
  const rowidOf = (k) => { const r = rowids.get(k); if (r == null) throw new Error(`no rowid in the manifest for ${k}`); return r; };
  for (const k of d.remove) {
    const [table, ...kv] = JSON.parse(k);
    if (!TABLES[table]) throw new Error(`manifest row for unknown table ${table}`);
    const t = target(table);
    groups.push([`DELETE FROM ${t.table} WHERE ${t.spec.byRowid ? `rowid = ${rowidOf(k)}` : whereKey(t, kv)};`, manifestDel(part, k)]);
    writes += cost(t, true) + 1;
  }
  for (const k of d.change) {
    const r = cls.rows.get(k), t = target(r.table);
    const kv = t.spec.key.map((c) => r.vals[r.cols.indexOf(c)]);
    const set = r.cols.map((c, i) => [c, r.vals[i]]).filter(([c]) => !t.spec.key.includes(c)).map(([c, v]) => `${t.col(c)} = ${v}`).join(", ");
    const rid = t.spec.byRowid ? rowidOf(k) : null;
    groups.push([`UPDATE ${t.table} SET ${set} WHERE ${rid != null ? `rowid = ${rid}` : whereKey(t, kv)};`, manifestPut(part, k, r.h, rid)]);
    writes += cost(t, false) + 1;
  }
  for (const k of d.add) {
    const r = cls.rows.get(k), t = target(r.table);
    const kv = t.spec.key.map((c) => r.vals[r.cols.indexOf(c)]);
    const cols = r.cols.map(t.col);
    let data, rid = null;
    if (t.spec.byRowid) {
      if (!Number.isSafeInteger(nextRowid) || nextRowid < 1) throw new Error("invalid FTS rowid allocation");
      rid = nextRowid++;
      const del = `DELETE FROM ${t.table} WHERE ${whereKey(t, kv)};`;
      const insert = `INSERT INTO ${t.table} (rowid, ${cols.join(", ")}) VALUES (${rid}, ${r.vals.join(", ")});`;
      // A retry can add a DELETE and allocate a wider rowid in both INSERTs.
      const reserve = 2 * (String(Number.MAX_SAFE_INTEGER).length - String(rid).length);
      packRequests([[del, insert, manifestPut(part, k, r.h, rid)]], SQL_BYTES - reserve);
      data = replay ? [del, insert] : [insert];
    } else if (t.spec.src) {
      // an upsert, not INSERT OR REPLACE: REPLACE would not fire the delete trigger (recursive_triggers is off)
      const keys = t.spec.key.map(t.col);
      data = [`INSERT INTO ${t.table} (${cols.join(", ")}) VALUES (${r.vals.join(", ")}) ON CONFLICT (${keys.join(", ")}) DO UPDATE SET ${cols.filter((c) => !keys.includes(c)).map((c) => `${c} = excluded.${c}`).join(", ")};`];
    } else data = [`INSERT OR REPLACE INTO ${t.table} (${cols.join(", ")}) VALUES (${r.vals.join(", ")});`];
    groups.push([...data, manifestPut(part, k, r.h, rid)]);
    writes += cost(t, true) + 1;
  }
  return { groups, tail: [...cls.trailer], writes: writes + cls.trailer.length + 2 }; // + the running mark, set and cleared
}

/**
 * A full import: the SQL file as before, plus the source tables of contentless indexes and the manifest. The schema
 * hash is cleared first (a full import that stops halfway leaves no manifest to trust). `after` runs once the import
 * has finished: the source tables' triggers, then the schema hash that lets the next deploy go incremental.
 */
export function fullPlan(part, cls, stmts) {
  const out = ["CREATE TABLE IF NOT EXISTS meta (k TEXT PRIMARY KEY, v TEXT NOT NULL);", `DELETE FROM meta WHERE k IN (${sqlq(`sync_${part}`)}, ${sqlq(`sync_${part}_running`)});`];
  // byRowid tables get their rowids explicitly, the ones a fresh table would give (1, 2, 3... in file order)
  const rowids = new Map(), next = {};
  const byKey = new Map([...cls.rows].map(([k, r]) => [r.stmt, k]));
  for (const s of stmts) {
    if (cls.trailer.includes(s)) continue;
    const k = byKey.get(s), r = k && cls.rows.get(k);
    if (!r || !TABLES[r.table].byRowid) { out.push(s); continue; }
    const rid = next[r.table] = (next[r.table] ?? 0) + 1;
    rowids.set(k, rid);
    out.push(`INSERT INTO ${r.table} (rowid, ${r.cols.join(", ")}) VALUES (${rid}, ${r.vals.join(", ")});`);
  }
  let writes = 0;
  const srcs = new Set([...cls.rows.values()].map((r) => TABLES[r.table].src).filter(Boolean));
  for (const name of srcs) out.push(`DROP TABLE IF EXISTS ${name};`, SOURCES[name].create);
  for (const r of cls.rows.values()) {
    const t = target(r.table);
    writes += 1 + t.spec.indexRows;
    if (t.spec.src) { out.push(`INSERT INTO ${t.table} (${r.cols.map(t.col).join(", ")}) VALUES (${r.vals.join(", ")});`); writes += 1; }
  }
  out.push(MANIFEST_DDL, `DELETE FROM sync_manifest WHERE part = ${sqlq(part)};`);
  // many manifest rows per INSERT (fewer statements; D1 caps one statement at 100 KB)
  let vals = [], size = 0;
  const flush = () => { if (vals.length) out.push(`INSERT INTO sync_manifest (part, k, h, r) VALUES ${vals.join(", ")};`); vals = []; size = 0; };
  for (const [k, r] of cls.rows) {
    const v = `(${sqlq(part)}, ${sqlq(k)}, ${sqlq(r.h)}, ${rowids.get(k) ?? "NULL"})`;
    if (size + v.length > 80_000) flush();
    vals.push(v); size += v.length + 2;
  }
  flush();
  out.push(...cls.trailer); // version ends the catalogue plan. The remote wrapper appends its own completion receipt.
  const after = [...[...srcs].flatMap((n) => SOURCES[n].triggers), `INSERT OR REPLACE INTO meta VALUES (${sqlq(`sync_${part}`)}, ${sqlq(cls.schema)});`];
  return { stmts: out, after, writes: writes + cls.rows.size + cls.trailer.length + after.length };
}

const SQL_BYTES = 90_000;

/** Pack statement groups into requests of at most `max` bytes of SQL, never splitting a group. */
export function packRequests(groups, max = SQL_BYTES) {
  const reqs = [];
  let cur = [], size = 0;
  for (const g of groups) {
    const n = g.reduce((a, s) => a + Buffer.byteLength(s) + 1, 0);
    if (n - 1 > max) throw new Error("indivisible SQL group exceeds byte budget");
    if (cur.length && size + n - 1 > max) { reqs.push(cur); cur = []; size = 0; }
    cur.push(...g); size += n;
  }
  if (cur.length) reqs.push(cur);
  return reqs;
}

/** The manifest rows per table, to check against the row counts of the tables before trusting the manifest. */
export function manifestCounts(prev, part) {
  const n = {};
  for (const k of prev.keys()) {
    const [t] = JSON.parse(k);
    if (typeof t !== "string" || TABLES[t]?.part !== part) throw new Error("invalid manifest partition");
    n[t] = (n[t] ?? 0) + 1;
  }
  return n;
}


/** Bind the exact generated bytes to the version file before any local or remote write. */
export function verifyCatalogue(sql, part, version) {
  const pattern = part === "core" ? /^[a-f0-9]{12}-\d+-\d+-[a-f0-9]{64}$/ : /^mo-\d+-\d+-\d+-[a-f0-9]{64}$/;
  if (!["core", "mo"].includes(part) || !pattern.test(version)) throw new Error("invalid catalogue version");
  const key = part === "mo" ? "version_mo" : "version";
  const trailer = "INSERT OR REPLACE INTO meta VALUES ('" + key + "', '" + version + "');\n";
  if (!sql.endsWith("\n" + trailer)) throw new Error("missing or mismatched catalogue trailer");
  const body = sql.slice(0, -trailer.length);
  if (!version.endsWith("-" + crypto.createHash("sha256").update(body).digest("hex")))
    throw new Error("catalogue content hash mismatch");
}

async function readMetadata(db, keys) {
  // Distinguish an empty database from a failed read. Never turn a transport error into a destructive rebuild.
  // An aggregate returns one row even for absence. A missing result is an error.
  const tables = await db.query("SELECT count(*) AS n FROM sqlite_master WHERE type = 'table' AND name = 'meta'", []);
  if (!Array.isArray(tables) || tables.length !== 1 || ![0, 1].includes(tables[0]?.n))
    throw new Error("invalid table lookup");
  if (!tables[0].n) return [];
  // One snapshot, one aggregate per key. A missing row is not proof of an absent key.
  const sql = keys.map(k => `SELECT ${sqlq(k)} AS k, count(*) AS n, max(v) AS v FROM meta WHERE k = ?`);
  const rows = await db.query(sql.join(" UNION ALL "), keys);
  if (!Array.isArray(rows) || rows.length !== keys.length) throw new Error("invalid metadata response");
  return rows.map((row, i) => {
    if (row?.k !== keys[i]) throw new Error("invalid metadata response");
    if (row.n === 0 && row.v === null) return null;
    if (row.n !== 1 || typeof row.v !== "string") throw new Error("invalid metadata response");
    return row.v;
  });
}

/**
 * Bring one part of the catalogue in a database up to date with its SQL file. The database is reached through
 * `db`: query(sql, params) -> rows; exec(stmts) -> rows written (one request, statements in order);
 * importFull(stmts) -> rows written (the whole file). Options: full (skip the incremental path), dryRun (plan only),
 * log. Returns { mode, reason, writes, estimate, add, change, remove }.
 */
export async function sync(db, part, sql, { expectedVersion, full = false, ifChanged = false, dryRun = false, log = () => {} } = {}) {
  const stmts = splitStatements(sql);
  const syncKey = `sync_${part}`;
  const versionKey = part === "mo" ? "version_mo" : "version";
  const marker = parseInsert(stmts.at(-1) ?? "");
  if (!["core", "mo"].includes(part) || marker?.table !== "meta" ||
      marker.vals.length !== 2 || marker.vals[0] !== sqlq(versionKey) ||
      !/^'[A-Za-z0-9_-]+'$/.test(marker.vals[1]))
    throw new Error("incomplete catalogue or invalid version trailer");
  const version = marker.vals[1].slice(1, -1);
  verifyCatalogue(sql, part, expectedVersion ?? version);
  const [storedSchema, interrupted, storedVersion] = full ? [] : await readMetadata(db, [syncKey, syncKey + "_running", versionKey]);
  // The digest covers every row. On a clean match only the schema needs a separate check.
  if (ifChanged && storedVersion === version && interrupted === null && storedSchema === schemaHash(stmts.filter(isDDL)))
    return { mode: "unchanged", writes: 0, estimate: 0 };

  const cls = classify(stmts, part);
  if (cls.trailer.length !== 1 || !cls.rows.size) throw new Error("incomplete catalogue or invalid version trailer");
  const doFull = async (reason, fp = fullPlan(part, cls, stmts)) => {
    log(`full import (${reason}): about ${fp.writes} rows written`);
    if (dryRun) return { mode: "full", reason, writes: 0, estimate: fp.writes };
    let writes = await db.importFull(fp.stmts);
    for (const s of fp.after) writes += await db.exec([s]); // one per request: a trigger body holds ';'s
    return { mode: "full", reason, writes, estimate: fp.writes };
  };
  if (full) return doFull("asked for");
  if (storedSchema == null) return doFull("no manifest yet");
  if (storedSchema !== cls.schema) return doFull("schema or importer changed");
  // A partial update followed by rollback can have the old version but mixed rows.
  const stopped = interrupted !== null;
  if (stopped && interrupted !== sha(sql)) return doFull("interrupted import of a different catalogue");
  if (stopped && ifChanged && storedVersion === version) return doFull("interrupted import with matching version");
  const prev = new Map(), rowids = new Map();
  for (let after = "";;) {
    const page = await db.query("SELECT k, h, r FROM sync_manifest WHERE part = ? AND k > ? ORDER BY k LIMIT 10000", [part, after]);
    if (!Array.isArray(page) || page.some(r => typeof r?.k !== "string" || !r.k || typeof r.h !== "string" ||
        (r.r !== null && !Number.isSafeInteger(r.r)))) throw new Error("invalid manifest response");
    for (const r of page) { if (prev.has(r.k)) throw new Error("duplicate manifest row"); prev.set(r.k, r.h); if (r.r != null) rowids.set(r.k, Number(r.r)); }
    if (page.length < 10000) break;
    after = page[page.length - 1].k;
  }
  // A short final page may hide a pending deletion. Even during replay, the
  // manifest itself must be complete before we compute the diff.
  const size = await db.query("SELECT count(*) AS n FROM sync_manifest WHERE part = ?", [part]);
  if (!Array.isArray(size) || size.length !== 1 || size[0]?.n !== prev.size)
    throw new Error("incomplete manifest");
  // The manifest must describe the tables: compare row counts (a contentless index is counted by its source table).
  // Unless the last incremental import stopped halfway (it left its mark in meta): then the counts may differ, and
  // planning a fresh diff puts the tables and the manifest back in step.
  const expect = manifestCounts(prev, part);
  const countable = [...new Set([...Object.keys(expect), ...[...cls.rows.values()].map((r) => r.table)])];
  const counts = await db.query(countable.map((t) => `SELECT '${t}' AS t, count(*) AS n FROM ${target(t).table}`).join(" UNION ALL "));
  if (counts.length !== countable.length || counts.some((row, i) => row?.t !== countable[i] || !Number.isSafeInteger(row.n) || row.n < 0)) throw new Error("incomplete table counts");
  if (stopped) log("the last incremental import stopped halfway: replaying");
  else for (const { t, n } of counts) if (Number(n) !== (expect[t] ?? 0)) return doFull(`manifest out of step with ${t} (${expect[t] ?? 0} in manifest, ${n} rows)`);
  const d = diff(prev, cls.rows);
  // the first free rowid: one row read (FTS5 walks its rowids in order); a stopped run may have used some
  let nextRowid = 1;
  for (const t of Object.keys(TABLES).filter((t) => TABLES[t].part === part && TABLES[t].byRowid && countable.includes(t))) {
    const top = await db.query(`SELECT rowid AS r FROM ${t} ORDER BY rowid DESC LIMIT 1`);
    if (rowids.size !== (expect[t] ?? 0) || new Set(rowids.values()).size !== rowids.size ||
        [...rowids.keys()].some((k) => JSON.parse(k)[0] !== t))
      throw new Error("invalid FTS rowid manifest");
    const count = counts.find((row) => row.t === t).n;
    if (!Array.isArray(top) || top.length !== (count ? 1 : 0) ||
        (count && (!Number.isSafeInteger(top[0]?.r) || top[0].r < count)))
      throw new Error("invalid FTS rowid response");
    const high = count ? top[0].r : 0;
    // During replay the last deletion may have preceded its manifest update.
    for (const [k, r] of rowids) {
      if (r < 1 || (r > high && (!stopped || cls.rows.has(k)))) throw new Error("inconsistent FTS rowid");
      nextRowid = Math.max(nextRowid, r + 1);
    }
    nextRowid = Math.max(nextRowid, high + 1);
  }
  const plan = incrementalPlan(part, cls, d, { rowids, nextRowid, replay: stopped });
  const stats = { add: d.add.length, change: d.change.length, remove: d.remove.length };
  const fp = fullPlan(part, cls, stmts);
  log(`incremental: ${stats.add} new, ${stats.change} changed, ${stats.remove} removed rows; about ${plan.writes} rows written (a full import: ${fp.writes})`);
  if (plan.writes > fp.writes * 0.8) return doFull(`most rows changed`, fp);
  // A plausible but swapped manifest id would update the wrong contributor's search entry.
  const affected = [...d.change, ...d.remove].filter(k => rowids.has(k));
  for (let i = 0; i < affected.length; i += 100) {
    const pending = new Map(affected.slice(i, i + 100).map(k => [rowids.get(k), k]));
    const hits = await db.query(`SELECT rowid AS r, id FROM fts WHERE rowid IN (${[...pending.keys()].join(",")})`);
    if (!Array.isArray(hits)) throw new Error("invalid FTS rowid query");
    for (const row of hits) {
      if (typeof row?.id !== "string" || pending.get(row.r) !== JSON.stringify(["fts", sqlq(row.id)]))
        throw new Error("mismatched FTS rowid");
      pending.delete(row.r);
    }
    for (const k of pending.values()) {
      if (!stopped || cls.rows.has(k)) throw new Error("missing FTS rowid");
      // A retry can see a completed deletion with an old manifest. Verify the key really left.
      const id = JSON.parse(k)[1];
      if (typeof id !== "string" || !/^'(?:[^']|'')*'$/.test(id)) throw new Error("invalid FTS rowid key");
      const check = await db.query("SELECT count(*) AS n FROM fts WHERE id = ?", [id.slice(1, -1).replaceAll("''", "'")]);
      if (!Array.isArray(check) || check.length !== 1 || check[0]?.n !== 0) throw new Error("unresolved FTS rowid deletion");
    }
  }
  let writes = 0;
  const mark = `INSERT OR REPLACE INTO meta VALUES (${sqlq(`${syncKey}_running`)}, ${sqlq(sha(sql))});`;
  const reqs = packRequests([[mark], ...plan.groups, [...plan.tail, `DELETE FROM meta WHERE k = ${sqlq(`${syncKey}_running`)};`]]);
  if (dryRun) return { mode: "incremental", reason: "dry run", writes: 0, estimate: plan.writes, ...stats };
  for (let i = 0; i < reqs.length; i++) {
    writes += await db.exec(reqs[i]);
    if ((i + 1) % 20 === 0 || i === reqs.length - 1) log(`${i + 1}/${reqs.length} requests`);
  }
  return { mode: "incremental", reason: "manifest up to date", writes, estimate: plan.writes, ...stats };
}
