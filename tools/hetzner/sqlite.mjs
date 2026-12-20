import { DatabaseSync } from "node:sqlite";

// Inspections must never create a database, migrate tables or change journal mode.
export function openReader(path) {
  const db = new DatabaseSync(path, { readOnly: true });
  db.exec("PRAGMA busy_timeout=5000; PRAGMA query_only=ON; PRAGMA trusted_schema=OFF");
  return db;
}

// Reuse the site's transactional receipt store unchanged on a local SQLite database.
// Only synchronous operations belong inside a write transaction.
export function transaction(db, work) {
  db.exec("BEGIN IMMEDIATE");
  try {
    const value = work();
    if (value?.then) throw Error("asynchronous transaction");
    db.exec("COMMIT");
    return value;
  } catch (error) {
    if (db.isTransaction) db.exec("ROLLBACK");
    throw error;
  }
}

// (run results carry D1's meta: changes, and size_after, the database's size after the statement: pages x page size)
export const dbSize = (db) => Number(db.prepare("PRAGMA page_count").get().page_count) * Number(db.prepare("PRAGMA page_size").get().page_size);
export function d1(db) {
  const withMeta = (r) => ({ ...r, meta: { changes: Number(r.changes ?? 0), size_after: dbSize(db) } });
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => withMeta(db.prepare(sql).run(...args)),
    _run: () => (/^\s*SELECT/i.test(sql) ? { results: db.prepare(sql).all(...args), meta: withMeta({}).meta } : withMeta(db.prepare(sql).run(...args))),
  });
  return {
    prepare: (sql) => mk(sql, []),
    async batch(stmts) {
      return transaction(db, () => stmts.map((s) => s._run()));
    },
  };
}
