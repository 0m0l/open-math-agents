#!/usr/bin/env node
// Load data/gen/catalog.sql into the catalogue D1 database.
//   local (vite dev / preview running): node scripts/seed_d1.mjs --local http://localhost:3124
//     runs the whole file in batches (D1 caps one statement at 100 KB and one request at a few MB).
//   remote (Cloudflare D1 API; CLOUDFLARE_API_TOKEN, or a token injected by the network proxy):
//     node scripts/seed_d1.mjs --remote <account_id> <database_id> [--if-changed] [--part mo] [--full] [--dry-run]
//   --if-changed skips the import only for a complete import with matching content and schema.
//   Remote imports are incremental (scripts/d1sync.mjs): only the rows that changed since the last import are
//   written, found by comparing content hashes with a manifest kept in D1. A full import (the whole file through
//   D1's import API, which also rebuilds the manifest) runs when there is no manifest yet, when the schema or the
//   importer changed, when the manifest and the tables disagree, or when most rows changed.
//   --full (or SEED_D1_FULL=1) forces the full import: the rollback switch. --dry-run only prints the plan.
import fs from "node:fs";
import crypto from "node:crypto";
import { splitStatements, sync, verifyCatalogue } from "./d1sync.mjs";

const [mode, a, b] = process.argv.slice(2);
// --part mo loads data/gen/catalog-mo.sql (MathOverflow tables, version key version_mo); default: data/gen/catalog.sql.
const part = process.argv.includes("--part") ? process.argv[process.argv.indexOf("--part") + 1] : "core";
const sqlFile = part === "mo" ? "catalog-mo.sql" : "catalog.sql";
const versionFile = part === "mo" ? "version-mo.txt" : "version.txt";
const receiptKey = part === "mo" ? "import_mo" : "import_core";
const sql = fs.readFileSync(new URL(`../data/gen/${sqlFile}`, import.meta.url), "utf8");
const version = fs.readFileSync(new URL(`../data/gen/${versionFile}`, import.meta.url), "utf8").trim();

const forceFull = process.argv.includes("--full") || /^(1|true|yes)$/i.test(process.env.SEED_D1_FULL ?? "");
const dryRun = process.argv.includes("--dry-run");

const token = process.env.CLOUDFLARE_API_TOKEN && process.env.CLOUDFLARE_API_TOKEN !== "proxy-injected" ? process.env.CLOUDFLARE_API_TOKEN : "proxy-injected";

if (mode === "--remote") {
  const api = `https://api.cloudflare.com/client/v4/accounts/${a}/d1/database/${b}`;
  // A missing reply can follow a commit. Never resend a mutation, even after a 429 or 5xx.
  // Once the writer has settled, a new invocation must read the manifest and replan.
  const failed = value => (value?.success !== undefined && value.success !== true) || value?.error ||
    (value?.errors != null && (!Array.isArray(value.errors) || value.errors.length > 0));
  const call = async (path, body, { readOnly = false } = {}) => {
    const attempts = readOnly ? 3 : 1;
    for (let attempt = 1; ; attempt++) {
      let r, j;
      try {
        r = await fetch(api + path, { redirect: "error", method: "POST", headers: { Authorization: `Bearer ${token}`, "Content-Type": "application/json" }, body: JSON.stringify(body) });
        j = await r.json();
      } catch {
        // A transport failure and an unreadable response are both inconclusive.
      }
      if (r?.ok && j?.success === true && !failed(j)) {
        if (path === "/query" && (!Array.isArray(j.result) || !j.result.length || j.result.some(row => row?.success !== true || failed(row))))
          throw new Error("D1 query failed or returned no result");
        return j.result;
      }
      if (attempt >= attempts || (r && r.status !== 429 && r.status < 500))
        throw new Error(`unconfirmed D1 request ${path} (HTTP ${r?.status ?? "unknown"})`);
      await new Promise((res) => setTimeout(res, 2000 * attempt));
    }
  };
  const query = async (sql, params = []) => {
    const result = await call("/query", { sql, params }, { readOnly: true });
    const rows = result[0].results;
    if (result.length !== 1 || !Array.isArray(rows) || rows.some(r => !r || typeof r !== "object" || Array.isArray(r)))
      throw new Error("malformed D1 read");
    return rows;
  };
  // The whole file through D1's import API (upload, ingest, poll): no 100 KB per request limit, one bookmark.
  const importFull = async (stmts) => {
    // A repair may reinstall the same version. Only this import can write its receipt.
    const receipt = crypto.randomUUID();
    const body = stmts.join("\n") + `\nINSERT OR REPLACE INTO meta VALUES ('${receiptKey}', '${receipt}');\n`;
    const finished = () => query("SELECT v FROM meta WHERE k = '" + receiptKey + "'")
      .then(rows => rows.length === 1 && rows[0].v === receipt, () => false);
    const etag = crypto.createHash("md5").update(body).digest("hex");
    const init = await call("/import", { action: "init", etag });
    if (failed(init) || init?.status === "error" || typeof init?.filename !== "string" || !init.filename.trim())
      throw new Error("import error during initialization");
    // No upload URL: D1 already holds a file with this etag (an earlier import of the same SQL); ingest it again.
    if (init.upload_url) {
      let up;
      try {
        up = await fetch(init.upload_url, { redirect: "error", method: "PUT", body });
      } catch {
        throw new Error("unconfirmed upload");
      }
      if (!up.ok) throw new Error(`upload HTTP ${up.status}`);
    }
    let st = await call("/import", { action: "ingest", etag, filename: init.filename });
    let bookmark;
    for (let polls = 0; ; polls++) {
      // A receipt cannot override an error or the absence of a recognized status.
      if (failed(st) || failed(st?.result) || !["active", "pending", "complete"].includes(st?.status))
        throw new Error("import error");
      // D1 reports a running import as active. Its polling bookmark is stable.
      // Never let another import's status authorize setup, even with a visible receipt.
      if (st.at_bookmark != null) {
        if (typeof st.at_bookmark !== "string" || !st.at_bookmark.trim() ||
            (bookmark && bookmark !== st.at_bookmark)) throw new Error("import error");
        bookmark = st.at_bookmark;
      }
      if (st.status === "active" && !bookmark) throw new Error("import error");
      if (st.status === "complete") {
        if (!await finished()) throw new Error("missing import receipt");
        break;
      }
      if (polls >= 200) throw new Error("import pending");
      await new Promise((res) => setTimeout(res, 3000));
      if (bookmark) {
        st = await call("/import", { action: "poll", current_bookmark: bookmark }, { readOnly: true });
      } else if (await finished()) {
        // Only a pending import without a bookmark uses the receipt as its completion signal.
        break;
      }
    }
    console.log(`imported ${st.result?.num_queries ?? "?"} statements; rows written: ${st.result?.meta?.rows_written ?? "?"}`);
    return Number(st.result?.meta?.rows_written) || 0;
  };
  const db = {
    query,
    exec: async (stmts) => {
      const results = await call("/query", { sql: stmts.join("\n") });
      if (results.length !== stmts.length) throw new Error("incomplete D1 acknowledgment");
      return results.reduce((n, x) => n + (Number(x.meta?.rows_written) || 0), 0);
    },
    importFull,
  };
  const res = await sync(db, part, sql, { expectedVersion: version, full: forceFull, ifChanged: process.argv.includes("--if-changed"), dryRun, log: (m) => console.log(`${part}: ${m}`) });
  console.log(`${part}: ${dryRun ? "dry run, nothing written" : `${res.mode} import done (${version}); rows written: ${res.writes || "?"}`}`);
  process.exit(0);
}

verifyCatalogue(sql, part, version);
const stmts = splitStatements(sql);
let url, headers = { "Content-Type": "application/json" };
if (mode === "--local") {
  const base = (a ?? "http://localhost:3124").replace(/\/$/, "") + "/cdn-cgi/local/explorer/api";
  const dbs = await (await fetch(`${base}/d1/database`)).json();
  const list = dbs.result ?? dbs;
  const db = list.find((d) => /catalog/i.test(d.name ?? d.binding ?? "")) ?? list[0];
  if (!db) throw new Error("no local D1 database: start vite dev or preview first");
  url = `${base}/d1/database/${db.uuid ?? db.id ?? db.database_id}/raw`;
} else {
  console.error("usage: seed_d1.mjs --local [base] | --remote <account_id> <database_id> [--if-changed] [--part mo] [--full] [--dry-run]");
  process.exit(2);
}
const MAX = 90_000; // bytes of SQL per request: the whole batch counts against the 100 KB limit
let batch = [], size = 0, done = 0;
async function flush() {
  if (!batch.length) return;
  const r = await fetch(url, { redirect: "error", method: "POST", headers, body: JSON.stringify({ sql: batch.join("\n") }) });
  const j = await r.json().catch(() => null);
  if (!r.ok || j?.success !== true)
    throw new Error(`unconfirmed local D1 batch at ${done} (HTTP ${r.status})`);
  done += batch.length; batch = []; size = 0;
  if (done % 5000 < batch.length || done === stmts.length) console.log(`${done}/${stmts.length} statements`);
}
for (const s of stmts) {
  const n = Buffer.byteLength(s); if (size + n > MAX) await flush();
  batch.push(s); size += n + 1;
}
await flush();
console.log(`loaded ${stmts.length} statements (${sqlFile}) into local D1`);
