// The after-the-fact audit of credit at hz1 acceptance (tools/accept_audit.py, tools/accept_audit.sql; Julian, 19 Dec
// 13:36Z) on fixtures built on the store's real schema (lib/submitstore.ts SCHEMA, lib/acceptshadow.ts ACCEPT_SCHEMA,
// PR_LEDGER_SCHEMA) in SQLite files: a clean fixture passes (exit 0); each violation class is flagged (exit 1), among
// them Codex's two cases the red alert missed (a same-byte external landing; a different-byte landing after the outcome
// fill); the file is never written; the D1 JSON path gives the same answer and fails closed when a check is missing.
// Run: node --experimental-strip-types --no-warnings --test tests/acceptaudit.test.mjs   (Node 22.13+, python3)
import test from "node:test";
import assert from "node:assert/strict";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { createHash } from "node:crypto";
import { spawnSync } from "node:child_process";
import { DatabaseSync } from "node:sqlite";
import { D1SubmitStore } from "../lib/submitstore.ts";
import { ACCEPT_SCHEMA, PR_LEDGER_SCHEMA } from "../lib/acceptshadow.ts";

const TOOL = new URL("../tools/accept_audit.py", import.meta.url).pathname;
const NOW = "2026-12-19T12:00:00Z";
const OLD = "2026-12-18T00:00:00.000Z", RECENT = "2026-12-19T11:00:00.000Z", LATER = "2026-12-18T06:00:00.000Z";
const B = (c) => c.repeat(40);
const dir = mkdtempSync(join(tmpdir(), "acceptaudit-"));
test.after(() => rmSync(dir, { recursive: true, force: true }));

function d1(db) {
  const mk = (sql, a) => ({ bind: (...b) => mk(sql, b), first: async () => db.prepare(sql).get(...a) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...a) }), run: async () => db.prepare(sql).run(...a), _run: () => db.prepare(sql).run(...a) });
  return { prepare: (sql) => mk(sql, []), batch: async (s) => s.map((x) => x._run()) };
}
let n = 0;
async function fixture(build) {
  const file = join(dir, `f${++n}.sqlite`);
  const db = new DatabaseSync(file);
  await new D1SubmitStore(d1(db)).init();
  for (const q of [...ACCEPT_SCHEMA, ...PR_LEDGER_SCHEMA]) db.exec(q);
  db.prepare("INSERT OR REPLACE INTO main_sync (k, commit_sha, synced_at, gen, load_gen) VALUES (1, ?, ?, 3, 2)").run("c".repeat(40), OLD);
  const f = {
    db,
    // a receipt and its queue row
    receipt(seq, path, blob, state, { credit = null, landedAt = null } = {}) {
      db.prepare("INSERT INTO sub_receipts VALUES (?, ?, 'alice', ?, ?, ?, 'sub1', 'd', 'p', 'h')").run(seq, OLD, path, blob, "e".repeat(64));
      db.prepare("INSERT INTO sub_queue (seq, submission, state, credit, landed_at, updated_at) VALUES (?, 'sub1', ?, ?, ?, ?)").run(seq, state, credit, landedAt, OLD);
    },
    // a sub_accept row: live (credited at acceptance: mirror state) or shadow (would_credit, sub_accept_double)
    accept(seq, path, blob, { live = false, mirror = null, mirrorSha = null, outcome = null, at = OLD } = {}) {
      db.prepare(`INSERT INTO sub_accept (seq, path, sha256, git_blob, accepted_at, updated_at, would_credit, would_credit_sans_ledger, mirror_state, mirror_sha, outcome)
        VALUES (?, ?, ?, ?, ?, ?, 1, 1, ?, ?, ?)`).run(seq, path, "e".repeat(64), blob, at, at, live ? (mirror ?? "pending") : null, mirrorSha, outcome);
      if (!live) db.prepare("INSERT INTO sub_accept_double (seq, credit_at) VALUES (?, ?)").run(seq, at);
    },
    main(path, blob) { db.prepare("INSERT OR REPLACE INTO main_files (path, blob, load_gen) VALUES (?, ?, 2)").run(path, blob); },
    pr(path, pr, blob, filingAt = LATER) {
      db.prepare("INSERT INTO pr_ledger_c9_rows (path, filing_at, pr, merged, blob, gen, updated_at) VALUES (?, ?, ?, 1, ?, 1, ?)").run(path, filingAt, pr, blob, OLD);
    },
  };
  // the clean baseline: a live row mirrored (main has its bytes), a shadow row whose receipt landed with its credit,
  // a path the accept never touched (its own PR and receipts: not audited)
  f.receipt(1, "proofs/a.lean", B("a"), "accepted", { credit: "owed" }); f.accept(1, "proofs/a.lean", B("a"), { live: true, mirror: "done", mirrorSha: B("1") }); f.main("proofs/a.lean", B("a"));
  f.receipt(2, "proofs/b.lean", B("b"), "landed", { credit: "ok", landedAt: LATER }); f.accept(2, "proofs/b.lean", B("b"), { outcome: "landed" }); f.main("proofs/b.lean", B("b"));
  f.receipt(3, "proofs/z.lean", B("3"), "landed", { credit: "ok" }); f.receipt(4, "proofs/z.lean", B("4"), "landed", { credit: "ok" }); f.pr("proofs/z.lean", 77, B("5")); f.main("proofs/z.lean", B("5"));
  build(f);
  db.close();
  return file;
}
const sha = (file) => createHash("sha256").update(readFileSync(file)).digest("hex");
function run(args) {
  const r = spawnSync("python3", ["-I", TOOL, ...args, "--now", NOW], { encoding: "utf8" });
  return { code: r.status, out: r.stdout ? JSON.parse(r.stdout) : null, err: r.stderr };
}
const flags = (out) => out.violations.map((v) => [v.kind, v.path, v.seq]);

test("a clean fixture passes (exit 0); a recent row not mirrored yet is pending, not a violation; the file is never written", async () => {
  const file = await fixture((f) => { f.receipt(10, "proofs/r.lean", B("r"), "accepted", { credit: "owed" }); f.accept(10, "proofs/r.lean", B("r"), { live: true, at: RECENT }); });
  const before = sha(file);
  const r = run(["--sqlite", file]);
  assert.equal(r.code, 0, r.err);
  assert.equal(r.out.ok, true);
  assert.deepEqual(r.out.violations, []);
  assert.deepEqual(r.out.pending.map((v) => [v.kind, v.seq]), [["accepted_no_landing", 10]]);
  assert.deepEqual(r.out.stats, { live: "2 rows, 2 paths", shadow: "1 rows, 1 paths" });
  assert.equal(sha(file), before, "read only");
});

test("multi_credit: a path credited at acceptance and landed again by another receipt with a credit", async () => {
  const file = await fixture((f) => { f.receipt(11, "proofs/a.lean", B("a"), "landed", { credit: "owed", landedAt: LATER }); });
  const r = run(["--sqlite", file]);
  assert.equal(r.code, 1);
  assert.deepEqual(r.out.counts.multi_credit, 1);
  assert.match(r.out.violations.find((v) => v.kind === "multi_credit").detail, /^2 credits: .*receipt:1.*receipt:11|^2 credits: .*receipt:11.*receipt:1/);
  // (the same receipt landing the same bytes: also an external same-byte landing)
  assert.deepEqual(flags(r.out).filter((x) => x[0] === "external_same_bytes"), [["external_same_bytes", "proofs/a.lean", 1]]);
  assert.match(r.out.violations.find((v) => v.kind === "external_same_bytes").detail, /receipt 11 \(landed\) landed the same bytes .*after the acceptance/);
});

test("accepted_no_landing: an old credited row whose mirror never ran, and an old shadow row whose receipt was rejected", async () => {
  const file = await fixture((f) => {
    f.receipt(12, "proofs/n.lean", B("n"), "accepted", { credit: "owed" }); f.accept(12, "proofs/n.lean", B("n"), { live: true });
    f.receipt(13, "proofs/m.lean", B("m"), "rejected"); f.accept(13, "proofs/m.lean", B("m"), { outcome: "rejected" });
  });
  const r = run(["--sqlite", file]);
  assert.equal(r.code, 1);
  assert.deepEqual(flags(r.out), [["accepted_no_landing", "proofs/m.lean", 13], ["accepted_no_landing", "proofs/n.lean", 12]]);
  assert.match(r.out.paths["proofs/n.lean"][0].detail, /mirror pending, outcome -, main absent/);
});

test("landing_other_bytes: Codex's case, a different-byte landing AFTER the outcome fill (shadow row landed, then another receipt replaced the bytes)", async () => {
  const file = await fixture((f) => { f.receipt(14, "proofs/b.lean", B("x"), "landed", { credit: "ok", landedAt: LATER }); f.main("proofs/b.lean", B("x")); });
  const r = run(["--sqlite", file]);
  assert.equal(r.code, 1);
  assert.deepEqual(flags(r.out), [["landing_other_bytes", "proofs/b.lean", 2], ["landing_other_bytes", "proofs/b.lean", 2], ["multi_credit", "proofs/b.lean", null]]);
  assert.deepEqual(r.out.paths["proofs/b.lean"].map((v) => v.detail).filter((d) => /^main|^receipt/.test(d)).sort(),
    [`main has ${B("x")}, accepted ${B("b")}`, `receipt 14 (landed) has ${B("x")}, accepted ${B("b")}`]);
});

test("landing_other_bytes: a merged pull request with other bytes, and one that deleted the path", async () => {
  const file = await fixture((f) => {
    f.pr("proofs/a.lean", 90, B("9"));
    f.receipt(15, "proofs/d.lean", B("d"), "accepted", { credit: "owed" }); f.accept(15, "proofs/d.lean", B("d"), { live: true, mirror: "done", mirrorSha: B("2") }); f.main("proofs/d.lean", B("d"));
    f.pr("proofs/d.lean", 91, null);
  });
  const r = run(["--sqlite", file]);
  assert.equal(r.code, 1);
  assert.deepEqual(r.out.counts, { accepted_no_landing: 0, external_same_bytes: 0, landing_other_bytes: 2, multi_credit: 2 });
  assert.ok(r.out.paths["proofs/d.lean"].some((v) => /pr #91 merged \(the path deleted\)/.test(v.detail)));
});

test("external_same_bytes: Codex's case, the same bytes landed by a merged pull request after the acceptance (no red alert fired)", async () => {
  const file = await fixture((f) => { f.pr("proofs/a.lean", 92, B("a")); });
  const r = run(["--sqlite", file]);
  assert.equal(r.code, 1);
  assert.deepEqual(flags(r.out), [["external_same_bytes", "proofs/a.lean", 1], ["multi_credit", "proofs/a.lean", null]]);
  assert.match(r.out.paths["proofs/a.lean"][0].detail, /^pr #92 merged the same bytes \(filed 2026-12-18T06:00:00.000Z, after the acceptance\)$/);
  assert.equal(r.out.paths["proofs/a.lean"][1].detail, "2 credits: receipt:1,pr:92");
});

test("D1 output (wrangler --json, one file a check) gives the same answer; a check missing from it fails closed (exit 2)", async () => {
  const file = await fixture((f) => { f.pr("proofs/a.lean", 92, B("a")); });
  const local = run(["--sqlite", file]);
  const names = spawnSync("python3", ["-I", TOOL, "--list-checks"], { encoding: "utf8" }).stdout.trim().split("\n");
  assert.deepEqual(names, ["multi_credit", "accepted_no_landing", "landing_other_bytes", "external_same_bytes", "stats"]);
  const db = new DatabaseSync(file, { readOnly: true });
  const outs = names.map((c) => {
    const sql = spawnSync("python3", ["-I", TOOL, "--sql", c], { encoding: "utf8" }).stdout.trim();
    assert.equal(sql.split("\n").length, 1);
    const p = join(dir, `d1.${n}.${c}.json`);
    writeFileSync(p, JSON.stringify([{ results: db.prepare(sql).all(), success: true, meta: {} }]));
    return p;
  });
  db.close();
  const viaD1 = run(["--d1-json", ...outs]);
  assert.equal(viaD1.code, 1);
  assert.deepEqual(viaD1.out.violations, local.out.violations);
  const short = run(["--d1-json", ...outs.slice(1)]);
  assert.equal(short.code, 2);
  assert.match(short.err, /checks absent from the output: multi_credit/);
});

test("fails closed when a table is missing (exit 2), and refuses SQL that is not a single SELECT", async () => {
  const file = join(dir, "empty.sqlite"); const db = new DatabaseSync(file); db.exec("CREATE TABLE x (y)"); db.close();
  const r = run(["--sqlite", file]);
  assert.equal(r.code, 2);
  assert.match(r.err, /could not run: no such table/);
  const py = `import sys; sys.path.insert(0, ${JSON.stringify(new URL("../tools", import.meta.url).pathname)}); import accept_audit as a
for s in ["WITH x AS (SELECT 1) SELECT 1; DELETE FROM sub_queue", "UPDATE sub_queue SET state = 'x'", "WITH x AS (SELECT 1) INSERT INTO t SELECT 1"]:
    try:
        a.read_only_sql(s); print("accepted", s)
    except ValueError:
        pass`;
  const g = spawnSync("python3", ["-I", "-c", py], { encoding: "utf8" });
  assert.equal(g.status, 0, g.stderr);
  assert.equal(g.stdout, "");
});
