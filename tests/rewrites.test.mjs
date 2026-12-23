// Rewritten statements (scripts/rewrites.mjs, applied by scripts/build_data.mjs; files written by scripts/rewrites_pack.py).
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";
import { gunzipSync } from "node:zlib";
import { REWRITE_NOTE, applyRewrites, loadRewrites, srcHash } from "../scripts/rewrites.mjs";

const ROOT = path.join(path.dirname(fileURLToPath(import.meta.url)), "..");
const tmp = () => fs.mkdtempSync(path.join(os.tmpdir(), "rewrites-"));
const write = (dir, name, doc) => fs.writeFileSync(path.join(dir, name), typeof doc === "string" ? doc : JSON.stringify(doc));

test("srcHash is the first 16 hex digits of the SHA-256 of the UTF-8 text", () => {
  assert.equal(srcHash(""), "e3b0c44298fc1c14");
  assert.match(srcHash("Is $\\zeta(5)$ irrational? — ü"), /^[0-9a-f]{16}$/);
  assert.notEqual(srcHash("a"), srcHash("a "));
});

test("a matching entry replaces the statement and adds the note to the licence line; stale and missing keep the original", () => {
  const dir = tmp();
  write(dir, "s0000.json", { v: 1, entries: {
    a: { s: "Short A.", src: srcHash("Long statement A.") },
    b: { s: "Short B.", src: srcHash("an older text of B") },
    open1: { s: "Short open.", src: srcHash("Open statement.") },
  } });
  const rw = loadRewrites(dir);
  const a = { id: "a", title: "A", kind: "unformalized", difficulty: 55, fame: 40, statement: "Long statement A.", license: "Question text by its MathOverflow author (CC BY-SA); see the link" };
  const b = { id: "b", title: "B", kind: "unformalized", statement: "Long statement B.", license: "CC BY-SA 4.0" };
  const c = { id: "c", title: "C", kind: "unformalized", statement: "Long statement C.", license: "CC BY-SA 4.0" };
  const open1 = { id: "open1", title: "O", kind: "open", lean: "theorem t : True", statement: "Open statement." };
  const before = JSON.parse(JSON.stringify([a, b, c, open1]));
  const r = applyRewrites([a, b, c, open1], rw);
  assert.deepEqual([r.applied, r.stale], [2, 1]);
  assert.equal(a.statement, "Short A.");
  assert.equal(a.license, `Question text by its MathOverflow author (CC BY-SA); see the link. ${REWRITE_NOTE}`);
  assert.equal(open1.statement, "Short open.");
  assert.equal(open1.license, REWRITE_NOTE);
  assert.deepEqual(b, before[1]); // stale: the source changed after the rewrite
  assert.deepEqual(c, before[2]); // missing: no entry
  for (const [p, q] of [[a, before[0]], [open1, before[3]]]) {
    for (const k of Object.keys(q)) if (k !== "statement" && k !== "license") assert.deepEqual(p[k], q[k], k);
  }
  assert.equal(r.undo(a), true);
  assert.deepEqual(a, before[0]);
  assert.equal(r.undo(c), false);
});

test("a problem listed twice (relabelled copy and original) is updated in both and counted once", () => {
  const dir = tmp();
  write(dir, "s0001.json", { v: 1, entries: { x: { s: "Short.", src: srcHash("Long.") } } });
  const orig = { id: "x", kind: "open", statement: "Long.", license: "L" };
  const copy = { ...orig, kind: "known" };
  const r = applyRewrites(new Set([orig, copy, orig]), loadRewrites(dir));
  assert.equal(r.applied, 1);
  assert.equal(orig.statement, "Short.");
  assert.equal(copy.statement, "Short.");
  assert.equal(orig.license, `L. ${REWRITE_NOTE}`);
});

test("bad files and bad entries are skipped", () => {
  const dir = tmp();
  write(dir, "s0002.json", "{not json");
  write(dir, "s0003.json", { v: 2, entries: { y: { s: "S", src: srcHash("T") } } });
  write(dir, "s0004.json", { v: 1, entries: { y: { s: "", src: srcHash("T") }, z: { s: "S", src: "xyz" }, w: { s: "S", src: srcHash("T") } } });
  write(dir, "flags.tsv.json.bak", "x");
  const rw = loadRewrites(dir);
  assert.deepEqual([...rw.keys()], ["w"]);
  assert.equal(loadRewrites(path.join(dir, "absent")).size, 0);
});

test("scripts/rewrites_pack.py writes entries the build applies, skips unchanged and bad lines, and lists flags", () => {
  const dir = tmp();
  const shards = path.join(dir, "shards"), out = path.join(dir, "out"), dest = path.join(dir, "rewrites");
  fs.mkdirSync(shards); fs.mkdirSync(out);
  const lines = (rows) => rows.map((r) => (typeof r === "string" ? r : JSON.stringify(r))).join("\n") + "\n";
  fs.writeFileSync(path.join(shards, "s0007.jsonl"), lines([
    { id: "p1", statement: "Original one, with a long preamble." },
    { id: "p2", statement: "Original two." },
    { id: "p3", statement: "Original three." },
    { id: "p4", statement: "Original four." },
    { id: "p5", statement: "" },
    { id: "p6", statement: "", full_text_from_source: "Is six perfect?" },
    { id: "p7", statement: "Problem 7." },
  ]));
  fs.writeFileSync(path.join(out, "s0007.jsonl"), lines([
    { id: "p1", statement: "One.", changed: "rewritten", flag: "", flag_note: "" },
    { id: "p2", statement: "Original two.", changed: "unchanged", flag: "maybe-solved", flag_note: "answered\tin 2020" },
    { id: "p3", statement: "Three.", changed: "light", flag: "", flag_note: "" },
    { id: "nope", statement: "X.", changed: "rewritten", flag: "", flag_note: "" },
    { id: "p4", statement: "Original four.", changed: "rewritten", flag: "", flag_note: "" },
    { id: "p5", statement: "Text written from the title alone.", changed: "rewritten", flag: "unclear_source", flag_note: "" },
    { id: "p6", statement: "Is $6$ perfect?", changed: "rewritten", flag: "", flag_note: "" },
    { id: "p7", statement: "Problem 7: see the link for the statement.", changed: "rewritten", flag: "", flag_note: "" },
    '{"id": "p4", "statement": "cut',
  ]));
  execFileSync("python3", ["-I", path.join(ROOT, "scripts", "rewrites_pack.py"), shards, out, dest, path.join(dir, "flags.tsv")]);
  const doc = JSON.parse(gunzipSync(fs.readFileSync(path.join(dest, "s0007.json.gz"))).toString("utf8"));
  assert.deepEqual(Object.keys(doc.entries), ["p1", "p3", "p6"]);
  assert.deepEqual(fs.readdirSync(dest), ["s0007.json.gz"]);
  assert.equal(fs.readFileSync(path.join(dir, "flags.tsv"), "utf8"), "flag\tflag_note\tid\nmaybe-solved\tanswered in 2020\tp2\nunclear_source\t\tp5\n");
  const ps = ["p1", "p2", "p3", "p4", "p6"].map((id, i) => ({ id, statement: ["Original one, with a long preamble.", "Original two.", "Original three.", "Original four.", ""][i] }));
  const r = applyRewrites(ps, loadRewrites(dest));
  assert.deepEqual([r.applied, r.stale], [3, 0]);
  assert.deepEqual(ps.map((p) => p.statement), ["One.", "Original two.", "Three.", "Original four.", "Is $6$ perfect?"]);
});

test("lists in a statement become real lists", async () => {
  const { block } = await import("../lib/statement-blocks.ts");
  assert.equal(block("plain\ntext"), "<p>plain text</p>");
  assert.match(block("<strong>Known</strong>\n- a\n  more\n- b"), /^<p><strong>Known<\/strong><\/p><ul [^>]+><li>a more<\/li><li>b<\/li><\/ul>$/);
  assert.match(block("1. a\n2. b\nend"), /^<ol [^>]+><li>a<\/li><li>b<\/li><\/ol><p>end<\/p>$/);
  assert.equal(block("in\n1998. Then"), "<p>in 1998. Then</p>");
  assert.equal(block("a\n- 3"), '<p>a</p><ul style="list-style:disc;padding-left:1.4em"><li>3</li></ul>');
});
