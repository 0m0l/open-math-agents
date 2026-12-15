// Run: node --experimental-strip-types --test tests/test_oma_notes.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { Readable } from "node:stream";
import { readCapped } from "../lib/deskthrottle.ts";
import { planItems } from "../lib/snippet.ts";

test("CLI note delivery and recovery with the desk decoder and plan parser", async t => {
  const cwd = mkdtempSync(join(tmpdir(), "oma-notes-"));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  const state = join(cwd, ".oma");
  const id = "Example.p";
  mkdirSync(join(cwd, "tools"));
  copyFileSync(new URL("../tools/oma.sh", import.meta.url), join(cwd, "tools/oma.sh"));
  mkdirSync(join(state, "seen"), { recursive: true });
  const seen = join(state, "seen", id);
  writeFileSync(seen, "91");
  writeFileSync(join(state, "me"), "tester");
  const notes = [];
  const lease = join(state, "leases", id);
  const token = "11111111-1111-1111-1111-111111111111";
  const requests = [];
  let failure, feed = {}, since, releaseReply, changeLease;
  const server = createServer(async (req, res) => {
    const url = new URL(req.url, "http://localhost");
    res.setHeader("Content-Type", "application/json");
    if (url.pathname === "/api/desk/board") {
      since = url.searchParams.get("since");
      res.end(JSON.stringify({ problem: id, notes: [], last_note: 92, ...feed }));
      return;
    }
    if (url.pathname === "/api/desk/telemetry") return res.end("{}");
    requests.push(url.pathname.split("/").pop());
    assert.equal(url.searchParams.get("lease"), token);
    if (url.pathname === "/api/desk/release") {
      assert.equal(url.searchParams.get("reason"), "other");
      assert.equal(await readCapped({ body: Readable.toWeb(req) }, 80000), "");
      if (!releaseReply) return res.destroy();
      if (changeLease === "release") writeFileSync(lease, "replacement");
      if (releaseReply[0] === 307) res.setHeader("Location", "/api/desk/release");
      res.statusCode = releaseReply[0];
      return res.end(JSON.stringify(releaseReply[1]));
    }
    assert.equal(url.pathname, "/api/desk/note");
    if (changeLease === "note") writeFileSync(lease, "replacement");
    const raw = await readCapped({ body: Readable.toWeb(req) }, 80000);
    let note = raw;
    try {
      const obj = JSON.parse(raw);
      if (typeof obj?.note === "string") note = obj.note;
    } catch { /* plain text */ }
    notes.push(note.trim());
    if (failure === "drop") return res.destroy();
    if (failure === "missing") return res.end(JSON.stringify({ ok: true }));
    if (failure === "offline") return res.end(JSON.stringify({ ok: true, stored: false, degraded: true }));
    if (failure) {
      if (failure === 307) res.setHeader("Location", "/api/desk/note");
      res.statusCode = failure;
      res.end(JSON.stringify(failure === 503 ? { error: "desk_unavailable", hint: "Nothing was changed; retry in a minute." } : { error: "too_many_notes" }));
      return;
    }
    const items = planItems(note.trim());
    res.end(JSON.stringify({ ok: true, problem: id, id: notes.length, board: { added: items.length, skipped: 0 } }));
  });
  await new Promise(resolve => server.listen(0, "127.0.0.1", resolve));
  t.after(() => server.close());
  const env = { ...process.env, OMA_SITE: "http://127.0.0.1:" + server.address().port, OMA_PREVIEW_KEY: "", NO_PROXY: "127.0.0.1" };
  let launch = cwd;
  // User defaults must not replay non-idempotent POSTs.
  env.CURL_HOME = cwd;
  writeFileSync(join(cwd, ".curlrc"), "retry = 1\nlocation\nmax-redirs = 1\n");
  function run(cmd, input = "", ok = true) {
    return new Promise((resolve, reject) => {
      const args = Array.isArray(cmd) ? ["tools/oma.sh", "release", id, ...cmd]
        : ["tools/oma.sh", cmd, id, cmd === "board" ? "--recent" : "-"];
      const child = execFile("bash", [join(cwd, args[0]), ...args.slice(1)], { cwd: launch, env }, (err, stdout, stderr) => {
        if (ok !== !err || (err && err.code !== 1)) reject(new Error(stdout + stderr));
        else resolve(stdout + stderr);
      });
      child.stdin.end(input);
    });
  }
  function drafts() {
    return readdirSync(state).filter(name => name.startsWith("note.") && readdirSync(join(state, name)).includes("input")).map(name => readFileSync(join(state, name, "input"), "utf8"));
  }

  // Keep stdin open until the first bytes are on disk, then change the lease.
  async function changeDuringInput(args, initial, replacement) {
    const path = join(state, "leases", id);
    if (initial) writeFileSync(path, initial);
    else rmSync(path, { force: true });
    const first = "Original research from " + args[0] + " " + initial;
    const count = notes.length;
    const child = execFile("bash", ["tools/oma.sh", ...args], { cwd, env, timeout: 10000 });
    const done = new Promise(resolve => child.once("close", resolve));
    child.stdin.write(first);
    try {
      for (let n = 0; n < 500 && !drafts().includes(first); n++)
        await new Promise(resolve => setTimeout(resolve, 10));
      assert.ok(drafts().includes(first));
      writeFileSync(path, replacement);
    } finally {
      child.stdin.end("\r\nremaining research");
    }
    assert.equal(await done, 1);
    assert.ok(drafts().includes(first + "\r\nremaining research"));
    assert.equal(readFileSync(path, "utf8"), replacement);
    assert.equal(notes.length, count);
  }

  const original = "\uFEFFpartial research before lease lookup\r\n";
  await run("note", original, false);
  assert.deepEqual(drafts(), [original]);
  assert.equal(notes.length, 0);
  writeFileSync(lease, token);
  for (const newline of ["\n", "\r\n", "\r"]) {
    const plan = ["PLAN: induction", "lemma first : True", "lemma second : True", "remaining work"].join(newline);
    assert.match(await run("plan", "\uFEFF" + plan), /2 subgoals added/);
    assert.equal(notes.at(-1), plan.replace(/\r\n?/g, "\n"));
  }
  const literal = '{"note":"twenty characters of note","proof":"keep this too"}';
  await run("note", "\uFEFF" + literal);
  assert.equal(notes.at(-1), literal);
  assert.deepEqual(drafts(), [original]);
  await changeDuringInput(["note", id, "-"], "first", "replacement");
  await changeDuringInput(["plan", id, "-"], "", "late");
  writeFileSync(join(state, "leases", id), "11111111-1111-1111-1111-111111111111");
  const large = "x".repeat(80001);
  const oldCount = notes.length;
  await run("note", large, false);
  assert.ok(drafts().includes(large));
  assert.equal(notes.length, oldCount);
  for (failure of [503, 307, 409]) {
    const input = "Original research for response " + failure + "\r\n";
    const count = notes.length;
    const out = await run("note", input, false);
    assert.equal(notes.length, count + 1);
    assert.ok(drafts().includes(input));
    if (failure === 503) {
      assert.match(out, /unknown|uncertain|unconfirmed/i);
      assert.doesNotMatch(out, /nothing was changed|retry in a minute/i);
    }
  }

  feed = { truncated: true, notes: [{ id: 51, handle: "tester", note: literal, at: "2026-12-15T00:00" }] };
  for (let i = 0; i < 2; i++) {
    const recent = await run("board");
    assert.equal(since, "0");
    assert.ok(recent.includes(literal));
    assert.match(recent, /truncated|incomplete|limited|older|last 30/i);
  }
  feed = { degraded: true, hint: "database down" };
  await run("board", "", false);
  assert.equal(readFileSync(seen, "utf8"), "91");

  // The release may only follow a confirmed note, on the very same lease.
  const text = "https://example.org/research-result";
  const file = "research with spaces and results.md";
  writeFileSync(join(cwd, file), text);
  async function release(args, input, ok, expected) {
    requests.length = 0;
    const out = await run(["other", ...args], input, ok);
    assert.deepEqual(requests, expected);
    return out;
  }
  failure = undefined;
  for (const args of [["missing-research-handoff.md"], ["--note-file", "notes/missing draft.md"],
    ["--note-file", "missing-research-handoff.md"], ["--note-text", "short"], ["--note-text", "\uFEFF" + "x".repeat(19)],
    ["--note-text", "😀".repeat(10)], ["--note-text", "😀".repeat(2001)], ["--note-stdin", "extra"]]) {
    await release(args, "", false, []);
    assert.equal(readFileSync(lease, "utf8"), token);
  }
  await run(["partial", "--note-text", text], "", false);
  assert.deepEqual(requests, []);
  rmSync(lease);
  requests.length = 0;
  await changeDuringInput(["release", id, "other", "--note-stdin"], token, "replacement");
  assert.deepEqual(requests, []);
  rmSync(lease);
  const piped = "A piped missing lease release note\r\n";
  await release(["--note-stdin"], piped, false, []);
  assert.ok(drafts().includes(piped));
  writeFileSync(lease, token);
  for (failure of [409, 503, "drop", "offline", "missing"]) {
    const input = "Preserve this unconfirmed note " + failure + "\r\n";
    await release(["--note-stdin"], input, false, ["note"]);
    assert.ok(drafts().includes(input));
    assert.equal(readFileSync(lease, "utf8"), token);
  }
  failure = undefined;
  const before = drafts().sort();
  let key;
  for (releaseReply of [null, [503, {}], [307, {}], [200, {}], [200, { ok: true, problem: "Wrong.p" }],
    [200, { ok: true, stored: false }], [202, { accepted: true }], [409, { error: "refused" }]]) {
    const out = await release(["--note-text", text], "", false, ["note", "release"]);
    assert.match(out, /note saved.*without a note/s);
    assert.ok(!out.includes(token));
    const retry = out.match(/--retry-release ([0-9a-f]{64})/);
    assert.ok(retry);
    if (key) assert.equal(retry[1], key);
    key = retry[1];
    assert.equal(readFileSync(lease, "utf8"), token);
    assert.deepEqual(drafts().sort(), before);
  }
  await release(["--retry-release"], "", false, []);
  await release(["--retry-release", "invalid"], "", false, []);
  await run(["too_hard", "--retry-release", key], "", false);
  assert.deepEqual(requests, []);
  const replacement = "22222222-2222-2222-2222-222222222222";
  writeFileSync(lease, replacement);
  await release(["--retry-release", key], "", false, []);
  assert.equal(readFileSync(lease, "utf8"), replacement);
  writeFileSync(lease, token);
  releaseReply = [202, { stored: false, degraded: true }];
  await release(["--retry-release", key], "", false, ["release"]);
  assert.equal(readFileSync(lease, "utf8"), token);
  releaseReply = [200, { ok: true }];
  await release(["--retry-release", key], "", true, ["release"]); // retry without a duplicate
  assert.deepEqual(readdirSync(join(state, "leases")), []);
  for (const args of [["--note-file", file], ["--note-stdin"], ["--note-text", text], ["--note-text", file]]) {
    writeFileSync(lease, token);
    const expected = args[1] === file && args[0] === "--note-text" ? file : text;
    await release(args, text, true, ["note", "release"]);
    assert.equal(notes.at(-1), expected);
    assert.deepEqual(readdirSync(join(state, "leases")), []);
  }
  writeFileSync(lease, token);
  launch = join(cwd, "nested");
  mkdirSync(launch);
  writeFileSync(join(launch, file), "The caller selected this nested file");
  await release(["--note-file", file], "", true, ["note", "release"]);
  assert.equal(notes.at(-1), "The caller selected this nested file");
  launch = cwd;
  writeFileSync(lease, token);
  releaseReply = [409, { error: "not_active" }];
  const plan = "PLAN: induction\r\nlemma first : True\r\nlemma second : True\r\nremaining work";
  assert.match(await release(["--note-stdin"], plan, true, ["note", "release"]), /board additions: 2.*already ended/s);
  assert.deepEqual(readdirSync(join(state, "leases")), []);
  releaseReply = [200, { ok: true }];
  for (changeLease of ["note", "release"]) {
    writeFileSync(lease, token);
    const after = changeLease === "release";
    await release(["--note-text", text], "", after, after ? ["note", "release"] : ["note"]);
    assert.equal(readFileSync(lease, "utf8"), "replacement");
  }
  assert.deepEqual(drafts().sort(), before);
});
