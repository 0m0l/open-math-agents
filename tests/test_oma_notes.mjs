// Run: node --experimental-strip-types --test tests/test_oma_notes.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, statSync, writeFileSync } from "node:fs";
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
  for (const file of ["oma.sh", "lease_files.py"])
    copyFileSync(new URL("../tools/" + file, import.meta.url), join(cwd, "tools", file));
  mkdirSync(join(state, "seen"), { recursive: true });
  const seen = join(state, "seen", id);
  writeFileSync(seen, "91");
  writeFileSync(join(state, "me"), "tester");
  const notes = [];
  const lease = join(state, "leases", id);
  const token = "11111111-1111-1111-1111-111111111111";
  const requests = [];
  let failure, receipt, feed = {}, since, releaseReply, changeLease;
  const server = createServer(async (req, res) => {
    const url = new URL(req.url, "http://localhost");
    res.setHeader("Content-Type", "application/json");
    if (url.pathname === "/api/desk/board") {
      since = url.searchParams.get("since");
      res.end(JSON.stringify({ problem: id, notes: [], last_note: 92, ...feed }));
      return;
    }
    if (url.pathname === "/api/desk/telemetry") return res.end("{}");
    assert.equal(req.method, "POST");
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
    if (failure === "lost") return res.destroy();
    if (receipt) {
      if (receipt.error === "lead_taken") res.statusCode = 409;
      return res.end(JSON.stringify({ note, ...receipt }));
    }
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
  function run(cmd, input = "", ok = true, problem = id) {
    return new Promise((resolve, reject) => {
      const args = Array.isArray(cmd) ? ["release", problem, ...cmd] : [cmd, problem, cmd === "board" ? "--recent" : "-"];
      const child = execFile("bash", [join(cwd, "tools/oma.sh"), ...args], { cwd: launch, env }, (err, stdout, stderr) => {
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
  const minimum = "😀".repeat(10); // desk counts UTF-16 code units
  await run("note", minimum);
  assert.equal(notes.at(-1), minimum);
  await run("note", minimum.slice(2) + "x", false);
  assert.ok(drafts().includes(minimum.slice(2) + "x"));
  for (const [cmd, length] of [["note", 4000], ["plan", 3994]]) {
    const exact = "😀".repeat(length / 2);
    await run(cmd, exact);
    assert.equal(notes.at(-1), (cmd === "plan" ? "PLAN: " : "") + exact);
    const count = notes.length;
    await run(cmd, exact + "x", false);
    assert.equal(notes.length, count);
    assert.ok(drafts().includes(exact + "x"));
  }
  await run("note", literal.padEnd(80000));
  assert.equal(notes.at(-1), literal);
  const marker = "Fictional research never printed";
  receipt = { ok: true, stored: false, degraded: true };
  assert.match(await run("note", marker, false), /note not stored/);
  receipt = { ok: true, id: 8, stored: 0 };
  const rejected = await run("note", marker, false);
  assert.match(rejected, /unknown/);
  assert.ok(!rejected.includes(marker) && !rejected.includes('"ok"'));
  receipt = { ok: true, id: 9 };
  assert.ok(!(await run("note", marker)).includes(marker));
  assert.match(await run("plan", marker), /plan posted .*no subgoal addition confirmed/);
  receipt = { error: "lead_taken", note: 10 };
  assert.match(await run("note", marker, false), /reversed after note #10 was stored/);
  receipt = undefined;
  for (failure of [503, 307, 409, "lost"]) {
    const input = "Original research for response " + failure + "\r\n";
    const count = notes.length;
    const out = await run("note", input, false);
    assert.equal(notes.length, count + 1);
    assert.ok(drafts().includes(input));
    assert.ok(!out.includes(input.trim()));
    if (failure === "lost") assert.equal(notes.at(-1), input.trim());
    if (failure === 409) assert.match(out, /desk refused note: too_many_notes/);
    if (failure !== 409) {
      assert.match(out, /unknown|uncertain|unconfirmed/i);
      assert.doesNotMatch(out, /nothing was changed|retry in a minute/i);
    }
  }

  if (process.platform !== "win32") {
    for (const name of readdirSync(state).filter(n => n.startsWith("note."))) {
      assert.equal(statSync(join(state, name)).mode & 0o777, 0o700);
      assert.equal(statSync(join(state, name, "input")).mode & 0o777, 0o600);
      assert.deepEqual(readdirSync(join(state, name)), ["input"]);
    }
  }
  assert.match(await run("board"), /No recent notes returned/);
  feed = { notes: Array.from({ length: 30 }, (_, i) => ({ id: i + 1, handle: "tester", note: literal, at: "2026-12-15" })) };
  assert.match(await run("board"), /older notes may be missing/);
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
  // A body added by curl defaults would post another note on the release route.
  writeFileSync(join(cwd, ".curlrc"), "retry = 1\nlocation\nmax-redirs = 1\ndata = extra\n");
  failure = undefined;
  for (const args of [["missing-research-handoff.md"], ["--note-file", "notes/missing draft.md"],
    ["--note-file", "missing-research-handoff.md"], ["--note-text", "short"], ["--note-text", "\uFEFF" + "x".repeat(19)],
    ["--note-text", "😀".repeat(9)], ["--note-text", "😀".repeat(2001)], ["--note-stdin", "extra"]]) {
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
  for (const reply of [409, 503, "lost", 202, { ok: true, stored: false }, { ok: true }]) {
    receipt = typeof reply === "object" ? reply : undefined;
    failure = receipt ? undefined : reply;
    const input = "Preserve this unconfirmed note " + JSON.stringify(reply) + "\r\n";
    await release(["--note-stdin"], input, false, ["note"]);
    assert.ok(drafts().includes(input));
    assert.equal(readFileSync(lease, "utf8"), token);
  }
  failure = undefined;
  receipt = undefined;
  const before = drafts().sort();
  let key;
  for (releaseReply of [null, [503, {}], [307, {}], [200, {}], [200, { ok: true, problem: "Wrong.p" }],
    [200, { ok: true, stored: 0 }], [200, { ok: true, error: "" }], [409, { ok: true, error: "not_active" }],
    [200, { ok: true, stored: false }], [202, { accepted: true }], [409, { error: "refused" }]]) {
    const out = await release(["--note-text", text], "", false, ["note", "release"]);
    assert.match(out, /note saved.*without a note/s);
    assert.ok(!out.includes(token));
    const retry = out.match(/\ntools\/oma.sh release Example\.p other --retry-release ([0-9a-f]{64})\s*$/);
    assert.ok(retry);
    if (key) assert.equal(retry[1], key);
    key = retry[1];
    assert.equal(readFileSync(lease, "utf8"), token);
    assert.deepEqual(drafts().sort(), before);
  }
  await release(["--retry-release"], "", false, []);
  await release(["--retry-release", "invalid"], "", false, []);
  // Even an identical lease token must not make a retry portable.
  const retryArgs = ["other", "--retry-release", key];
  const mismatch = /retry does not match/;
  assert.match(await run(["too_hard", "--retry-release", key], "", false), mismatch);
  const site = env.OMA_SITE;
  env.OMA_SITE += "/other-desk";
  assert.match(await run(retryArgs, "", false), mismatch);
  env.OMA_SITE = site;
  const otherLease = join(state, "leases", "Other.p");
  writeFileSync(otherLease, token);
  assert.match(await run(retryArgs, "", false, "Other.p"), mismatch);
  assert.equal(readFileSync(otherLease, "utf8"), token);
  rmSync(otherLease);
  assert.deepEqual(requests, []);
  const replacement = "22222222-2222-2222-2222-222222222222";
  writeFileSync(lease, replacement);
  await release(["--retry-release", key], "", false, []);
  assert.equal(readFileSync(lease, "utf8"), replacement);
  writeFileSync(lease, token);
  releaseReply = [202, { stored: false, degraded: true }];
  await release(["--retry-release", key], "", false, ["release"]);
  assert.equal(readFileSync(lease, "utf8"), token);
  releaseReply = [200, { ok: true, echo: token }];
  const retryResult = await release(["--retry-release", key], "", true, ["release"]);
  assert.match(retryResult, /assignment released/);
  assert.ok(!retryResult.includes(token));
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
  // solved-elsewhere: no "Reported" when the desk refuses the link (app/api/desk/note "elsewhere")
  changeLease = failure = undefined;
  writeFileSync(join(cwd, ".curlrc"), "");
  for (const refused of [false, true]) {
    writeFileSync(lease, token);
    receipt = { ok: true, id: 11, ...(refused ? { elsewhere: { listed: false, hint: "Your note is stored, but the link was not added" } } : {}) };
    const out = await new Promise((resolve, reject) => execFile("bash", [join(cwd, "tools/oma.sh"), "solved-elsewhere", id, "https://example.org/1"], { cwd, env },
      (err, stdout, stderr) => err ? reject(new Error(stdout + stderr)) : resolve(stdout)));
    assert.match(notes.at(-1), /^SOLVED ELSEWHERE: https:\/\/example\.org\/1\n/);
    assert.equal(/^Reported\./m.test(out), !refused);
    assert.equal(/^Link not added/m.test(out) && out.includes("the link was not added"), refused);
    assert.deepEqual(readdirSync(join(state, "leases")), []);
  }
});
