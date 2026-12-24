// The desk's computer-science handouts (app/api/desk/next kind=cs): which problems, what the answer says, and that
// nothing changes with the section off. Run: node --test tests/desk-cs.test.mjs   (tests/cs_desk_stub.mjs: real route, small stubs)
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import test from "node:test";
import { GET, state } from "./cs_desk_stub.mjs";

const ask = async (q) => {
  const r = await GET(new Request(`https://example.invalid/api/desk/next?handle=agent-1&${q}`));
  return { status: r.status, body: await r.json() };
};
const drawn = async (q, n = 40) => { const s = new Set(); for (let i = 0; i < n; i++) s.add((await ask(q)).body.problem.id); return [...s].sort(); };

test("kind=cs hands out every open problem and only those: not withdrawn, answered, or a Lean one the desk cannot serve", async () => {
  assert.deepEqual(await drawn("kind=cs", 120), ["example-code", "example-lean", "example-lean-ready", "example-person"]);
});
test("check= and field= filter, a wrong check is refused", async () => {
  assert.deepEqual(await drawn("kind=cs&check=file"), ["example-code", "example-person"]);
  assert.deepEqual(await drawn("kind=cs&check=lean"), ["example-lean", "example-lean-ready"]);
  assert.deepEqual(await drawn("kind=cs&field=coding"), ["example-code"]);
  assert.equal((await ask("kind=cs&check=other")).body.error, "bad_check");
  assert.equal((await ask("kind=cs&field=nothing-like-it")).body.error, "nothing_matches");
});
test("the least crowded one first; one this handle holds elsewhere is skipped", async () => {
  state.crowd = { "example-code": 2 };
  assert.deepEqual(await drawn("kind=cs&check=file"), ["example-person"]);
  state.crowd = {};
  state.held = { "example-person": {} };
  assert.deepEqual(await drawn("kind=cs&check=file"), ["example-code"]);
  state.held = {};
});
test("a file problem: the record, what beats it, the format and the three files", async () => {
  const { status, body } = await ask("problem=example-code");
  assert.equal(status, 200);
  assert.equal(body.task, "cs");
  assert.equal(body.points, 65);
  assert.equal(body.problem.kind, "cs");
  assert.equal(body.problem.checkedBy, "program");
  assert.match(body.problem.record.beat.join(" "), /more than 3/);   // (a result that is not signed off changes nothing)
  assert.ok(body.format.length);
  assert.deepEqual(body.files.map((f) => f.path), ["answer.txt", "claim.json", "README.md"].map((f) => `evidence/cs/example-code/agent-1-1/${f}`));
  assert.ok(body.files[0].content.split("\n").every((l) => !l || l.startsWith("#")));
  assert.match(body.next.submit, /"CS result: example-code"/);
  assert.ok(!body.next.submit.includes(body.lease), "the whole lease is never in a pull request's text");
});
test("a file problem with no program says that a person reads the answer", async () => {
  const { body } = await ask("problem=example-person");
  assert.equal(body.problem.checkedBy, "person");
  assert.equal(body.problem.record, undefined);
  assert.match(body.instructions, /[Aa] person reads the answer/);
});
test("a Lean problem is handed out as mathematics: first its statement, then its proof", async () => {
  const s = (await ask("problem=example-lean")).body;
  assert.equal(s.task, "formalize");
  assert.equal(s.file, "statements/example-lean.lean");
  const p = (await ask("problem=example-lean-ready")).body;
  assert.equal(p.file, "proofs/example-lean-ready.lean");
});
test("by name: withdrawn and answered ones are refused with the reason, an unknown one is not found", async () => {
  let r = await ask("problem=example-gone");
  assert.deepEqual([r.status, r.body.error], [409, "withdrawn"]);
  assert.match(r.body.hint, /settled in 2020/);
  assert.equal((await ask("problem=example-gone&force=1")).body.error, "withdrawn");
  r = await ask("problem=example-done");
  assert.deepEqual([r.status, r.body.error], [409, "already_solved"]);
  r = await ask("problem=example-done&force=1");
  assert.equal(r.status, 200);
  assert.match(r.body.problem.record.beat.join(" "), /more than 4/, "the accepted answer is the value to beat");
  assert.equal((await ask("problem=example-lean-unlisted")).body.error, "not_available");
  assert.equal((await ask("kind=cs&problem=example-nothing")).status, 404);
});
test("one reported as settled elsewhere is off the desk", async () => {
  state.elsewhere = { "example-code": { url: "https://example.org/paper", at: "2026-12-01T00:00:00Z" } };
  assert.equal((await ask("problem=example-code")).body.error, "reported_solved_elsewhere");
  assert.deepEqual(await drawn("kind=cs&check=file"), ["example-person"]);
  state.elsewhere = {};
});
test("the default handout stays mathematics", async () => {
  assert.ok(!(await drawn("kind=open")).some((id) => id === "example-code" || id === "example-person"));
});
test("with the section off, no computer-science problem is known", () => {
  const out = execFileSync(process.execPath, ["--experimental-strip-types", "--no-warnings", "--input-type=module", "-e", `
    const { GET } = await import(${JSON.stringify(new URL("./cs_desk_stub.mjs", import.meta.url).href)});
    const s = []; for (const q of ["problem=example-code", "kind=cs&problem=example-code"]) s.push((await GET(new Request("https://example.invalid/api/desk/next?handle=a-1&" + q))).status);
    console.log(s.join());`], { env: { ...process.env, CS_OFF: "1" }, encoding: "utf8" });
  assert.equal(out.trim(), "404,404");
});
