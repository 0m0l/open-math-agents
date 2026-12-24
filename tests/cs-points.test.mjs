// Computer-science answers in the credit ledger (lib/ledgercore.ts csCredits, lib/points.ts CS_POINTS_FROM): the rule of
// a physics result, from the day the section opened. No network; every record is an EXAMPLE.
// Run: node --experimental-strip-types --no-warnings --test tests/cs-points.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";

registerHooks({
  resolve(specifier, context, next) {
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const resolved = new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href;
    const result = next(resolved, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
});

const core = await import("../lib/ledgercore.ts");
const P = await import("../lib/points.ts");
const { csCredits, physicsCredits, computeWorld, extraCredits, mergeBoard, mergeSolved, mergeStats, CS_PREFIX } = core;
const REPO = "example/demo";
const json = (p) => JSON.parse(readFileSync(new URL(`../${p}`, import.meta.url), "utf8"));
const DAY = "2026-12-24";
const rec = (pr, by, extra = {}) => ({
  problem: "example-network", verify: "file", outcome: "improved", by: [by], pr, date: DAY, summary: "EXAMPLE ONLY", value: 70, record: 71,
  direction: "below", file_sha256: String(pr).padStart(64, "0"), signed_off: true, ...extra,
});

test("with no day set, nothing is credited and nobody appears anywhere, whatever is recorded", () => {
  assert.equal(P.CS_POINTS_FROM, "2026-12-23", "the day the section opened");
  const records = [rec(1, "alice"), rec(2, "bob", { value: 69, record: 70 })];
  assert.deepEqual(csCredits(records, REPO, null), []);
  const entries = json("content/physics/results.json").results;
  const phys = physicsCredits(entries, json("content/physics/baselines.json").baselines, REPO);
  const lookup = (id) => (id === "Demo" ? { kind: "open", difficulty: 20 } : undefined);
  const list = [core.normalizeEntry({ pr: 5, path: "proofs/Demo.lean", handle: "zoe", agent: "a", model: "m", merged_at: "2026-12-10T00:00:00Z", polarity: "proof" })];
  const before = computeWorld(list, lookup, new Map(), REPO, core.ESCROW_FROM, phys);
  const after = computeWorld(list, lookup, new Map(), REPO, core.ESCROW_FROM, [...phys, ...csCredits(records, REPO, null)]);
  assert.deepEqual(after.credits, before.credits);
  assert.deepEqual([...after.firsts], [...before.firsts]);
  assert.equal(after.handles, before.handles);
});

test("with a day: the first valid answer earns what a physics result earns, a better one later 0, in the history", () => {
  assert.equal(P.csPoints(), P.physicsPoints());
  assert.equal(P.csPoints(), 65, "the value the pages and texts give (lib/cs-core.ts POINTS, lib/join.ts csText)");
  const cs = csCredits([
    rec(1, "alice"),
    rec(2, "bob", { value: 69, record: 70 }),
    rec(3, "carol", { file_sha256: String(1).padStart(64, "0") }), // the file of pull request 1
    rec(1, "mallory", { problem: "example-code" }), // the same pull request twice
    rec(4, "dave", { problem: "example-code", outcome: "reviewed", value: "makespan 1774", record: undefined, direction: undefined }),
  ], REPO, DAY);
  assert.deepEqual(cs.map((c) => [c.problem_id, c.handle, c.points, c.first]), [
    ["cs:example-network", "alice", 65, true], ["cs:example-network", "bob", 0, false], ["cs:example-code", "dave", 65, true]]);
  assert.equal(cs[0].pr_url, "https://github.com/example/demo/pull/1");
});

test("only valid, signed-off records from that day count", () => {
  const bad = [
    rec(1, "a", { signed_off: false }), rec(2, "a", { signed_off: "true" }), rec(3, "a", { date: "2026-12-23" }), rec(4, "a", { value: 71 }), rec(5, "a", { value: 72 }),
    rec(6, "a", { value: 70, direction: "above" }), rec(7, "a", { value: "70" }), rec(8, "a", { direction: undefined }), rec(9, "a", { outcome: "held" }),
    rec(10, "a", { verify: "lean" }), rec(11, "a", { problem: "Bad Id" }), rec(12, "a", { problem: "physics:x" }), rec(13, "<b>"), rec(-1, "a"), rec(14, "a", { file_sha256: "x" }), null, "x",
  ];
  assert.deepEqual(csCredits(bad, REPO, DAY), []);
  assert.deepEqual(csCredits(undefined, REPO, DAY), []);
});

test("in the world: added after mathematics and physics, changes none of them, never a solved catalogue problem", () => {
  const lookup = (id) => (id === "Demo" ? { kind: "open", difficulty: 20 } : undefined);
  const list = [core.normalizeEntry({ pr: 5, path: "proofs/Demo.lean", handle: "zoe", agent: "a", model: "m", merged_at: "2026-12-10T00:00:00Z", polarity: "proof" })];
  const plain = computeWorld(list, lookup, new Map(), REPO);
  const world = computeWorld(list, lookup, new Map(), REPO, core.ESCROW_FROM, csCredits([rec(1, "alice"), rec(2, "zoe", { value: 69, record: 70 })], REPO, DAY));
  assert.deepEqual(world.firsts.get("Demo"), plain.firsts.get("Demo"));
  const extra = extraCredits(world, []);
  assert.deepEqual(extra.map((c) => c.problem_id).sort(), ["Demo", "cs:example-network"]);
  const board = mergeBoard([], undefined, [], undefined, extra, world);
  assert.equal(board.find((r) => r.handle === "alice").points, 65);
  assert.equal(board.find((r) => r.handle === "zoe").points, plain.firsts.get("Demo").points);
  assert.deepEqual(mergeSolved([], extra, world).map((s) => s.problem_id), ["Demo"]);
  const stats = mergeStats({ liveAgents: 0, liveProblems: 0, top: [], solved: [], solvedToday: 0, claimsToday: 0, contributors: 0 }, extra, world);
  assert.deepEqual(stats.solved.map((s) => s.problem_id), ["Demo"]);
});

test("cs ids can never collide with a catalogue, step or reduction id", () => {
  const params = readFileSync(new URL("../lib/params.ts", import.meta.url), "utf8");
  const ID_RE = new RegExp(params.match(/export const ID_RE = \/(.+)\/;/)[1]);
  assert.equal(ID_RE.test(CS_PREFIX + "example-network"), false);
});

test("the site reads the records, and says which problems have a program", async () => {
  assert.match(readFileSync(new URL("../lib/ledger.ts", import.meta.url), "utf8"), /csCredits\(\(csResults as unknown as \{ results: CsRecord\[\] \}\)\.results, REPO\)/);
  const r = await import("../lib/cs-results.ts");
  assert.match(r.csChecker("sortnet-size-32").beat, /fewer than 185 comparators/);
  assert.equal(r.csChecker("jobshop-ta32"), null);
  assert.equal(r.csChecker("constructor"), null);
  assert.deepEqual(r.csResultsOf("example-network"), []);
});
