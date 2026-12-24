// The desk never hands out a problem whose proof is already on main (lib/deskonmain.ts pickOffMain, used by
// app/api/desk/next for catalogue problems). Problem ids are EXAMPLES. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/deskonmain.test.mjs   (Node 22.13+)
import { test } from "node:test";
import assert from "node:assert/strict";
import { pickOffMain, drawer as deskDrawer, forgetOnMain, knownOnMain, DeskUnknown } from "../lib/deskonmain.ts";

// draws the candidates in order, skipping those in skip (the desk's weighted choice, made deterministic)
const drawer = (ids) => (skip) => { const id = ids.find((x) => !skip.has(x)); return id ? { id } : null; };
const index = (onMainIds, calls) => async (ids) => { calls?.push(ids); return new Set(ids.filter((x) => onMainIds.includes(x))); };

test("skips problems whose proof is on main, keeps the draw order", async () => {
  forgetOnMain();
  const calls = [];
  const p = await pickOffMain(drawer(["a", "b", "c", "d"]), index(["a", "b"], calls), 3, 3);
  assert.equal(p.id, "c");
  assert.deepEqual(calls, [["a", "b", "c"]]);   // one read for the whole batch
  assert.ok(knownOnMain("a") && knownOnMain("b") && !knownOnMain("c"));
});

test("remembers what it found: no second read for a known one", async () => {
  forgetOnMain();
  await pickOffMain(drawer(["a", "b"]), index(["a"]), 1, 3);
  const calls = [];
  const p = await pickOffMain(drawer(["a", "b"]), index(["a"], calls), 4, 3);
  assert.equal(p.id, "b");
  assert.deepEqual(calls, [["b"]]);
});

test("next batches when a whole batch is on main; null after the last round", async () => {
  forgetOnMain();
  const calls = [];
  const p = await pickOffMain(drawer(["a", "b", "c", "d", "e"]), index(["a", "b", "c", "d"], calls), 2, 3);
  assert.equal(p.id, "e");
  assert.equal(calls.length, 3);
  forgetOnMain();
  assert.equal(await pickOffMain(drawer(["a", "b", "c", "d", "e", "f", "g"]), index(["a", "b", "c", "d", "e", "f", "g"]), 2, 3), null);
});

test("fails open: no usable index, or an error, gives the first draw as before", async () => {
  forgetOnMain();
  assert.equal((await pickOffMain(drawer(["a", "b"]), async () => null)).id, "a");
  assert.equal((await pickOffMain(drawer(["a", "b"]), async () => { throw new Error("d1 down"); })).id, "a");
  assert.equal(knownOnMain("a"), false);
});

test("no candidates: null", async () => {
  forgetOnMain();
  assert.equal(await pickOffMain(drawer([]), index([])), null);
});

test("held: skips the candidates held now, asked once per batch for those not on main, never remembered", async () => {
  forgetOnMain();
  const asked = [];
  const held = async (ids) => { asked.push(ids); return new Set(ids.filter((x) => x === "b")); };
  const p = await pickOffMain(drawer(["a", "b", "c"]), index(["a"]), 3, 3, held);
  assert.equal(p.id, "c");
  assert.deepEqual(asked, [["b", "c"]]);   // "a" is on main: not asked about
  assert.ok(!knownOnMain("b"));            // a hold ends: never remembered as on main
  const q = await pickOffMain(drawer(["b", "c"]), index([]), 3, 3, async () => new Set());
  assert.equal(q.id, "b");
});

test("held: every candidate of a batch held, the next batch; fails open when it cannot tell", async () => {
  forgetOnMain();
  const p = await pickOffMain(drawer(["a", "b", "c"]), index([]), 2, 3, async (ids) => new Set(ids.filter((x) => x !== "c")));
  assert.equal(p.id, "c");
  forgetOnMain();
  assert.equal((await pickOffMain(drawer(["a", "b"]), index([]), 2, 3, async () => null)).id, "a");
  assert.equal((await pickOffMain(drawer(["a", "b"]), index([]), 2, 3, async () => { throw new Error("down"); })).id, "a");
  // no usable index of main: held still applies
  assert.equal((await pickOffMain(drawer(["a", "b"]), async () => null, 2, 3, async () => new Set(["a"]))).id, "b");
});

test("knownHeld (review r1 P1-C): items known held are skipped before drawing, so 72+ held at the front never use up the draws", async () => {
  forgetOnMain();
  const ids = [...Array.from({ length: 100 }, (_, i) => `h${i}`), "free"];
  const known = new Set(ids.slice(0, 100));
  let reads = 0;
  const held = async (xs) => { reads++; return new Set(xs.filter((x) => known.has(x))); };
  // without knownHeld: 3 batches of 24 all held, then one held-unknown candidate handed out (fail open, r2 P1-C)
  assert.equal((await pickOffMain(drawer(ids), index([]), 24, 3, held)).id, "h72");
  // with it: the held ones are skipped without a read, the free one handed out
  reads = 0;
  assert.equal((await pickOffMain(drawer(ids), index([]), 24, 3, held, (id) => known.has(id))).id, "free");
  assert.equal(reads, 1);
});

test("review r2 P1-C: rounds used up by holds not yet known: one more batch, the first not on main handed out (fail open), never null while candidates remain; none left: null", async () => {
  forgetOnMain();
  const ids = [...Array.from({ length: 100 }, (_, i) => `h${i}`), "free"];
  const known = new Set(ids.slice(0, 100));
  const held = async (xs) => new Set(xs.filter((x) => known.has(x)));
  const p = await pickOffMain(drawer(ids), index(["h72"]), 24, 3, held);
  assert.equal(p.id, "h73", "past the 72 drawn: h72 on main skipped, h73 (holds unknown) handed out");
  forgetOnMain();
  // everything held and nothing left to draw: null (as before)
  assert.equal(await pickOffMain(drawer(["a", "b"]), index([]), 24, 3, async (xs) => new Set(xs)), null);
  // no holds seen, every round on main: null (never a solved one)
  forgetOnMain();
  assert.equal(await pickOffMain(drawer(Array.from({ length: 100 }, (_, i) => `m${i}`)), async (xs) => new Set(xs), 24, 3, async () => new Set()), null);
});

test("review r3 P1-1: the extra batch all on main draws the next one: 72 held + 24 on main + 1 free hands out the free one", async () => {
  forgetOnMain();
  const ids = [...Array.from({ length: 72 }, (_, i) => `h${i}`), ...Array.from({ length: 24 }, (_, i) => `m${i}`), "free"];
  const held = async (xs) => new Set(xs.filter((x) => x.startsWith("h")));
  const onMain = async (xs) => new Set(xs.filter((x) => x.startsWith("m")));
  assert.equal((await pickOffMain(drawer(ids), onMain, 24, 3, held)).id, "free");
});

test("review r3 P1-2: the extra reads end by `until`: a hanging index there hands out the first drawn, in time", async () => {
  forgetOnMain();
  const ids = [...Array.from({ length: 72 }, (_, i) => `h${i}`), "x1", "x2"];
  const held = async (xs) => new Set(xs.filter((x) => x.startsWith("h")));
  let calls = 0;
  const onMain = async (xs) => (++calls <= 3 ? new Set() : new Promise(() => {}));
  const t0 = Date.now();
  const p = await pickOffMain(drawer(ids), onMain, 24, 3, held, undefined, Date.now() + 200);
  assert.equal(p.id, "x1");
  assert.ok(Date.now() - t0 < 1500, `${Date.now() - t0} ms`);
});

// Fail closed (21 Dec 2026): with `strict` (the desk unless DESK_FAIL_OPEN=1), nothing it could not check is handed out
const unknown = (what) => (e) => e instanceof DeskUnknown && e.what === what;
test("strict: an index that cannot tell (null or an error) throws DeskUnknown('main'), never the first draw", async () => {
  forgetOnMain();
  for (const onMain of [async () => null, async () => { throw new Error("d1"); }]) {
    await assert.rejects(pickOffMain(drawer(["a", "b"]), onMain, 3, 3, undefined, undefined, undefined, true), unknown("main"));
  }
  // with a usable index, as before
  assert.equal((await pickOffMain(drawer(["a", "b"]), index(["a"]), 3, 3, undefined, undefined, undefined, true)).id, "b");
});

test("strict: holds that cannot be read (null, an error, a read past the budget) throw DeskUnknown('holds')", async () => {
  for (const held of [async () => null, async () => { throw new Error("d1"); }]) {
    forgetOnMain();
    await assert.rejects(pickOffMain(drawer(["a", "b"]), index([]), 3, 3, held, undefined, undefined, true), unknown("holds"));
  }
  forgetOnMain();
  assert.equal((await pickOffMain(drawer(["a", "b"]), index([]), 3, 3, async (xs) => new Set(xs.slice(0, 1)), undefined, undefined, true)).id, "b");
});

test("strict: the extra batches (after holds) never hand out unchecked: index out of time or unknown throws, holds of the extra batch read and kept", async () => {
  // out of time (`until` passed or a hanging index): DeskUnknown('main'), not the first drawn
  forgetOnMain();
  const ids = [...Array.from({ length: 72 }, (_, i) => `h${i}`), "x1", "x2"];
  const held = async (xs) => new Set(xs.filter((x) => x.startsWith("h")));
  let calls = 0;
  const hang = async (xs) => (++calls <= 3 ? new Set() : new Promise(() => {}));
  const t0 = Date.now();
  await assert.rejects(pickOffMain(drawer(ids), hang, 24, 3, held, undefined, Date.now() + 200, true), unknown("main"));
  assert.ok(Date.now() - t0 < 1500, `${Date.now() - t0} ms`);
  forgetOnMain();
  await assert.rejects(pickOffMain(drawer(ids), async (xs) => (xs[0].startsWith("h") ? new Set() : null), 24, 3, held, undefined, undefined, true), unknown("main"));
  // the extra batch's holds are read: held ones skipped, the free one handed out
  forgetOnMain();
  const many = [...Array.from({ length: 100 }, (_, i) => `h${i}`), "free"];
  assert.equal((await pickOffMain(drawer(many), index([]), 24, 3, held, undefined, undefined, true)).id, "free");
  // and holds unknown there: DeskUnknown('holds')
  forgetOnMain();
  let n = 0;
  const flaky = async (xs) => (++n <= 3 ? new Set(xs) : null);
  await assert.rejects(pickOffMain(drawer(many), index([]), 24, 3, flaky, undefined, undefined, true), unknown("holds"));
});

const none = new Set();
const drain = (d) => { const out = []; for (let c; (c = d(none)); ) out.push(c.id); return out; };
const list = (...ids) => ids.map((id) => ({ id }));

test("drawer: every candidate once, the least crowded first, those with a pull request waiting after the others as crowded", () => {
  const crowd = new Map([["b", 1], ["c", 1], ["d", 3]]);
  for (let i = 0; i < 50; i++) {
    const got = drain(deskDrawer(list("d", "c", "b", "a", "e"), crowd, () => 1, new Map([["a", {}], ["b", {}]])));
    assert.deepEqual(got, ["e", "a", "c", "b", "d"]);   // crowd 0: e, then a (waiting); crowd 1: c, then b; crowd 3: d
  }
  assert.deepEqual(drain(deskDrawer([], crowd, () => 1)), []);
});

test("drawer: skips what is in skip, and gives nothing twice", () => {
  for (let i = 0; i < 50; i++) {
    const d = deskDrawer(list("a", "b", "c"), new Map(), () => 1), skip = new Set(["b"]);
    assert.deepEqual([d(skip).id, d(skip).id].sort(), ["a", "c"]);
    assert.equal(d(skip), null);
    assert.equal(d(skip), null);
  }
});

test("drawer: equals are drawn in proportion to their weight (at least 1), the second draw among those left", () => {
  const w = { a: 6, b: 3, c: 0 }, n = 40_000, first = { a: 0, b: 0, c: 0 };
  let bAfterA = 0;
  for (let i = 0; i < n; i++) {
    const d = deskDrawer(list("a", "b", "c"), new Map(), (x) => w[x.id]);
    const x = d(none).id;
    first[x]++;
    if (x === "a" && d(none).id === "b") bAfterA++;
  }
  for (const [id, share] of [["a", 0.6], ["b", 0.3], ["c", 0.1]]) assert.ok(Math.abs(first[id] / n - share) < 0.02, `${id}: ${first[id] / n}`);
  assert.ok(Math.abs(bAfterA / first.a - 0.75) < 0.02, `b after a: ${bAfterA / first.a}`);
});

test("drawer: 300 draws among 60,000 candidates look each candidate up once", () => {
  let looked = 0;
  const crowd = { get: (id) => { looked++; return id === "x0" ? 1 : undefined; } };
  const d = deskDrawer(Array.from({ length: 60_000 }, (_, i) => ({ id: `x${i}` })), crowd, () => 1);
  const seen = new Set();
  for (let i = 0; i < 300; i++) seen.add(d(seen).id);
  assert.equal(seen.size, 300);
  assert.equal(looked, 60_000);
});

// lib/norepeat.ts (23 Dec 2026, owner's call): the desk's choice puts last what this handle released in the last 7 days
// (rank 2) and, before those, what many handed back without progress (rank 1); nothing is removed.
const { noRepeatRank, lowestRank, noRepeatOn, idSet } = await import("../lib/norepeat.ts");
const ids = (...xs) => xs.map((id) => ({ id }));
const drawAll = (d) => { const out = []; const skip = new Set(); for (let c; (c = d(skip)); ) { out.push(c.id); skip.add(c.id); } return out; };

test("norepeat: released last (even under every crowd), stale after the rest, crowd and pull requests as before within a rank", () => {
  const rank = noRepeatRank({ released: new Set(["r"]), stale: new Set(["s", "s2"]) });
  const crowd = new Map([["busy", 5], ["s2", 0], ["a", 1]]);
  for (let i = 0; i < 20; i++) {
    const order = drawAll(deskDrawer(ids("r", "s", "busy", "a", "s2", "free"), crowd, () => 1, new Map([["free", 1]]), rank));
    assert.equal(order[0], "free");                  // crowd 0 with a pull request waiting: level 1, before crowd 1
    assert.deepEqual(order.slice(1, 3), ["a", "busy"]);
    assert.deepEqual(new Set(order.slice(3, 5)), new Set(["s", "s2"]));
    assert.equal(order[5], "r");                       // every candidate still drawn: the released one last
  }
});

test("norepeat: without lists (switched off, unreadable, empty) the draw is exactly as before", () => {
  assert.equal(noRepeatRank(null), undefined);
  assert.equal(noRepeatRank(undefined), undefined);
  assert.equal(noRepeatRank({ released: new Set(), stale: new Set() }), undefined);
  const crowd = new Map([["b", 1]]);
  for (let i = 0; i < 10; i++) assert.deepEqual(drawAll(deskDrawer(ids("b", "a"), crowd, () => 1, undefined, undefined)), ["a", "b"]);
});

test("norepeat: pickOffMain hands out the next one, and the released one when it is the only one left (never nothing)", async () => {
  forgetOnMain();
  const rank = noRepeatRank({ released: new Set(["r1", "r2"]), stale: new Set() });
  const p = await pickOffMain(deskDrawer(ids("r1", "f", "r2"), new Map(), () => 1, undefined, rank), index([]), 24, 3);
  assert.equal(p.id, "f");
  forgetOnMain();
  const q = await pickOffMain(deskDrawer(ids("r1", "f"), new Map(), () => 1, undefined, rank), index(["f"]), 24, 3);
  assert.equal(q.id, "r1");                         // f is on main: the released one rather than nothing_matches
  forgetOnMain();
  const only = await pickOffMain(deskDrawer(ids("r1", "r2"), new Map(), () => 1, undefined, rank), index([]), 24, 3);
  assert.ok(["r1", "r2"].includes(only.id));
});

test("norepeat: lowestRank (plain picks: physics, cs files, biology, formalize) keeps the lowest rank present, all without a rank", () => {
  const rank = noRepeatRank({ released: new Set(["r"]), stale: new Set(["s"]) });
  assert.deepEqual(lowestRank(ids("r", "s", "a", "b"), rank).map((x) => x.id), ["a", "b"]);
  assert.deepEqual(lowestRank(ids("r", "s"), rank).map((x) => x.id), ["s"]);
  assert.deepEqual(lowestRank(ids("r"), rank).map((x) => x.id), ["r"]);
  assert.deepEqual(lowestRank(ids("r", "s"), undefined).map((x) => x.id), ["r", "s"]);
  assert.deepEqual(lowestRank([], rank), []);
});

test("norepeat: the switch is off only for \"0\"; the database's lists are read as arrays of ids only", () => {
  for (const v of [undefined, null, "", "1", " 1 ", "yes"]) assert.equal(noRepeatOn(v), true, String(v));
  for (const v of ["0", " 0 ", 0]) assert.equal(noRepeatOn(v), false, String(v));
  assert.deepEqual([...idSet(["a", "", 3, "b", "a"])], ["a", "b"]);
  assert.equal(idSet({ error: "x" }), null);
  assert.equal(idSet(null), null);
});
