// Problems the desk no longer hands out (lib/handoutstop.ts, data/settled_elsewhere/not_handed_out/list.json): not drawn,
// refused by name with the reason, and nothing else changes: proofs of them are accepted and credited as before.
// Run: node --experimental-strip-types --no-warnings --test tests/desk-handout-stop.test.mjs
// The route runs for real on small stubs (as tests/desk-flagged.test.mjs); the list is the real one.
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";

const LIST = (await import("../data/settled_elsewhere/not_handed_out/list.json", { with: { type: "json" } })).default;
const LISTED = "BealConjecture.beal_conjecture";
const OK = "Fine.fine_1";
const STEP_L = `${LISTED}.R1.H1`, STEP_OK = `${OK}.R1.H1`;
const state = { solved: [], kind: "open" };
globalThis.__deskStub = state;

// (no index of main or queue here: the desk as with DESK_FAIL_OPEN=1; tests/desk-step-onmain.test.mjs covers fail closed)
globalThis.__deskFailOpen = true;
const STUBS = {
  "@/lib/physics": `export const physicsProblems = [], physicsProblem = () => null, physicsStatement = () => "";`,
  "@/lib/biology": `export const biologyProblems = [], biologyProblem = () => null, biologyStatement = () => "";`,
  "@/lib/biology-challenges": `export const biologyChallenges = [], biologyChallenge = () => null, challengeRefusal = () => null;`,
  "server-only": ``,
  "@/lib/submitenv": `export const submitStore = () => null, submitLive = async () => false, deskFailOpen = () => globalThis.__deskFailOpen === true;`,
  // the site's queue (app/api/desk/next siteHeld): no store here, so never read
  "@/lib/edgecache": `export const cachedJSON = async (key, ttl, f) => f();`,
  "@/lib/submitcore": `export const EARLIEST_TTL = 20, deskHoldsCacheKey = async () => "k", deskHoldsView = async () => ({ holds: {} });`,
  "@/lib/acceptholds": `export const acceptHolds = async () => false;`,
  "@/lib/biology-openprs": `export const getOpenPrs = async () => new Map();`,
  "@/lib/flags": `export const BIOLOGY_ENABLED = false, PHYSICS_ENABLED = false, CS_ENABLED = false, CHEMISTRY_ENABLED = false;`,
  "@/lib/catalog": `
    const P = (id) => ({ id, decl: id, title: id, source: "test", get kind() { return globalThis.__deskStub.kind; }, difficulty: 30, fields: [], fame: 1 });
    export const PROBLEMS = [P(${JSON.stringify(LISTED)}), P(${JSON.stringify(OK)})];
    export const getProblem = (id) => PROBLEMS.find((p) => p.id === id);
    export const getFull = async (id) => ({ ...getProblem(id), statement: "", lean: "", module: "", file: "", line: 0, ref: "" });
    export const skeleton = () => "", proofPath = (p) => "proofs/" + p.id + ".lean", statementSkeleton = () => "";`,
  "@/data/elsewhere_cleared.json": `export default { entries: {} };`,
  "@/lib/db": `
    const step = (parent) => ({ id: parent + ".R1.H1", parent, reduction: parent + ".R1", k: 1, statement: "True", module: "", points: 5,
      created_at: "", solved: false, reduction_pr: "#1", reduction_by: "x" });
    export const addNote = async () => {}, touchProblem = async () => {}, getBioExisting = async () => new Set(),
      getBioPending = async () => new Map(), deskOnlineFor = () => true;
    export const deskOnline = true, deskDown = () => false, hashIp = () => "h";
    export const getElsewhereReports = async () => ({}), getLiveMap = async () => new Map();
    export const getStats = async () => ({ solved: globalThis.__deskStub.solved });
    export const getSteps = async (id) => [step(${JSON.stringify(LISTED)}), step(${JSON.stringify(OK)})].filter((s) => !id || s.id === id);
    export const getStepRows = async () => getSteps(), getNoRepeat = async () => null;`,
  "@/lib/team": `export const getFeed = async () => ({ team: [], notes: [] }), claimTeam = async () => ({ lease: "00000000-0000-0000-0000-000000000001", boardOn: false }), deadEnds = async () => [];`,
  "@/lib/desk": `export const bioLimit = async () => null, json = (b, status = 200) => new Response(JSON.stringify(b), { status }), clientIp = () => "1.1.1.1", guarded = (h) => h;`,
  "@/lib/site": `export const SITE = "https://example.invalid", REPO = "example/test";`,
  "@/lib/collab": `export const teamFields = () => ({});`,
  "@/content/event.json": `export default { title: "ended", start: "2000-01-01T00:00:00Z", end: "2000-01-02T00:00:00Z", problems: [] };`,
  "@/lib/event": `export const guideFor = () => null, inEvent = () => false, isEventStep = () => false, valueOnly = () => false, routeAll = false;`,
  "@/lib/pendingprs": `export const getPending = async () => new Map(), pendingCapped = () => new Set(), pendingError = (id) => ({ error: "proof_pending", id });`,
  "@/lib/deskoffline": `export const countHandout = async () => {}, dbDown = () => false, DEGRADED_NEXT = {}, offlineLease = () => "x", offlineScores = async (m) => m;`,
  // the merger's list of open pull requests (the caps): an empty fresh one unless a test sets prList
  "@/lib/submissions": `export const getPrList = async () => globalThis.__deskStub.prList === undefined
    ? { at: new Date().toISOString(), prs: [], queue: {} } : globalThis.__deskStub.prList;`,
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { source: STUBS[url.slice(5)], format: "module", shortCircuit: true };
    return next(url, context);
  },
});

const { handoutStop, stopText, STOPPED } = await import("../lib/handoutstop.ts");
const { computeWorld, normalizeEntry } = await import("../lib/ledgercore.ts");
const { GET } = await import("../app/api/desk/next/route.ts");
const ask = async (q) => {
  const r = await GET(new Request(`https://example.invalid/api/desk/next?handle=agent-1&${q}`));
  return { status: r.status, body: await r.json() };
};
const draws = async (q, n = 40) => {
  const seen = new Set();
  for (let i = 0; i < n; i++) seen.add((await ask(q)).body.problem?.id);
  return [...seen].sort();
};

test("a listed problem is no longer drawn, nor its steps; one that is not listed still is", async () => {
  assert.ok(handoutStop(LISTED));
  assert.deepEqual(await draws("kind=open"), [OK]);
  assert.deepEqual(await draws("kind=any"), [OK]);
  assert.deepEqual(await draws("kind=step"), [STEP_OK]);
  state.kind = "unformalized";
  try { assert.deepEqual(await draws("kind=formalize"), [OK]); } finally { state.kind = "open"; }
});

test("asked for by name, the desk says why and gives the source; force=1 still hands it out", async () => {
  for (const id of [LISTED, STEP_L]) {
    const r = await ask(`problem=${id}`);
    assert.equal(r.status, 409);
    assert.equal(r.body.error, "not_handed_out");
    assert.match(r.body.hint, /^Settled elsewhere on 2026-12-14, see the source\. Pull requests already open are still checked\./);
    assert.match(r.body.hint, /Halfway through a split .* remaining step by name with force=1\.$/);
    assert.equal(r.body.url, LIST.entries[LISTED].sources[0]);
    assert.equal(r.body.lease, undefined);
    const forced = await ask(`problem=${id}&force=1`);
    assert.equal(forced.status, 200);
    assert.ok(forced.body.lease);
  }
  assert.equal((await ask(`problem=${OK}`)).status, 200);
});

test("a listed problem solved here is answered as solved, by name and by step, as before its line", async () => {
  const solvedOnes = (ids) => ids.map((problem_id) => ({ problem_id }));
  state.solved = solvedOnes([LISTED]);
  try {
    const r = await ask(`problem=${LISTED}`);
    assert.equal(r.status, 409);
    assert.equal(r.body.error, "already_solved");
    assert.deepEqual(await draws("kind=open"), [OK]);
    state.solved = solvedOnes([STEP_L]);
    assert.equal((await ask(`problem=${STEP_L}`)).body.error, "not_found_or_solved");
    assert.equal((await ask(`problem=${LISTED}`)).body.error, "not_handed_out");
  } finally { state.solved = []; }
});

test("removing its line brings one problem back, alone", async () => {
  const other = Object.keys(LIST.entries).find((id) => id !== LISTED);
  const kept = STOPPED.get(LISTED);
  STOPPED.delete(LISTED);
  try {
    assert.deepEqual(await draws("kind=open"), [LISTED, OK]);
    assert.deepEqual(await draws("kind=step"), [STEP_L, STEP_OK]);
    assert.equal((await ask(`problem=${LISTED}`)).status, 200);
    assert.ok(handoutStop(other));
  } finally {
    STOPPED.set(LISTED, kept);
  }
  assert.deepEqual(await draws("kind=open"), [OK]);
});

test("work on a listed problem merged now (its split, a step, the proof) is credited exactly as without its line", () => {
  const e = (pr, path, handle, hyps = null) => normalizeEntry({ pr, path, polarity: "proof", hyps, handle, merged_at: "2026-12-22T12:00:00Z" });
  const world = () => computeWorld([e(1, `reductions/${LISTED}.R1.lean`, "a", 2), e(2, `proofs/${LISTED}.R1.H1.lean`, "b"), e(3, `proofs/${LISTED}.lean`, "c")],
    (x) => (x === LISTED ? { id: x, difficulty: 60, fame: 60, kind: "open" } : undefined), new Map(), "example/demo");
  const listed = world(), kept = STOPPED.get(LISTED);
  STOPPED.delete(LISTED);
  const paid = (w) => JSON.stringify([w.credits, [...w.firsts], [...w.byHandle]]);
  try { assert.equal(paid(listed), paid(world())); } finally { STOPPED.set(LISTED, kept); }
  assert.ok(listed.firsts.get(LISTED).points > 0);
  assert.ok(listed.firsts.has(STEP_L));
});

test("only the desk, the page text and the search read the list: no catalogue, points, credit, intake, verdict or merge code does", () => {
  const root = new URL("..", import.meta.url).pathname;
  const files = ["app", "lib", "worker", "scripts", "tools"].flatMap((d) => {
    try { return readdirSync(root + d, { recursive: true }).filter((f) => /\.(ts|tsx|mjs|js|py|sh)$/.test(f)).map((f) => `${d}/${f}`); } catch { return []; }
  });
  assert.ok(files.length > 100);
  const text = (f) => { try { return readFileSync(root + f, "utf8"); } catch { return ""; } };
  assert.deepEqual(files.filter((f) => /not_handed_out\/|lib\/handoutstop|\.\/handoutstop/.test(text(f))).sort(), ["app/api/desk/next/route.ts", "app/p/[id]/page.tsx", "lib/catalog.ts", "lib/find.ts", "lib/handoutstop.ts"]);
  // lib/find.ts is the search page: it only tells the reader that the desk does not offer the problem, and nothing but the search reads it
  assert.deepEqual(files.filter((f) => /lib\/find"|\.\/find"/.test(text(f))).sort(), ["app/api/search/route.ts", "app/search/page.tsx"]);
  // one level down, where the loader of scripts/build_data.mjs (the .json files of data/settled_elsewhere/) does not look
  assert.ok(!readdirSync(root + "data/settled_elsewhere").some((f) => f.endsWith(".json") && text(`data/settled_elsewhere/${f}`).includes('"not_handed_out"')));
  assert.match(text("scripts/build_data.mjs"), /path\.join\(ROOT, "data", "settled_elsewhere"\)\)\.filter\(\(f\) => f\.endsWith\("\.json"\)\)/);
});

test("a step belongs to its problem's line, at any depth; an id that only looks like one does not", () => {
  for (const id of [LISTED, STEP_L, `${STEP_L}.R2.H3`]) assert.equal(handoutStop(id), STOPPED.get(LISTED), id);
  for (const id of [OK, STEP_OK, `${LISTED}.Rest`, `${LISTED}.R1`, "WeierstrassCurve.Affine.Rat.weakBSD", ""]) assert.equal(handoutStop(id), null, id);
});

test("every line has a reason, a link and who checked it, and its last log entry says who approved adding it", () => {
  const last = new Map(LIST.log.map((l) => [l.id, l]));
  const TEXT = {
    settled: /^Settled elsewhere (on \d{4}-\d\d-\d\d|in \d{4}-\d\d), see the source\. /,
    announced: /^A Lean-checked proof was made public (on \d{4}-\d\d-\d\d|in \d{4}-\d\d); it is not refereed yet, see the source\. /,
    published: /^This statement is a theorem already published, see the source\. /,
    known: /^The answer to this question is already known, see the source\. /,
  };
  assert.equal(STOPPED.size, Object.keys(LIST.entries).length);
  for (const [id, e] of Object.entries(LIST.entries)) {
    assert.ok(e.sources.length && e.sources.every((u) => /^https:\/\/[^\s]+$/.test(u)), id);
    assert.ok(e.why && e.checked_by, id);
    assert.ok(TEXT[e.kind], `${id}: kind ${e.kind}`);
    assert.match(stopText(e), TEXT[e.kind], id);
    assert.match(stopText(e), / Pull requests already open are still checked\.$/, id);
    if (e.kind === "settled") assert.ok(e.date && e.settled_by, id);
    // not refereed: nothing in the line or its sentence says that it is settled
    if (e.kind === "announced") { assert.ok(e.date && e.by, id); assert.doesNotMatch(JSON.stringify(e) + stopText(e), /settled|solved/i, id); }
    // the list is public: no reason tells how easy a proof would be
    assert.doesNotMatch(e.why, /\b(one line|easy|easily|trivial|exercise|by definition)\b/i, id);
    assert.equal(last.get(id)?.do, "add", id);
    assert.ok(last.get(id).approved_by && last.get(id).approved_by !== "PENDING", `${id}: approved_by`);
  }
  for (const [id, l] of last) if (l.do === "remove") assert.ok(!(id in LIST.entries), `${id} was removed`);
});
