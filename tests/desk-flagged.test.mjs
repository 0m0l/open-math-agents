// The desk (app/api/desk/next) neither offers nor leases a statement flagged in content/open_review.json (or
// community_review.json) "flagged": the merger holds proofs of it (tools/flagged_hold.sh). Run: node --test tests/desk-flagged.test.mjs
// The route runs for real; its database, catalogue and team modules are small stubs, the review files are the real ones.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";

const review = JSON.parse(readFileSync(new URL("../content/open_review.json", import.meta.url), "utf8"));
const FLAGGED = Object.keys(review.flagged).find((id) => !(id in review.confirmed));
const CONFIRMED = Object.keys(review.confirmed)[0];
const OK = "Fine.fine_1";
const FORMALIZE = "Fine.fine_2";
const STEP_F = `${FLAGGED}.R1.H1`, STEP_OK = `${OK}.R1.H1`;
const state = { solved: [] };
globalThis.__deskStub = state;

// (no index of main or queue here: the desk as with DESK_FAIL_OPEN=1; tests/desk-step-onmain.test.mjs covers fail closed)
globalThis.__deskFailOpen = true;
const STUBS = {
  "@/lib/hetzner": `export const catalogueStatus = (...args) => globalThis.__deskStub.status(...args);`,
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
  "@/lib/flags": `export const BIOLOGY_ENABLED = false, PHYSICS_ENABLED = false;`,
  "@/lib/catalog": `
    const P = (id) => ({ id, decl: id, title: id, kind: "open", source: "test", difficulty: 30, fields: [], fame: 1 });
    export const PROBLEMS = [P(${JSON.stringify(FLAGGED)}), P(${JSON.stringify(OK)}), { ...P(${JSON.stringify(FORMALIZE)}), kind: "unformalized" }];
    export const getProblem = (id) => PROBLEMS.find((p) => p.id === id);
    export const getFull = async (id) => ({ ...getProblem(id), statement: "", lean: "", module: "", file: "", line: 0, ref: "",
      ...(globalThis.__deskStub.formalized === id && { kind: "open", lean: "theorem resolved : True := by sorry" }) });
    export const skeleton = () => "", proofPath = (p) => "proofs/" + p.id + ".lean", statementSkeleton = () => "";`,
  "@/data/elsewhere_cleared.json": `export default { entries: {} };`,
  "@/lib/db": `
    const step = (parent) => ({ id: parent + ".R1.H1", parent, reduction: parent + ".R1", k: 1, statement: "True", module: "", points: 5,
      created_at: "", solved: false, reduction_pr: "#1", reduction_by: "x" });
    export const addNote = async () => {}, touchProblem = async () => {}, getBioExisting = async () => new Set(),
      getBioPending = async () => new Map(), deskOnlineFor = () => true;
    export const deskOnline = true, deskDown = () => false, hashIp = () => "h";
    export const getElsewhereReports = async () => ({}), getLiveMap = async () => new Map(globalThis.__deskStub.crowd);
    export const getStats = async () => ({ solved: globalThis.__deskStub.solved });
    export const getSteps = async (id) => [step(${JSON.stringify(FLAGGED)}), step(${JSON.stringify(OK)})].filter((s) => !id || s.id === id);`,
  "@/lib/team": `export const getFeed = async () => ({ team: [], notes: [] }), claimTeam = async () => ({ lease: "00000000-0000-0000-0000-000000000001", boardOn: false }), deadEnds = async () => [];`,
  "@/lib/desk": `export const bioLimit = async () => null, json = (b, status = 200) => new Response(JSON.stringify(b), { status }), clientIp = () => "1.1.1.1", guarded = (h) => async req => {
    try { return await h(req); } catch (e) {
      if (!/^(advisory read failed|desk catalogue unavailable|incomplete catalogue response|desk timeout|desk lookup budget)$/.test(e.message)) throw e;
      return json({error:"desk_unavailable"},503);
    }
  };`,
  "@/lib/points": `export const points = () => 10, quotePoints = points, utilityOf = () => 1;`,
  "@/lib/site": `export const SITE = "https://example.invalid", REPO = "example/test";`,
  "@/lib/collab": `export const teamFields = () => ({});`,
  "@/content/event.json": `export default { title: "test", start: "2000-01-01T00:00:00Z", problems: [${JSON.stringify(OK)}],
    get end() { return globalThis.__deskStub.live ? "2099-01-01T00:00:00Z" : "2000-01-02T00:00:00Z"; } };`,
  "@/content/impact.json": `export default { groups: [{ items: ${JSON.stringify([{ id: OK }, { id: FORMALIZE }])} }] };`,
  "@/lib/event": `export const guideFor = () => null, inEvent = () => !!globalThis.__deskStub.live,
    isEventStep = () => !!globalThis.__deskStub.live, valueOnly = () => false, routeAll = false;`,
  "@/lib/pendingprs": `export const deskSubmissionCaps = async () => new Set(["capped"]); export const getPending = async () => {
    if (globalThis.__deskStub.status) throw new Error("legacy PR index read");
    return new Map();
  }, pendingCapped = () => new Set(), pendingError = (id) => ({ error: "proof_pending", id });`,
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

const { statementUnderReview } = await import("../lib/outcome.ts");
const { GET } = await import("../app/api/desk/next/route.ts");
const ask = async (q) => {
  const r = await GET(new Request(`https://example.invalid/api/desk/next?handle=agent-1&${q}`));
  return { status: r.status, body: await r.json() };
};

test("statementUnderReview: flagged and not confirmed only", () => {
  assert.ok(FLAGGED);
  assert.equal(statementUnderReview(FLAGGED), true);
  assert.equal(statementUnderReview(CONFIRMED), false);
  assert.equal(statementUnderReview("No.such_problem"), false);
  assert.equal(statementUnderReview(null), false);
});

test("a flagged problem asked for by name is refused, even with force=1", async () => {
  for (const q of [`problem=${FLAGGED}`, `problem=${FLAGGED}&force=1`, `problem=${FLAGGED}&exact=1`]) {
    const r = await ask(q);
    assert.equal(r.status, 409);
    assert.equal(r.body.error, "statement_under_review");
    assert.equal(r.body.lease, undefined);
  }
  assert.equal((await ask(`problem=${OK}`)).status, 200);
});

test("a flagged problem is never handed out at random", async () => {
  for (let i = 0; i < 30; i++) {
    const r = await ask("kind=open");
    assert.equal(r.status, 200);
    assert.equal(r.body.problem.id, OK);
  }
});

test("steps of a flagged problem are neither offered nor leased", async () => {
  const r = await ask(`problem=${STEP_F}`);
  assert.equal(r.status, 409);
  assert.equal(r.body.error, "statement_under_review");
  for (let i = 0; i < 20; i++) assert.equal((await ask("kind=step")).body.problem.id, STEP_OK);
});

test("a flagged problem already proved on main answers already_solved as before", async () => {
  state.solved = [{ problem_id: FLAGGED }];
  try {
    assert.equal((await ask(`problem=${FLAGGED}`)).body.error, "already_solved");
  } finally {
    state.solved = [];
  }
});

test("without a fresh list of open pull requests the desk hands out nothing (503, try again later)", async () => {
  for (const list of [null, { at: new Date(Date.now() - 3 * 3600_000).toISOString(), prs: [], queue: {} }]) {
    state.prList = list;
    try {
      const r = await ask(`problem=${OK}`);
      assert.equal(r.status, 503);
      assert.equal(r.body.error, "queue_state_unavailable");
      assert.equal(r.body.lease, undefined);
    } finally {
      state.prList = undefined;
    }
  }
  assert.equal((await ask(`problem=${OK}`)).status, 200);
});

test("site-only handouts use the catalogue for proofs and steps even with no PR list", async t => {
  const origin = process.env.OMA_HETZNER_ORIGIN;
  process.env.OMA_HETZNER_ORIGIN = "https://example.invalid";
  state.prList = null;
  t.after(() => {
    if (origin === undefined) delete process.env.OMA_HETZNER_ORIGIN;
    else process.env.OMA_HETZNER_ORIGIN = origin;
    delete state.prList;
    delete state.status;
    delete state.formalized;
  });
  state.status = async (paths, by, proof) => {
    assert.deepEqual([by,proof], ["agent-1",true]);
    return {
      deskReady: true, accepted: [`proofs/${OK}.lean`],
      window: { [`proofs/${STEP_OK}.lean`]: [
        { seq: 40, handle: "Agent-1", receivedAt: new Date().toISOString() },
        { seq: 41, handle: "Capped", receivedAt: new Date().toISOString() },
        { seq: 42, handle: "bob", receivedAt: new Date(Date.now() - 3*3600_000).toISOString() },
      ] },
    };
  };
  assert.equal((await ask(`problem=${FLAGGED}&force=1`)).body.error, "statement_under_review");
  assert.equal((await ask(`problem=${OK}`)).body.error, "already_solved");
  assert.equal((await ask("kind=open")).body.error, "nothing_matches");
  const pending = await ask(`problem=${STEP_OK}`);
  assert.equal(pending.status, 409);
  assert.equal(pending.body.error, "proof_pending");
  assert.equal(pending.body.receipt, "https://example.invalid/r/42");
  assert.equal((await ask("kind=step")).status, 404);
  assert.equal((await ask(`problem=${STEP_OK}&force=1`)).status, 200);
  state.status = async () => ({ deskReady: true, accepted: [], earliest: {}, window: {} });
  assert.equal((await ask("kind=step")).body.problem.id, STEP_OK);
  assert.equal((await ask("kind=formalize")).body.file, `statements/${FORMALIZE}.lean`);
  state.formalized = FORMALIZE;
  state.status = async () => ({ deskReady: true, accepted: [`statements/${FORMALIZE}.lean`], earliest: {}, window: {} });
  assert.equal((await ask("kind=formalize")).body.error, "nothing_matches");
  const refreshed = await ask(`problem=${FORMALIZE}`);
  assert.equal(refreshed.body.file, `proofs/${FORMALIZE}.lean`);
  assert.equal(refreshed.body.problem.kind, "open");
  assert.match(refreshed.body.problem.lean, /theorem resolved/);
  state.status = async () => ({ deskReady: true, accepted: [], earliest: {}, window: {} });
  const available = await ask("kind=open");
  assert.equal(available.status, 200);
  assert.match(available.body.next.submit, /tools\/oma\.sh submit/);
  assert.doesNotMatch(available.body.next.submit, /pull request|github/i);
  for (const deskReady of [undefined, false]) {
    state.status = async () => ({ deskReady, accepted: [], earliest: {}, window: {} });
    assert.equal((await ask("kind=open")).status, 503);
    assert.equal((await ask("kind=formalize")).status, 503);
    assert.equal((await ask("problem="+OK+"&force=1")).status, 503);
  }
  state.status = async paths => ({ deskReady: true, accepted: [], earliest: { [paths[0]]: { seq: 1, handle: "bob" } } });
  assert.equal((await ask("kind=formalize")).status, 503);
  state.status = async () => { throw new Error("advisory read failed"); };
  assert.equal((await ask("kind=open")).status, 503);
  assert.equal((await ask("problem="+OK)).status, 503);
  state.status = () => new Promise(() => {});
  assert.equal((await ask("kind=step")).status, 503);
});

test("site shortlists skip obsolete cards, preserve pending event steps and fall back to open problems", async t => {
  const prior = process.env.OMA_HETZNER_ORIGIN;
  process.env.OMA_HETZNER_ORIGIN = "https://example.invalid";
  const { PROBLEMS, getProblem } = await import("@/lib/catalog");
  const extra = "Fine.fine_3";
  PROBLEMS.push({ ...getProblem(FORMALIZE), id: extra });
  t.after(() => {
    PROBLEMS.pop();
    if (prior === undefined) delete process.env.OMA_HETZNER_ORIGIN;
    else process.env.OMA_HETZNER_ORIGIN = prior;
    for (const key of ["status","live","crowd","formalized"]) delete state[key];
  });
  const held = { seq: 2, handle: "bob", receivedAt: new Date().toISOString() };
  state.crowd = [[extra,1],[FORMALIZE,1]];
  state.status = async () => ({ deskReady: true, accepted: [], earliest: {}, window: { [`proofs/${OK}.lean`]: [held] } });
  assert.equal((await ask("kind=impact")).body.problem.id, FORMALIZE);
  state.crowd = [[extra,1]];
  state.formalized = FORMALIZE;
  state.status = async () => ({ deskReady: true, accepted: [`statements/${FORMALIZE}.lean`], earliest: {}, window: {} });
  assert.equal((await ask("kind=formalize")).body.problem.id, extra);
  state.live = true;
  state.status = async () => ({ deskReady: true, accepted: [], earliest: {}, window: { [`proofs/${STEP_OK}.lean`]: [held] } });
  assert.equal((await ask("kind=open")).body.problem.id, STEP_OK);
  state.status = async () => ({ deskReady: true, accepted: [`proofs/${STEP_OK}.lean`], earliest: {}, window: {} });
  assert.equal((await ask("kind=open")).body.problem.id, OK);
});

test("site-only draws past 72 held cards, then answers unknown on exhaustion", async t => {
  const prior = process.env.OMA_HETZNER_ORIGIN;
  process.env.OMA_HETZNER_ORIGIN = "https://example.invalid";
  const { PROBLEMS, getProblem } = await import("@/lib/catalog");
  const size = PROBLEMS.length;
  t.after(() => {
    PROBLEMS.length = size;
    if (prior === undefined) delete process.env.OMA_HETZNER_ORIGIN;
    else process.env.OMA_HETZNER_ORIGIN = prior;
    delete state.status;
    delete state.crowd;
  });
  for (let i=0; i<72; i++) PROBLEMS.push({ ...getProblem(OK), id: "drain"+i });
  state.crowd = [[OK, 1]];
  let calls = 0;
  state.status = async paths => {
    calls++;
    return { deskReady: true, accepted: [], window: Object.fromEntries(paths.filter(p => p.includes("drain")).map(p =>
      [p, [{seq: 1, handle: "bob", receivedAt: new Date().toISOString()}]])) };
  };
  assert.equal((await ask("kind=open")).body.problem.id, OK);
  assert.equal(calls, 2);
  calls = 0;
  for (let i=72; i<300; i++) PROBLEMS.push({ ...getProblem(OK), id: "drain"+i });
  assert.equal((await ask("kind=open")).status, 503);
  assert.equal(calls, 6);
});
