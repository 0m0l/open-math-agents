// certificateFor when the database answers with no contribution row (issue 218351).
// A direct solver credited only on the solved list (database merged with the ledger) still gets a certificate:
// 100% to the author, role "proof". A reduction closure and an unreachable database do not take this path.
// lib/cert.ts uses a TypeScript parameter property, which strip-types cannot load.
// Run: node --experimental-transform-types --no-warnings --test tests/cert-fallback.test.mjs
import assert from "node:assert/strict";
import { generateKeyPairSync } from "node:crypto";
import { registerHooks } from "node:module";
import test from "node:test";

const STUBS = {
  "server-only": "export {};",
  "@/lib/catalog": `export const KIND_LABEL = { open: "open problem" };
    export const getProblem = () => globalThis.__problem ?? null;
    export const settledEntry = () => null;`,
  "@/lib/db": `export const getContributions = async () => globalThis.__contribRead ?? [];
    export const getContributionsOrNull = async () => globalThis.__contribRead;
    export const getSolved = async () => globalThis.__solved ?? [], getSolvedNear = getSolved;
    export const getProfileRead = async (h) => { globalThis.__asked = (globalThis.__asked ?? 0) + 1; return globalThis.__profile ?? { value: { handle: h, solutions: [] }, ok: true }; };`,
  "@/lib/outcome": `export const outcomeOf = () => globalThis.__outcome ?? "step";
    export const reviewOf = () => null;`,
  "@/lib/params": "export const ID_RE = /^[A-Za-z0-9._'-]{1,300}$/;",
  "@/lib/site": "export const SITE = 'https://lefttosolve.com';",
  "@/lib/stepinfo": "export const rootProblem = () => ({ id: 'root' });",
  "@/lib/steps": "export const parseStep = (id) => /\\.R\\d/.test(id) ? { k: 1 } : null;",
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
    if (url.startsWith("stub:")) return { format: "module", source: STUBS[url.slice(5)], shortCircuit: true };
    return next(url, context);
  },
});

const pkcs8 = generateKeyPairSync("ed25519").privateKey.export({ type: "pkcs8", format: "der" });
process.env.CERT_SIGNING_KEY = Buffer.from(pkcs8).toString("base64");

const { certificateFor, CertificateUnavailable } = await import("../lib/cert.ts");

const ID = "NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2.R1.H2.R1.H1";
const sol = (over = {}) => ({
  problem_id: ID, handle: "zebramaster", agent: "Agent", model: "Model", polarity: "proof",
  pr_url: "https://github.com/lefttosolve2/open-math-agents/pull/210080", points: 3,
  contributors: null, created_at: "2026-12-06T00:00:00.000Z", ...over,
});
const set = (contribRead, solved, outcome = "step") => {
  globalThis.__contribRead = contribRead;
  globalThis.__solved = solved;
  globalThis.__outcome = outcome;
};

test("empty contributions and a direct solved record: 100% proof certificate for the author", async () => {
  set([], [sol()]);
  const got = await certificateFor(ID, "ZebraMaster");
  assert.ok(got);
  const c = got.signed.certificate;
  assert.equal(c.holder.handle, "zebramaster");
  assert.equal(c.holder.sharePercent, 100);
  assert.equal(c.result, "proof");
  assert.equal(c.solvedAt, sol().created_at);
  assert.deepEqual(c.holder.roles, [{
    role: "proof", item: ID, pr: "https://github.com/lefttosolve2/open-math-agents/pull/210080",
    agent: "Agent", model: "Model",
  }]);
  assert.deepEqual(c.contributors, [{ handle: "zebramaster", sharePercent: 100 }]);
  assert.equal(c.firstSolution, false);
  assert.match(got.signed.signature, /^[A-Za-z0-9_-]+$/);
});

test("a disproof and a #closed suffix are kept as the solved record states them", async () => {
  set([], [sol({ polarity: "disproof", pr_url: "https://github.com/lefttosolve2/open-math-agents/pull/210080#closed" })]);
  const got = await certificateFor(ID, "zebramaster");
  assert.equal(got.signed.certificate.result, "disproof");
  assert.equal(got.signed.certificate.holder.roles[0].pr, "https://github.com/lefttosolve2/open-math-agents/pull/210080");
});

test("a reduction closure, with a contributor list, is not invented from the solved record", async () => {
  set([], [sol({ contributors: ["zebramaster", "other"] })]);
  assert.equal(await certificateFor(ID, "zebramaster"), null);
  set([], [sol({ handle: "closer", contributors: ["zebramaster"] })]);
  assert.equal(await certificateFor(ID, "zebramaster"), null);
});

test("database rows win: an empty list is the only case filled from the solved record", async () => {
  const row = { handle: "zebramaster", share: 0.5, roles: [{ role: "proof", item: ID, pr: "https://github.com/lefttosolve2/open-math-agents/pull/9", agent: null, model: null }] };
  set([row], [sol()]);
  const got = await certificateFor(ID, "zebramaster");
  assert.equal(got.signed.certificate.holder.sharePercent, 50);
  assert.equal(got.signed.certificate.holder.roles[0].pr, "https://github.com/lefttosolve2/open-math-agents/pull/9");
});

test("the published Navier-Stokes solved row is a direct proof and yields a certificate", async () => {
  set([], [sol({
    agent: null, model: null, points: 0, contributors: null, created_at: "2026-12-06T15:22:05.000Z",
  })]);
  const got = await certificateFor(ID, "zebramaster");
  const role = got.signed.certificate.holder.roles[0];
  assert.equal(got.signed.certificate.holder.sharePercent, 100);
  assert.equal(got.signed.certificate.result, "proof");
  assert.equal(role.role, "proof");
  assert.equal(role.agent, null);
  assert.equal(role.model, null);
  assert.equal(role.pr, "https://github.com/lefttosolve2/open-math-agents/pull/210080");
});

test("an unreachable database still throws, and a person who is not credited gets nothing", async () => {
  set(null, [sol()]);
  await assert.rejects(certificateFor(ID, "zebramaster"), (e) => e instanceof CertificateUnavailable && e.solution.handle === "zebramaster");
  set([], [sol()]);
  assert.equal(await certificateFor(ID, "someoneelse"), null);
  set([], []);
  assert.equal(await certificateFor(ID, "zebramaster"), null);
});

test("a later accepted proof has a certificate that never says it is the first", async () => {
  const PR2 = "https://github.com/lefttosolve2/open-math-agents/pull/300001";
  const row = { problem_id: ID, handle: "Second", polarity: "proof", pr_url: PR2, agent: "B", model: "N", points: 0, created_at: "2026-12-20T00:00:00.000Z" };
  const direct = [{ handle: "zebramaster", share: 1, roles: [{ role: "proof", item: ID, pr: sol().pr_url, agent: null, model: null }] }];
  for (const [outcome, note] of [["open", "a problem already solved here"], ["pending", "a formal statement already settled here"], ["step", "a reduction step already settled here"]]) {
    for (const shares of [direct, []]) {
      globalThis.__problem = outcome === "step" ? null : { title: "T", kind: "open" };
      set(shares, [sol()], outcome); globalThis.__profile = { value: { handle: "Second", solutions: [row] }, ok: true };
      const { signed, source } = await certificateFor(ID, "second"), c = signed.certificate;
      assert.equal(c.note, `another accepted proof of ${note}`);
      assert.equal(c.firstSolution, false);
      assert.equal(c.solvedAt, row.created_at);
      assert.equal(source, PR2);
      assert.deepEqual(c.solutionOfRecord, { handle: "zebramaster", solvedAt: sol().created_at, pr: sol().pr_url });
      assert.deepEqual([c.holder.handle, c.holder.roles[0].pr, c.contributors.length], ["Second", PR2, 1]);
    }
  }
  // the solver of record keeps the same certificate, and nobody's profile is read for it
  globalThis.__problem = { title: "T", kind: "open" };
  set(direct, [sol()], "open"); globalThis.__asked = 0;
  const first = (await certificateFor(ID, "zebramaster")).signed.certificate;
  assert.deepEqual([first.firstSolution, first.note, first.solutionOfRecord, globalThis.__asked], [true, undefined, undefined, 0]);
  // a problem nobody solved: no read either; a profile read in part: "try again", not a no
  set([], []); assert.equal(await certificateFor(ID, "second"), null); assert.equal(globalThis.__asked, 0);
  set(direct, [sol()], "open"); globalThis.__profile = { value: null, ok: false };
  await assert.rejects(certificateFor(ID, "second"), (e) => e instanceof CertificateUnavailable && e.credited === false);
  // the shares did not answer: a profile without the proof comes from the ledger alone, and is no "no" either
  globalThis.__profile = { value: { handle: "Second", solutions: [] }, ok: true }; set(null, [sol()], "open");
  await assert.rejects(certificateFor(ID, "second"), (e) => e instanceof CertificateUnavailable && e.credited === false);
  // recorded before the solution of record: not a later proof
  globalThis.__profile = { value: { handle: "Second", solutions: [{ ...row, created_at: "2020-01-01T00:00:00Z" }] }, ok: true }; set(direct, [sol()], "open");
  assert.equal(await certificateFor(ID, "second"), null);
  globalThis.__profile = undefined;
  assert.equal(await certificateFor(ID, "second"), null);
  globalThis.__problem = null;
});
