// The merged reduction file a step's page needs (lib/stepinfo.ts reductionFile): GitHub limits anonymous reads of a busy
// repository (429), so a file once read is used for six hours, and a day longer while GitHub refuses it.
// Run: node --experimental-strip-types --no-warnings --test tests/stepinfo-redfile.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

const STUBS = {
  "cloudflare:workers": "export const env = {}; export function waitUntil(p) { globalThis.__later.push(p.catch(() => {})); }",
  "server-only": "",
  "@/lib/auditstatic": "export const reductionHypotheses = () => [];",
  "@/lib/catalog": "export const getProblem = () => null;",
  "@/lib/db": "export const getSteps = async () => []; export const getStepsNear = getSteps;",
  "@/lib/points": "export const points = () => 0;",
  "@/lib/site": "export const REPO = 'o/r'; export const REPO_URL = 'https://github.com/o/r';",
  "@/lib/steps": "export const parseStep = () => null, reductionNamespace = () => '', reductionModule = () => '';",
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (specifier === "@/lib/edgecache") return next("./edgecache.ts", context);
    return next(specifier, context);
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { format: "module", source: STUBS[url.slice(5)], shortCircuit: true };
    return next(url, context);
  },
});

globalThis.__later = [];
let now = Date.parse("2026-12-22T12:00:00Z"), status = 200, reads = 0;
Date.now = () => now;
globalThis.fetch = async () => { reads++; return new Response(status === 200 ? "namespace X" : "no", { status }); };
const { reductionFile } = await import("../lib/stepinfo.ts");
const HOUR = 3600_000;

test("a file once read is not asked for again for six hours", async () => {
  assert.deepEqual(await reductionFile("p.R1"), { ok: true, src: "namespace X" });
  now += 5.9 * HOUR;
  assert.equal((await reductionFile("p.R1")).ok, true);
  assert.equal(reads, 1);
});

test("GitHub answers 429 after that: the copy still answers, for a day", async () => {
  status = 429;
  now += 1 * HOUR;
  assert.deepEqual(await reductionFile("p.R1"), { ok: true, src: "namespace X" });
  await Promise.all(globalThis.__later);
  assert.equal(reads, 2);
  now += 24 * HOUR;
  assert.deepEqual(await reductionFile("p.R1"), { ok: false, missing: false });
});

test("a 404 or a 429 is not kept", async () => {
  status = 404;
  assert.deepEqual(await reductionFile("q.R1"), { ok: false, missing: true });
  status = 429;
  assert.deepEqual(await reductionFile("q.R1"), { ok: false, missing: false });
  status = 200;
  assert.equal((await reductionFile("q.R1")).ok, true);
});
