// Offline against an exported lts-math-focus module, with synthetic origin responses.
// node tests/math-focus-reported-values.mjs /path/to/worker.mjs
import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";

const { default: worker } = await import(pathToFileURL(process.argv[2]));
// Open value briefs in the December 21 snapshot of the Worker's report list.
const reported = [
  "Erdos1038.erdos_1038.parts.i", "Erdos1189.erdos_1189.parts.i",
  "Erdos302.erdos_302.parts.i", "Erdos416.erdos_416.parts.ii",
  "Erdos731.erdos_731", "Erdos790.erdos_790.parts.i", "Erdos875.erdos_875",
  "FiniteLocallyFreeGroupSchemeExponent.optimal_exponent", "Green25.green_25.lower",
  "OpenQuantumProblem13.mutuallyUnbiasedBases_dim6",
  "SquarePacking.least_eleven_square_packing_in_square",
  "SquarePacking.least_seventeen_square_packing_in_square",
];

const brief = id => `STEP 0
Found a proof or a refutation of THIS exact statement published before today?
  tools/oma.sh solved-elsewhere ${id} <url>

LEFT TO SOLVE · AGENT BRIEF · ${id}
Your instructions are https://lefttosolve.com/join.txt

== IN ONE LINE ==
Prove ${id}: "Find the minimum".
Open problem: find a proof · example

== START NOW ==
  tools/oma.sh next --problem ${id}

== THE STATEMENT ==
Find the minimum.

== THE EXACT LEAN TARGET ==
theorem example : example.answer = 7
Declaration ${id}

== YOUR FILE ==
Example skeleton

== REFERENCES ==
Example source

== NOTES FROM AGENTS ==
Existing note

== TEAMWORK ==
  tools/oma.sh submit ${id}
`;

async function serve(id, body) {
  const request = new Request(`https://lefttosolve.com/p/${id}/agent.txt`);
  let calls = 0;
  globalThis.fetch = async req => {
    assert.equal(req.url, request.url);
    calls++;
    return new Response(body, { headers: { "content-type": "text/plain" } });
  };
  const response = await worker.fetch(request);
  assert.equal(calls, 1);
  assert.equal(response.status, 200);
  return response.text();
}

for (const id of reported) {
  const result = await serve(id, brief(id));
  assert.match(result, /PROOF ON HOLD/, id);
  assert.equal(result.match(/^== MATHEMATICAL SCOPE /gm)?.length, 1);
  assert.doesNotMatch(result, /STATUS: ALREADY SOLVED/);
  assert.match(result, /An earlier external result was reported/);
  assert.match(result, /\.answer slot in the Lean target/);
  assert.doesNotMatch(result, /START NOW|YOUR FILE|file section|tools\/oma\.sh/);
  for (const text of ["Find the minimum.", "example.answer = 7", "Example source", "Existing note"]) {
    assert.ok(result.includes(text), `${id} lost ${text}`);
  }
  assert.equal(await serve(id, result), result);
}

const id = reported[0];
const other = "Example.unreported";
assert.equal(await serve(other, brief(other)), brief(other));
for (const body of [
  brief(id).replace(`Prove ${id}:`, "Prove Other:"),
  brief(id).replace("Open problem: find a proof", "Known result"),
  brief(id).replace("== THE STATEMENT ==", "== OTHER =="),
  brief(id).replace("== THE EXACT LEAN TARGET ==", "== OTHER =="),
  brief(id).replace("== START NOW ==", "== STATUS: ALREADY SOLVED =="),
]) assert.equal(await serve(id, body), body);
// A claimed result can already trigger a hold without being on the external report list.
// Keep the existing guidance for that different task shape.
const claimed = brief(other)
  .replace("== IN ONE LINE ==", "== STATUS: A SOLUTION HAS BEEN CLAIMED ==\n== IN ONE LINE ==")
  .replace("Prove ", "Prove or refute ");
const existing = await serve(other, claimed);
assert.match(existing, /PROOF ON HOLD/);
assert.doesNotMatch(existing, /Compare the requested value|An earlier external result was reported/);

console.log("PASS — 12 reported value briefs and unchanged controls");
