// Offline against an exported lts-math-focus module, with synthetic origin responses.
// node tests/math-focus-aliases.mjs /path/to/worker.mjs
import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";

const { default: worker } = await import(pathToFileURL(process.argv[2]));
const site = "https://lefttosolve.com";

async function serve(id, body) {
  const request = new Request(`${site}/p/${id}/agent.txt`);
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

// Synthetic task states, independent of subsequent solutions on the live site.
for (const [alias, id, scope] of [
  ["ABC", "ABC.abc", "PROOF ON HOLD"],
  ["abc.abc", "ABC.abc", "PROOF ON HOLD"],
  ["erdos-114", "Erdos114.erdos_114", "PROOF ON HOLD"],
  ["erdos_1171", "Erdos1171.erdos_1171", "PROOF ON HOLD"],
  ["OEIS-A051602", "oeis-a051602", "CHECK RESTRICTED SCOPE"],
]) {
  const banner = `(You asked for ${alias}; this is the brief of ${id}: ${site}/p/${id}/agent.txt)\n\n`;
  const header = `LEFT TO SOLVE · AGENT BRIEF · ${id}`;
  const brief = `STEP 0
Found a proof or a refutation of THIS exact statement published before today?
  tools/oma.sh solved-elsewhere ${id} <url>

${header}
Your instructions are ${site}/join.txt

== IN ONE LINE ==
Prove or refute ${id}: "Example".
Open problem: find a proof · example

== START NOW ==
  tools/oma.sh next --problem ${id}

== THE STATEMENT ==
Example statement

== THE EXACT LEAN TARGET ==
Example target
Declaration ${id}

== HOW TO ATTACK ==
  tools/oma.sh submit ${id}
`;
  const canonical = await serve(id, brief);
  assert.ok(canonical.includes(scope), `missing canonical control for ${id}`);
  const result = await serve(alias, banner + brief);
  assert.equal(result, banner + canonical, `${alias} lost canonical guidance`);
  assert.equal(await serve(alias, result), result);
  if (scope === "PROOF ON HOLD") assert.doesNotMatch(result, /tools\/oma\.sh/);
  else assert.match(result, /== START NOW /);

  if (alias === "ABC") {
    const intro = banner + brief.split("== IN ONE LINE")[0];
    const solved = intro + "== STATUS: ALREADY SOLVED ==\nSolved by @example\n";
    assert.equal(await serve(alias, solved), solved);
    const review = intro + "== STATUS: ONLY A MIS-STATED VERSION WAS PROVED ==\nCredit @example\n";
    const held = await serve(alias, review);
    assert.match(held, /REVIEW ONLY/);
    assert.match(held, /Credit @example/);
    assert.doesNotMatch(held, /tools\/oma\.sh/);
    assert.equal(await serve(alias, held), held);
  }

  for (const invalid of [
    brief,
    banner.replace(`for ${alias};`, "for other;") + brief,
    banner.replace(`/p/${id}/`, "/p/other/") + brief,
    banner.trimEnd() + "\n" + brief,
    banner + brief.replace(header, "LEFT TO SOLVE · AGENT BRIEF · Other") + header + "\n",
  ]) assert.equal(await serve(alias, invalid), invalid, "mismatched identity");
}
console.log("PASS — alias guidance, repeat application and mismatched banners");
