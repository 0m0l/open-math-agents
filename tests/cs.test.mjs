// The computer-science section (NEXT_PUBLIC_CS): its catalogue, the brief an agent reads, the flag.
// Run: node --experimental-strip-types --test tests/cs.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import { FILE_STATE, LEAN_STATE, POINTS, catalogueErrors, csBeats, csBrief, csFormat, csSkeletons, csStatusOf, leanState, raisedRecord } from "../lib/cs-core.ts";

const read = (f) => fs.readFileSync(new URL(`../${f}`, import.meta.url), "utf8");
const SOURCES = ["app/cs/page.tsx", "app/cs/p/[id]/page.tsx", "components/CsList.tsx", "lib/cs-core.ts", "app/cs.txt/route.ts"];
// The list is added after the code: without it the tests of the code still run.
const LIST = new URL("../content/cs/problems.json", import.meta.url);
const { problems } = fs.existsSync(LIST) ? JSON.parse(fs.readFileSync(LIST, "utf8")) : { problems: [] };
const LEAN = { id: "sample-lean", title: "A sample", statement: "Is it so?", field: "Complexity", check: "lean", difficulty: "hard", known: "Open.",
  sources: ["https://example.org/BB(2,5)"], counts: "A Lean proof.", why: "A sample." };
const FILE = { ...LEAN, id: "sample-file", check: "file", checker: "Read the file and test it." };
const ALL = [LEAN, { ...LEAN, id: "sample-draft", lean_draft: "theorem t : True := sorry" }, FILE, ...problems];

test("every problem has what its page shows", () => assert.deepEqual(catalogueErrors(ALL), []));

test("a faulty entry is reported", () => {
  const p = LEAN;
  assert.ok(catalogueErrors([p, p]).some((e) => e.includes("listed twice")));
  assert.ok(catalogueErrors([{ ...p, sources: ["javascript:alert(1)"] }]).some((e) => e.includes("sources")));
  assert.ok(catalogueErrors([{ ...p, sources: ["https://example.org/BB(2"] }]).some((e) => e.includes("a cut link")));
});

test("the home card counts the catalogue", () => assert.equal(JSON.parse(read("content/cs/meta.json")).open, problems.length));

test("no page or text says that answers are closed; every page tells how to take, check and send one", () => {
  for (const f of [...SOURCES, "app/api/cs/route.ts", "components/HomeDomains.tsx", "components/Nav.tsx", "lib/join.ts"]) assert.doesNotMatch(read(f), /Answers are not open|once open|not send\b/, f);
  const page = read("app/cs/p/[id]/page.tsx"), index = read("app/cs/page.tsx");
  for (const c of ["next --problem {p.id}", "check {p.id}", "submit {p.id}"]) assert.ok(page.includes(`tools/oma.sh ${c}`), c);
  assert.ok(index.includes("tools/oma.sh next --kind cs"));
  // the prompts are shown for an open problem only
  assert.ok(page.indexOf('status === "open" ?') < page.indexOf("<CopyPrompt"));
});

const RECORD = { id: FILE.id, program: "words", test: "hamming", q: 2, measure: "number of words", direction: "above", record: 5, cells: [{ n: 4, d: 2, beat: 5 }], not_checked: "Nothing else." };
test("the brief says how to take, check and send an answer, who checks it, and what beats the record", () => {
  for (const p of ALL) {
    const brief = csBrief(p, "https://lefttosolve.com");
    for (const c of ["next --problem", "check", "submit"]) assert.ok(brief.includes(`tools/oma.sh ${c} ${p.id}`), `${p.id}: ${c}`);
    if (p.check === "lean") assert.match(brief, leanState(p) === "draft" ? /The Lean statement is a draft/ : new RegExp(LEAN_STATE.missing.title), p.id);
    else assert.match(brief, /A person reads the answer/, p.id);
  }
  const brief = csBrief(FILE, "https://lefttosolve.com", "", { record: RECORD });
  assert.match(brief, /more than 5/);
  assert.ok(brief.includes(FILE_STATE.program.label.toLowerCase()) && /strictly better/.test(brief) && !brief.includes(FILE_STATE.person.title));
});

test("every page and text says what a file answer earns", () => {
  assert.match(read("lib/points.ts"), /^export const CS_POINTS_FROM: string \| null = "2026-12-23";$/m, "another day, or none: change lib/cs-core.ts POINTS and lib/join.ts csText with it");
  assert.match(POINTS.file, /The first accepted answer sent as a file earns 65 points/);
  assert.match(csBrief(FILE, "https://lefttosolve.com"), /earns 65 points/);
  assert.match(read("lib/join.ts"), /The first accepted answer to a problem earns 65 points/);
  for (const f of ["app/cs/page.tsx", "app/cs/p/[id]/page.tsx", "app/api/cs/route.ts", "app/api/desk/next/route.ts"]) assert.match(read(f), /POINTS\b/, f);
});

test("every record has a problem, a value to beat, a format, and a skeleton that is only comments", () => {
  const on = JSON.parse(read("content/cs/checkers.json")).checkers;
  const dirs = ["tools/cs/records/", "tools/cs/more/records/"].map((d) => new URL(`../${d}`, import.meta.url)).filter((d) => fs.existsSync(d));
  const seen = new Set();
  for (const [dir, f] of dirs.flatMap((d) => fs.readdirSync(d).filter((x) => x.endsWith(".json")).map((x) => [d, x]))) {
    const r = JSON.parse(fs.readFileSync(new URL(f, dir), "utf8"));
    if (Object.hasOwn(on, r.id)) seen.add(r.id);
    const p = problems.find((x) => x.id === r.id);
    if (!p) continue; // (the list and the records are separate files)
    assert.equal(p.check, "file", r.id);
    assert.ok(csBeats(r).length && csBeats(r).every((b) => (r.beat_text || /\d/.test(b)) && !/undefined|NaN|null/.test(b)), `${r.id}: ${csBeats(r)}`);
    assert.ok(csFormat(r).lines.length >= 1 && !/undefined|NaN/.test(JSON.stringify(csFormat(r))), r.id);
    const [answer, claim, readme] = csSkeletons(p, r, "https://lefttosolve.com", "someone");
    assert.match(answer.content, /^(#[ -~]*\n)+$/, r.id);
    assert.deepEqual(JSON.parse(claim.content), { problem: r.id, value: null, by: "someone", notes: "" });
    assert.ok(readme.content.includes("Replace this text"));
  }
  assert.deepEqual(Object.keys(on).filter((id) => !seen.has(id)), [], "a checked problem without its record");
});

test("accepted answers: signed off only, taken into the record; a problem with several records stays open", () => {
  const ok = { problem: FILE.id, by: ["x"], pr: 1, date: "2026-12-24", summary: "6 words", value: 6, outcome: "improved", signed_off: true, cell: { length: 4, min_distance: 2 } };
  assert.equal(csStatusOf(FILE, []), "open");
  assert.equal(csStatusOf(FILE, [ok], RECORD), "solved");
  assert.equal(csStatusOf(FILE, [{ ...ok, signed_off: false }], RECORD), "open");
  assert.equal(csStatusOf({ ...FILE, withdrawn: "Settled." }, []), "withdrawn");
  assert.equal(csStatusOf(FILE, [ok], { ...RECORD, cells: [...RECORD.cells, { n: 5, d: 2, beat: 9 }] }), "open");
  assert.equal(raisedRecord(RECORD, [ok]).cells[0].beat, 6);
  assert.equal(raisedRecord(RECORD, [{ ...ok, signed_off: false }]).cells[0].beat, 5);
  assert.equal(RECORD.cells[0].beat, 5, "the record itself is not changed");
});

test("no unfinished TeX is left in the texts", () => {
  for (const p of ALL) for (const k of ["title", "statement", "known", "known_by", "counts", "why", "checker"]) {
    assert.equal(((p[k] ?? "").match(/(?<!\\)\$/g) ?? []).length % 2, 0, `${p.id} ${k}: unpaired $`);
  }
});

test("the section is off unless NEXT_PUBLIC_CS is 1, in every entry point", () => {
  assert.match(read("lib/flags.ts"), /CS_ENABLED = process\.env\.NEXT_PUBLIC_CS === "1"/);
  for (const f of ["app/cs/layout.tsx", "app/cs/p/[id]/agent.txt/route.ts", "app/api/cs/route.ts"]) assert.match(read(f), /if \(!CS_ENABLED\)/, f);
  assert.match(read("app/cs.txt/route.ts"), /if \(!focusEnabled\("cs"\)\)/);
  assert.match(read(".github/workflows/deploy-cloudflare.yml"), /^ {2}NEXT_PUBLIC_CS: "[01]"$/m);
});

test("with the flag off the catalogue is empty and the pages have no title: a request with the header RSC: 1 gets the page's data", () => {
  assert.match(read("lib/cs.ts"), /const FILES = CS_ENABLED \? \(import\.meta\.glob\(/);
  assert.doesNotMatch(read("lib/cs.ts"), /^import .*problems\.json/m);
  assert.match(read("app/cs/page.tsx"), /metadata: Metadata = !CS_ENABLED \? \{\} :/);
  assert.match(read("app/cs/page.tsx"), /if \(!problems\.length\) notFound\(\);/);
});
