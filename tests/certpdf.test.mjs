// The PDF certificate: what it says, its code, the file itself (lib/certsheet*.ts, lib/certpdf.ts, lib/qr.ts).
// Keys are made here and thrown away. Nothing is fetched.
// Run: node --experimental-transform-types --no-warnings --test tests/certpdf.test.mjs
import assert from "node:assert/strict";
import { generateKeyPairSync } from "node:crypto";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";
import { inflateSync } from "node:zlib";

const STUBS = {
  "server-only": "export {};",
  "@/lib/catalog": `export const KIND_LABEL = {}; export const META = { upstreamCommit: globalThis.__pin ?? "9097e2f90e66d2f6244209cb1c07f7120d17ec53" };
    export const getProblem = (id) => globalThis.__problems[id] ?? null; export const settledEntry = () => null;`,
  "@/lib/db": `export const getSolved = async () => globalThis.__solved, getSolvedNear = getSolved; export const getContributions = async () => globalThis.__contrib ?? [];
    export const getContributionsOrNull = async () => globalThis.__down ? null : globalThis.__contrib ?? [];
    export const getProfileRead = async (h) => ({ value: { handle: h, solutions: (globalThis.__later ?? []).filter((s) => s.handle.toLowerCase() === h.toLowerCase()) }, ok: !globalThis.__down });
    export const getSteps = async (p) => globalThis.__steps.filter((s) => s.parent === p);`,
  "@/lib/outcome": `export const outcomeOf = (k, id) => /\\.R\\d+\\.H\\d+$/.test(id) ? "step" : globalThis.__outcome; export const reviewOf = () => null; export const variantNote = () => null;
    export const outcomeText = (o) => ({ badge: "badge " + o, refuted: "refuted " + o, explain: "" });`,
  "@/lib/stepinfo": "export const rootProblem = (id) => globalThis.__problems[id.split('.R')[0]] ?? null;",
  "@/lib/submitenv": `export const submitStore = () => ({ mainSnapshot: async (paths) => { if (globalThis.__noindex) throw new Error("down");
    return { commit: "a".repeat(40), observedAt: globalThis.__seen, files: new Map(paths.filter((p) => !globalThis.__gone?.includes(p)).map((p) => [p, {}])) }; } });`,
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
    return url.startsWith("stub:") ? { format: "module", source: STUBS[url.slice(5)], shortCircuit: true } : next(url, context);
  },
});
process.env.CERT_SIGNING_KEY = generateKeyPairSync("ed25519").privateKey.export({ type: "pkcs8", format: "der" }).toString("base64");
const { readSheet, makeSheet, checkCode } = await import("../lib/certsheet.ts");
const { missingFile, parseCode, plainTitle } = await import("../lib/certsheet-core.ts");
const { certificatePdf, pathOps } = await import("../lib/certpdf.ts");
const { qrCode } = await import("../lib/qr.ts");

const PR = "https://github.com/lefttosolve2/open-math-agents/pull/7";
const reset = (over = {}) => Object.assign(globalThis, {
  __problems: { p1: { id: "p1", kind: "open", title: "Is $\\zeta(5)$ irrational?" } }, __outcome: "open", __down: false, __noindex: false, __gone: [], __contrib: [], __steps: [],
  __seen: new Date().toISOString(),
  __solved: [{ problem_id: "p1", handle: "Alice", agent: "a", model: "m", polarity: "proof", pr_url: PR, points: 5, contributors: null, created_at: "2026-12-01T10:00:00Z" }], ...over,
});
const sheetOf = async (id = "p1", h = "alice") => { const r = await readSheet(id, h); assert.equal(r.state, "ok"); return { input: r.input, sheet: await makeSheet(r.input), gone: r.gone }; };
const codeOf = (sheet) => parseCode(new URL(sheet.url).searchParams.get("v"));
const row = (s, label) => s.rows.find((r) => r.label === label);

test("a printed code matches the records it was made from, and nothing else", async () => {
  reset();
  const { input, sheet } = await sheetOf(), code = codeOf(sheet);
  assert.equal(sheet.handle, "Alice"); // the name the records have, however the address is written
  assert.deepEqual(await checkCode(input, code), { is: "current" });
  assert.deepEqual(await checkCode({ ...input, title: "Reworded" }, code), { is: "current" });
  for (const change of [{ handle: "mallory" }, { id: "p2" }, { sharePercent: 50 }, { result: "disproof" }, { source: PR + "1" }, { recorded: "2026-12-02T10:00:00Z" }])
    assert.deepEqual(await checkCode({ ...input, ...change }, code), { is: "unknown" }, JSON.stringify(change));
  assert.deepEqual(await checkCode(input, { ...code, issued: "2026-12-02" }), { is: "unknown" });
  assert.deepEqual(await checkCode(input, { ...code, seal: "0".repeat(16) }), { is: "unknown" });
});

test("nobody gets a sheet for a result they are not credited with; an unreachable database is not a no", async () => {
  reset();
  assert.equal((await readSheet("p1", "mallory")).state, "none");
  const other = [{ ...globalThis.__solved[0], problem_id: "p2" }];
  reset({ __solved: other });
  assert.equal((await readSheet("p1", "alice")).state, "none"); // withdrawn
  for (const trouble of [{ __down: true }, { __down: true, __solved: [] }, { __solved: [] }, { __solved: other, __contrib: [{ handle: "alice", share: 1, roles: [] }] }]) {
    reset(trouble);
    assert.equal((await readSheet("p1", "alice")).state, "unavailable", JSON.stringify(trouble));
  }
  reset({ __down: true });
  assert.equal((await readSheet("p1.R1", "alice")).state, "unavailable");
  reset({ __steps: [{ id: "p1.R1.H1", reduction: "p1.R1", parent: "p1", solved: false, refuted: false, reduction_by: "Alice", reduction_pr: PR, created_at: "2026-12-01T10:00:00Z" }] });
  assert.equal((await readSheet("p1.R1", "mallory")).state, "none");
  assert.equal((await readSheet("p1.R2", "alice")).state, "none");
});

test("a status that changed later is told, with what it was", async () => {
  reset({ __outcome: "pending" });
  const a = await sheetOf(), code = codeOf(a.sheet);
  assert.match(a.sheet.status, /still being verified/);
  assert.match(a.sheet.lead, /still being verified/);
  assert.equal(a.sheet.tone, "warn");
  for (const later of ["open", "misstated", "known"]) {
    reset({ __outcome: later });
    assert.deepEqual(await checkCode((await sheetOf()).input, code), { is: "changed", was: "badge pending", now: "badge " + later });
  }
});

test("a file gone from the repository is told, not one merged minutes ago nor when the index cannot be read", async () => {
  reset({ __gone: ["proofs/p1.lean"] });
  assert.deepEqual((await sheetOf()).gone, ["proofs/p1.lean"]);
  reset({ __gone: ["proofs/p1.lean"], __seen: "2026-12-01T12:00:00Z" });
  assert.deepEqual((await sheetOf()).gone, []);
  reset({ __noindex: true });
  const { sheet, gone } = await sheetOf();
  assert.deepEqual(gone, []);
  assert.equal(row(sheet, "File"), undefined);
});

test("a missing file is told as missing: no reason invented, the credit left alone", async () => {
  for (const outcome of ["open", "pending", "known", "misstated"]) {
    reset({ __outcome: outcome, __gone: ["proofs/p1.lean"] });
    const { input, sheet, gone } = await sheetOf(), note = missingFile(input, gone), said = `${note.head} ${note.text}`;
    assert.equal(note.tone, "warn");
    assert.equal(note.head, "The accepted file is not in the repository today");
    assert.match(note.text, /has no proofs\/p1\.lean\. It may have been moved, replaced or removed; this page cannot tell which\. The credit in the site's records is unchanged\. No PDF is made while the file is missing\./);
    assert.doesNotMatch(`${said} ${sheet.check}`, /withdr/i);
    assert.equal(note.text.includes(sheet.status), outcome === "known" || outcome === "misstated", outcome);
  }
  const { input } = await sheetOf();
  assert.match(missingFile(input, ["a", "b", "c", "d", "e"]).text, /has no a, no b, no c and 2 more\. They may/);
});

test("the pages say it the same way: no \"withdrawn\", and the ordinary certificate stays under the note", () => {
  const read = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8"), page = read("app/c/[id]/[handle]/page.tsx"), check = read("components/CertCheck.tsx");
  assert.doesNotMatch(page + check, /withdr/i);
  const note = page.indexOf("{missing && <CertNote"), card = page.indexOf('<article className="cert" lang="en">', note), json = page.indexOf('json + "&download=1"');
  assert.ok(note > 0 && card > note && json > card);
  assert.match(page, /&& !missing \? await makeSheet/); // (no sheet, so no PDF button)
  assert.match(page, /<CertPdf sheet=\{sheet\} \/> : !missing && <PrintButton \/>/); // (nor "Print or save as PDF")
});

test("a step and a reduction never read as the whole problem", async () => {
  const step = { reduction: "p1.R1", parent: "p1", reduction_by: "Alice", reduction_pr: PR, created_at: "2026-12-01T10:00:00Z" };
  reset({ __steps: [{ ...step, id: "p1.R1.H1", solved: true, refuted: false }, { ...step, id: "p1.R1.H2", solved: false, refuted: false }] });
  const red = await sheetOf("p1.R1");
  assert.match(red.sheet.lead, /a reduction, not a proof, of/);
  assert.match(red.sheet.accepted, /1 of 2 are proved/);
  assert.equal(red.sheet.tone, "plain");
  const code = codeOf(red.sheet);
  globalThis.__steps[1].solved = true;
  assert.equal((await checkCode((await sheetOf("p1.R1")).input, code)).is, "changed");
  reset(); globalThis.__solved[0].problem_id = "p1.R1.H2";
  const { sheet } = await sheetOf("p1.R1.H2");
  assert.match(sheet.lead, /one step of a reduction, not of the whole problem/);
  assert.equal(sheet.title, "Step H2 of p1.R1");
  assert.match(row(sheet, "Belongs to").text, /\(p1\)$/);
});

const STEP = { reduction: "p1.R1", parent: "p1", reduction_by: "Alice", reduction_pr: PR, created_at: "2026-12-01T10:00:00Z", refuted: false };
test("a reduction or a step says what the review says of the problem behind it", async () => {
  const say = { pending: /still being verified, so the problem does not count as solved/, misstated: /flagged: it does not say what the problem says/, known: /already in the literature: this is not the solution of an open problem/ };
  for (const [outcome, words] of Object.entries(say)) {
    reset({ __outcome: outcome, __steps: [{ ...STEP, id: "p1.R1.H1", solved: true }] });
    const red = (await sheetOf("p1.R1")).sheet;
    assert.match(red.status, /Every step of this one is proved/);
    assert.match(red.status, words, outcome);
    assert.equal(red.tone, outcome === "known" ? "plain" : "warn", outcome);
    globalThis.__solved[0].problem_id = "p1.R1.H1";
    const step = (await sheetOf("p1.R1.H1")).sheet;
    assert.match(step.status, words, `step, ${outcome}`);
    // the review of the problem changes later: the printed code tells
    for (const [id, printed] of [["p1.R1", red], ["p1.R1.H1", step]]) {
      globalThis.__outcome = "open";
      const check = await checkCode((await sheetOf(id)).input, codeOf(printed));
      assert.equal(check.is, "changed", `${id} ${outcome}`);
      assert.match(check.now, /statement of the problem confirmed/);
      assert.notEqual(check.was, check.now);
      globalThis.__outcome = outcome;
    }
  }
  reset({ __steps: [{ ...STEP, id: "p1.R1.H1", solved: true }] });
  assert.doesNotMatch((await sheetOf("p1.R1")).sheet.status, /verified|flagged|literature/);
});

const share = (handle, share, role, item) => ({ handle, share, roles: [{ role, item, pr: PR, agent: null, model: null }] });
test("a helper on a disproof: a refutation, and no reduction that nobody made", async () => {
  reset({ __contrib: [share("Alice", 0.8, "proof", "p1"), share("Bob", 0.2, "help", "p1")] });
  globalThis.__solved[0].polarity = "disproof";
  const { sheet } = await sheetOf("p1", "bob"), said = `${sheet.lead} ${sheet.accepted} ${sheet.status}`;
  assert.match(sheet.lead, /20% of the Lean-checked refutation/);
  assert.match(sheet.accepted, /A part of a complete Lean 4 refutation of the formal statement of this problem, made by several people\. .*lemmas that the merged refutation uses/);
  assert.doesNotMatch(said, /reduction/);
  assert.doesNotMatch(said, /\bproof of the formal/);
  assert.match((await sheetOf("p1", "alice")).sheet.lead, /80% of the Lean-checked refutation/); // (never the whole when it was shared)
  reset({ __contrib: [share("Alice", 0.8, "proof", "p1"), share("Bob", 0.2, "help", "p1")] });
  assert.match((await sheetOf("p1", "bob")).sheet.accepted, /Lean 4 proof .*lemmas that the merged proof uses/);
});

test("a shared proof carries the same status words in its headline as one person's", async () => {
  for (const [outcome, words] of Object.entries({ pending: /25% of the Lean-checked proof of the formal statement, still being verified, of$/, known: /25% of the Lean-checked proof of a result that was already known:$/, misstated: /25% .*of a mis-stated formal version of$/, open: /25% of the Lean-checked proof of the formal statement of$/ })) {
    reset({ __outcome: outcome, __contrib: [share("Alice", 0.25, "reduction", "p1.R1"), share("Bob", 0.75, "step", "p1.R1.H1")] });
    const { sheet } = await sheetOf();
    assert.match(sheet.lead, words);
    assert.match(sheet.accepted, /made by several people through a reduction into steps\. This person's part: the reduction p1\.R1\./);
  }
});

test("a disproof of a statement already settled does not read as if a known result were false", async () => {
  reset({ __outcome: "known" });
  globalThis.__solved[0].polarity = "disproof";
  const { lead } = (await sheetOf()).sheet;
  assert.match(lead, /a Lean-checked refutation of a statement whose answer was already known:$/);
  assert.doesNotMatch(lead, /refutation of a result/);
});

test("a server without the site's key writes SAMPLE", async () => { reset(); assert.equal((await sheetOf()).sheet.sample, true); });

test("codes: only well-formed ones, with a day that exists and is not to come", () => {
  const now = Date.parse("2026-12-24T12:00:00Z"), hex = "0123456789ABCDEF";
  assert.deepEqual(parseCode(`${hex.toLowerCase()}-20261224`, now), { seal: hex, issued: "2026-12-24" });
  for (const bad of [undefined, "", hex, `${hex}-20261225`, `${hex}-20260230`, `${hex}-2026122`, `${hex}x-20261224`, [`${hex}-20261224`]]) assert.equal(parseCode(bad, now), null);
});

test("a title is never made wrong: a formula that plain characters would break stays as typed", () => {
  assert.equal(plainTitle("Is $\\zeta(5)$ irrational?"), "Is ζ(5) irrational?");
  const hard = "Is $\\bigoplus_{i} R^i f_* \\cong 0$?";
  assert.equal(plainTitle(hard), hard);
});

// ---- the file ----
const font = (f) => new Uint8Array(readFileSync(new URL(`../app/fonts/cert/${f}.ttf`, import.meta.url)));
const fonts = { serif: font("serif"), sans: font("sans"), bold: font("sansbold"), math: font("math") };
function objects(pdf) {
  const s = Buffer.from(pdf).toString("latin1"), at = Number(/startxref\n(\d+)\n%%EOF\n$/.exec(s)[1]), n = Number(/^xref\n0 (\d+)\n/.exec(s.slice(at))[1]);
  const lines = s.slice(at).split("\n").slice(2, 2 + n);
  return lines.slice(1).map((l, i) => { const o = s.slice(Number(l.slice(0, 10))); assert.ok(o.startsWith(`${i + 1} 0 obj\n`), `xref ${i + 1}`); return o.slice(0, o.indexOf("\nendobj")); });
}
const inflate = (o) => inflateSync(Buffer.from(o.slice(o.indexOf("stream\n") + 7, o.lastIndexOf("\nendstream")), "latin1")).toString("latin1");

test("the file: one A4 page, every font embedded with its text, links, no script", async () => {
  reset();
  const { sheet } = await sheetOf();
  const pdf = await certificatePdf({ sheet: { ...sheet, title: "Erdős–Szemerédi, Đặng, ℤ ⊗ ∑ ≥" }, fonts }), all = objects(pdf), text = all.join("\n");
  assert.ok(pdf.length < 60_000, `${pdf.length} bytes`);
  assert.equal(all.filter((o) => /\/Type\/Page\//.test(o)).length, 1);
  assert.match(text, /MediaBox\[0 0 595\.28 841\.89\]/);
  const type0 = all.filter((o) => o.includes("/Subtype/Type0")).length;
  assert.ok(type0 >= 3);
  assert.equal(all.filter((o) => o.includes("/FontFile2")).length, type0);
  assert.doesNotMatch(text, /\/JavaScript|\/JS|\/Launch|\/OpenAction/);
  assert.ok(text.includes(`/URI(${sheet.url})`));
  const maps = all.filter((o) => o.includes("FlateDecode") && !o.includes("/Length1")).map(inflate).join("\n");
  for (const c of "őéĐặℤ⊗∑≥") assert.ok(maps.includes(`<${c.charCodeAt(0).toString(16).toUpperCase().padStart(4, "0")}>`), c);
});

test("a character no font has: a picture that keeps its text, or a question mark, never a crash", async () => {
  reset();
  const { sheet } = await sheetOf(), s = { ...sheet, title: "华罗庚" };
  const drawn = [];
  const pdf = await certificatePdf({ sheet: s, fonts, raster: (t) => { drawn.push(t); return { w: 8, h: 8, bits: new Uint8Array(8).fill(255), left: 0, top: 8, adv: 1, em: 8 }; } });
  assert.deepEqual([...new Set(drawn)], ["华", "罗", "庚"]);
  assert.ok(objects(pdf).some((o) => o.includes("/Subtype/Type3")));
  objects(await certificatePdf({ sheet: s, fonts }));
});

test("the longest things still fit on the page", async () => {
  reset();
  const { sheet } = await sheetOf();
  const id = "Namespace.a_very_long_name_".repeat(11).slice(0, 300), url = `https://lefttosolve.com/c/${id}/${"h".repeat(39)}?v=0123456789ABCDEF-20261224`;
  objects(await certificatePdf({ sheet: { ...sheet, id, url, handle: "h".repeat(39), title: "word ".repeat(80), rows: sheet.rows.map((r) => (r.label === "Problem" ? { ...r, text: id } : r)) }, fonts }));
});

test("text in a title stays text: brackets and operators do not reach the page's program", async () => {
  reset();
  const { sheet } = await sheetOf();
  const evil = ") Tj ET Q /JS (x) <script>\u202Eabc\u0000";
  const pdf = await certificatePdf({ sheet: { ...sheet, title: evil, rows: [{ label: "x", text: evil, href: "https://lefttosolve.com/a)(b\\" }] }, fonts }), all = objects(pdf);
  assert.ok(!all.join("").includes("/JS (x)"));
  assert.ok(all.join("").includes("/URI(https://lefttosolve.com/a\\)\\(b\\\\)"));
  assert.ok(!all.filter((o) => o.includes("FlateDecode") && !o.includes("/Length1")).map(inflate).join("").includes("202E"));
});

test("paths and QR codes", () => {
  assert.equal(pathOps("M0 0H10V5l-10 0z"), "0 0 m\n10 0 l\n10 5 l\n0 5 l\nh");
  assert.throws(() => pathOps("M0 0A1 1 0 0 0 5 5"));
  const q = qrCode("https://lefttosolve.com/c/p1/alice?v=0123456789ABCDEF-20261224");
  assert.equal((q.length - 17) % 4, 0);
  assert.ok(q.every((r) => r.length === q.length));
});

test("a later proof: its PDF names the solution of record, has a code of its own, and never reads as the first", async () => {
  const later = (over = {}) => ({ __later: [{ problem_id: "p1", handle: "Bob", polarity: "proof", pr_url: PR + "9", agent: "b", model: "m", points: 0, created_at: "2026-12-11T10:00:00Z" }], ...over });
  for (const [outcome, lead] of [["open", /another accepted proof of a problem already solved here:$/], ["pending", /already proved here, still being verified, of$/], ["misstated", /mis-stated/], ["known", /known result already proved in Lean here/], ["warmup", /warm-up/]]) {
    reset(later({ __outcome: outcome }));
    const { input, sheet, gone } = await sheetOf("p1", "bob");
    assert.deepEqual(gone, []);
    assert.match(sheet.lead, lead);
    assert.match(sheet.badge, /^Another accepted proof · /);
    assert.match(sheet.status, /^Not the first: the site credits the solution to @Alice, recorded on 1 December 2026\./);
    assert.doesNotMatch(JSON.stringify(sheet), /no earlier proof|What is new|Open problem solved|100%/);
    assert.match(row(sheet, "Credited to").text, /@Alice/);
    assert.equal(row(sheet, "Source").href, PR + "9");
    assert.deepEqual(await checkCode(input, codeOf(sheet)), { is: "current" });
    const { later: _, ...first } = input;
    assert.deepEqual(await checkCode(first, codeOf(sheet)), { is: "unknown" });
  }
  reset(later({ __outcome: "open" }));
  const { sheet } = await sheetOf("p1", "bob"), font = (f) => new Uint8Array(readFileSync(new URL(`../app/fonts/cert/${f}.ttf`, import.meta.url)));
  const pdf = Buffer.from(await certificatePdf({ sheet, fonts: { serif: font("serif"), sans: font("sans"), bold: font("sansbold"), math: font("math") } })).toString("latin1");
  assert.equal((pdf.match(/\/Type\s*\/Page\b(?!s)/g) ?? []).length, 1);
  reset(later()); assert.equal((await readSheet("p1", "carol")).state, "none");
  reset(later({ __down: true })); assert.equal((await readSheet("p1", "carol")).state, "unavailable");
});
