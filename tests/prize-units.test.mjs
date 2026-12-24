// Run: node --test tests/prize-units.test.mjs (Node 22.15+)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";

const rows = [
  ["a", 1, "$10000"], ["b", 1, "$10,000"], ["c", 2, "£25"], ["d", 3, "$10"],
  ["e", 4, "£50"], ["c.variants.i", 2, "£25"], ["f", 5, "€50"], ["g", 6, "$5 withdrawn"],
  ["h", 7, "$1.50"], ["i", 8, "about $500"], ["j", 9, "$1,2"], ["k", 10, "$0"],
].map(([id, n, prize]) => [id, id, 0, 0, 0, 1, 1, 0, 0, prize, n, id]);

const stubs = {
  "server-only": "",
  "@/lib/texplain": "export const texPlain = s => s, plainTitle = s => s",
  // data/gen/cards.txt as scripts/build_data.mjs writes it: head, ids, titles, the 7 numbers of every row, tails by index
  "@/data/gen/cards.txt": `export default ${JSON.stringify([
    {fieldLists: [[]], meta: {}, sources: ["test"], kinds: ["open"]}, rows.map(r => r[0]), rows.map(r => r[1]),
    rows.flatMap(r => r.slice(2, 9)), Object.fromEntries(rows.map((r, i) => [i, r.slice(9)])),
  ].map(v => JSON.stringify(v)).join("\n"))}`,
  "@/data/gen/variant_states.json": "export default {}",
  "@/data/placeholders.json": "export default {}",
  "@/data/status_overrides.json": "export default {entries:[{id: 'h', status: 'open', summary: 'Editorial.', sources: ['https://example.invalid/proof', 'https://example.invalid/note']}]}",
  "@/content/prizes.json": "export default {prizes:{}}",
  "@/lib/outcome": "export const outcomeOf = () => 'open'",
  "@/lib/levelcore": "export const levels = a => a.map(() => 1)",
  "@/data/settled_elsewhere/not_handed_out/list.json": "const e = {kind: 'settled', sources: ['https://example.invalid/proof']}; export default {entries: {a: e, h: e}}",
  "@/lib/d1": "export const catalogSearch = null, problemDetail = async () => ({}), problemDetails = null, excerpts = null",
};
registerHooks({
  resolve(s, context, next) {
    if (s === "@/lib/handoutstop") return next(new URL("../lib/handoutstop.ts", import.meta.url).href, context);   // the real one
    return Object.hasOwn(stubs, s) ? {url: "data:text/javascript," + encodeURIComponent(stubs[s]), shortCircuit: true} : next(s, context);
  },
});
const { prizeOf, prizeBoard, erdosSummary, getFull, getProblem } = await import("../lib/catalog.ts");
const { list, erdosCount, erdosTotal } = prizeBoard();

test("summary parsing cannot remove listed prizes or change their labels", () => {
  assert.deepEqual(list.map(p => p.id).sort(), ["a", "b", "c", "d", "e", "g", "h", "i", "j"]);
  assert.equal(erdosCount, 8);
  assert.equal(erdosTotal, "");
  for (const id of ["g", "h", "i", "j"]) {
    const row = list.find(p => p.id === id);
    assert.equal(prizeOf(row).label, rows.find(r => r[0] === id)[9]);
    assert.equal(erdosSummary([list[0], row]).erdosTotal, "");
  }
});

test("each award counts once, with separate totals for the supplied open rows", () => {
  const valid = list.filter(p => p.erdos <= 4);
  assert.deepEqual(erdosSummary(valid), { erdosCount: 4, erdosTotal: "$10,010 and £75" });
  assert.equal(erdosSummary(valid.filter(p => p.id !== "c")).erdosTotal, "$10,010 and £50");
  assert.equal(erdosSummary(valid.filter(p => p.id === "c")).erdosTotal, "£25");
  assert.equal(erdosSummary([]).erdosTotal, "");
});

test("conflicting duplicate labels and unsafe sums suppress the entire total", () => {
  const p = list[0];
  for (const prize of ["£10,000", "$30", "$9007199254740992"])
    assert.equal(erdosSummary([p, { ...p, prize }]).erdosTotal, "");
  assert.equal(erdosSummary([p, { ...p, erdos: 2, prize: "$9007199254740991" }]).erdosTotal, "");
});

test("both headlines conditionally show totals without a shared maximum", () => {
  for (const path of ["app/page.tsx", "app/prizes/page.tsx"]) {
    const text = readFileSync(new URL("../" + path, import.meta.url), "utf8");
    assert.doesNotMatch(text, /erdosMax|Erdős prizes.*up to/);
    assert.match(text, /erdosTotal (&&|\?)/);
  }
});

test("a problem no longer handed out keeps its kind and place in the catalogue; its page and brief say why", async () => {
  const [a, b, h] = [await getFull("a"), await getFull("b"), await getFull("h")];
  const why = "Settled elsewhere, see the source. Pull requests already open are still checked.";
  assert.deepEqual(a.note, { summary: why, sources: ["https://example.invalid/proof"] });
  // an editorial note does not hide it: the reason first, then the note, each source once
  assert.deepEqual(h.note, { summary: `${why} Editorial.`, sources: ["https://example.invalid/proof", "https://example.invalid/note"] });
  assert.equal(b.note, undefined);
  assert.equal(a.kind, "open");
  assert.equal(getProblem("a").kind, "open");
});
