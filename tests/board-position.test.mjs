import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { computeBadges } from "../lib/badges.ts";

const read = (file) => readFileSync(new URL("../" + file, import.meta.url), "utf8");

test("a tied points badge and a distinct board position can coexist", () => {
  const scores = [8, 4, 4];
  const board = scores.map((points, i) => ({ handle: String(i), points, solved: 0, disproofs: 0 }));
  const badge = computeBadges({
    handle: "2", board, records: [], solutions: [], events: [], info: () => null,
  }).find(b => b.id === "points");
  assert.equal(badge.rank, 2);
  assert.equal(badge.sub, "#2 of 3");
  assert.equal(badge.why, "Points rank #2 of 3 shown: 4 points. Equal scores share a rank.");
  const profile = read("components/ProfileView.tsx");
  assert.match(profile, /Board position #\$\{rankIdx \+ 1\}/);
  assert.match(profile, /Board position · /);
  assert.match(profile, /ties listed separately/);
  assert.match(profile, /outside this view/);
});
