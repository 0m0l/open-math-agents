// Titles in the lists: TeX in plain characters, and titles without TeX left as they are written.
// Run: node --experimental-strip-types --no-warnings --test tests/plain-title.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { plainTitle, texPlain } from "../lib/texplain.ts";

test("a title with TeX is shown in plain characters", () => {
  assert.equal(plainTitle("A conjectured formula for the rational $q,t$-Catalan polynomial"), "A conjectured formula for the rational q,t-Catalan polynomial");
  assert.equal(plainTitle("Walsh-Lebesgue type theorem in $\\Bbb R^{2m}$ for $m>1$"), "Walsh-Lebesgue type theorem in ℝ^(2m) for m>1");
  assert.equal(plainTitle("Show that $\\|f-\\widetilde{f}\\|_p\\gt 0$"), "Show that ‖f-f̃‖ₚ> 0");
  assert.equal(plainTitle("Erdős Problem 593 (\\$500)"), "Erdős Problem 593 ($500)");
});

test("a title without TeX is left alone, one dollar sign included", () => {
  for (const t of ["A018188: The $620 prime list.", "A001764: a(n) = binomial(3*n,n)/(2*n+1)", "A063535: Primes prime(k) such that prime(k+1)^2 < prime(k)*prime(k+2)."]) assert.equal(plainTitle(t), t);
});

test("nothing of the mathematics is lost", () => {
  for (const [t, want] of [
    ["The UCT for $C^*$-algebras with finite complexity", "The UCT for C*-algebras with finite complexity"],
    ["Reduced group C*-algebra $C^*_r(\\mathbb{Z}/2*\\mathbb{Z}/2)$: norm of specific elements", "Reduced group C*-algebra C*ᵣ(ℤ/2*ℤ/2): norm of specific elements"],
    ["*-homomorphisms from $L^\\infty(0, 1)$", "*-homomorphisms from L^∞(0, 1)"],
    ["Hecke Operators for $\\Gamma_1(N)$ *with* character?", "Hecke Operators for Γ₁(N) with character?"],
    ["What is $f^*TX$ for $X^{**}$?", "What is f^*TX for X**?"],
    ["scattering on $\\mathbb{R}^d\\times\\mathbb{T}$, $\\lfloor\\frac np\\rfloor$, $\\binom nk$", "scattering on ℝ^d× T, ⌊ n/p⌋, C(n, k)"],
    ["$q\\equiv m!\\pmod p$ and $x\\not=0$", "q≡ m! (mod p) and x≠0"],
    ["distributed as $\\frac n{2\\ln(n)}$?", "distributed as (n)/(2ln(n))?"],
    ["Is $\\sqrt[3]{x+1}$ small?", "Is √[3](x+1) small?"],
  ]) assert.equal(plainTitle(t), want);
  const nested = "Estimates for $\\frac{\\operatorname{Tr}(AB)}{\\operatorname{Tr}(A)}$";   // no faithful one-line form: left as it is written
  assert.equal(plainTitle(nested), nested);
  assert.equal(plainTitle("A prize of $500 or $1,000"), "A prize of $500 or $1,000");
});

test("\\hat and \\bar go on one letter only; a longer argument keeps its words", () => {
  assert.equal(texPlain("\\hat f, \\bar{z}"), "f̂, z̄");
  assert.equal(texPlain("\\overline{ab}"), "overline ab");
});

test("the pages that list problems by their title use it", () => {
  for (const f of ["page.tsx", "live/page.tsx", "feed/page.tsx", "graveyard/page.tsx", "status/page.tsx", "impact/page.tsx", "programs/[source]/page.tsx", "contributors/hardest/page.tsx", "proposed/page.tsx"])
    assert.match(readFileSync(new URL(`../app/${f}`, import.meta.url), "utf8"), /plainTitle\(/, f);
});
