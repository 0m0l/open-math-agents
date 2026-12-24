// Titles in plain characters keep the signs that are part of the mathematics: *, { } and exponents of several figures.
// Run: node --experimental-strip-types --no-warnings --test tests/title-signs.test.mjs
import assert from "node:assert/strict";
import test from "node:test";
import { texPlain } from "../lib/texplain.ts";

test("a product, a set and a long exponent are not cut", () => {
  assert.equal(texPlain("Numbers of the form 3*2^y"), "Numbers of the form 3*2^y");
  assert.equal(texPlain("2^15 - 1"), "2¹⁵ - 1");
  assert.equal(texPlain("Words over {0,1,2}"), "Words over {0,1,2}");
  assert.equal(texPlain("a(n) = 2*a(n-1) + 3*a(n-2)"), "a(n) = 2*a(n-1) + 3*a(n-2)");
});

test("a power of a power is not a product of exponents, and an ellipsis keeps its space", () => {
  assert.equal(texPlain("t=x^2^k"), "t=x^2ᵏ");
  assert.equal(texPlain("a(n-5) - ... - a(n-p)"), "a(n-5) - ... - a(n-p)");
});

test("C*-algebras keep their star, written with TeX or without", () => {
  for (const t of ["C*-algebras", "$C^*$-algebras"]) assert.equal(texPlain(t), "C*-algebras", t);
});

test("emphasis is still taken off", () => {
  assert.equal(texPlain("a *very* hard **open** problem, with `x` and ``y''"), "a very hard open problem, with x and “y''");
  assert.equal(texPlain("Obverse convolution (1)**A000984"), "Obverse convolution (1)**A000984");
});

test("a power of a power is told from two powers side by side", () => {
  assert.equal(texPlain("x^2^k"), "x^2ᵏ");
  assert.equal(texPlain("2^10^6"), "2^10⁶");
  assert.equal(texPlain("$x^2y^2$"), "x²y²");
});
