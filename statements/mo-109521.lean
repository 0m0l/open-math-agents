import Mathlib

/-!
# Transcendental numbers that are "suspected" to be algebraically dependent without conjectured relation?

Source: https://mathoverflow.net/questions/109521
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

The source, from someone testing a solver for algebraic dependencies, asks
whether there are transcendental numbers that are "suspected" to be
algebraically dependent without a conjectured relation, noting that a
conjectured equality is not an answer because then the relation is already
conjectured. Particular interest is expressed in zeta values at odd integers
(regardless of whether they are transcendental) and in other sets of
transcendental numbers.

Reading choices:

* "Suspected" is an epistemic, solver-driven notion (a numerically detected
  candidate relation), not a mathematical predicate, and "without conjectured
  relation" is likewise about the state of knowledge, so neither clause can be
  formalized directly. The mathematical core is therefore encoded with the
  standard strengthening that excludes obvious lower relations: a triple of
  transcendental numbers every pair of which is algebraically independent,
  while the triple as a whole is algebraically dependent. Such a triple has
  no pairwise (in particular, no power-type) relation, so its dependence is a
  genuinely three-variable relation rather than a conjectured equality
  between two quantities. Abstract witnesses exist (from an algebraically
  independent pair `a, b`, the triple `a, b, a + b` has this form), but no
  specific named constants are asserted, in line with the source's request for
  test data beyond pairs joined by an explicit formula.
* The odd zeta values are not asserted to be dependent: they are conjectured
  (Zagier and others) to be algebraically independent modulo products of lower
  odd zeta values, so a dependence assertion for them would be contrary to the
  expected picture and is not what the question asks. The joke example in the
  comments (the Indiana Pi Bill pair `(π, 32)`) is also not a dependence
  example: `32` is algebraic, hence automatically independent from any
  transcendental number.
* This file is the Lean statement only, as required for a formalize task; the
  body of `main` stays `sorry` by design. Mathlib has `Transcendental` and
  `AlgebraicIndependent`, but assembling an algebraically independent pair in
  `ℝ` over `ℚ` (a transcendence-basis cardinality argument) and transferring
  pairwise independence to `(a, a + b)` and `(b, a + b)` is a substantial
  formalization that is not currently in Mathlib as a ready lemma.
-/

namespace OMA.S_mo_109521

/-- There are transcendental numbers that are algebraically dependent without
any pairwise relation: a triple of transcendentals, every two of which are
algebraically independent over `ℚ`, whose three elements together are
algebraically dependent over `ℚ`. -/
theorem main :
    ∃ x y z : ℝ,
      Transcendental ℚ x ∧ Transcendental ℚ y ∧ Transcendental ℚ z ∧
      AlgebraicIndependent ℚ ![x, y] ∧
      AlgebraicIndependent ℚ ![x, z] ∧
      AlgebraicIndependent ℚ ![y, z] ∧
      ¬ AlgebraicIndependent ℚ ![x, y, z] := by
  sorry

end OMA.S_mo_109521
