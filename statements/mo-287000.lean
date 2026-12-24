import Mathlib

namespace OMA.S_mo_287000

universe u

/--
Generalizations of Lüroth theorem, asked by user237522.
https://mathoverflow.net/questions/287000

The first displayed question asks whether every intermediate field of
transcendence degree `m` in the rational function field in `n` variables over
`k` is generated over `k` by `m` rational functions.

The opening sentence allows an arbitrary field, so `k` has no characteristic
or algebraic closure restriction. The sentence introducing the intermediate
field gives `n ≥ 2` and is read as allowing intermediate fields with inclusive
endpoints. The degree hypothesis in the first displayed question gives
`1 ≤ m ≤ n`, which excludes the base field. The ambient field is the fraction
field of polynomials in variables indexed by `Fin n`. The notation
`k(h₁, …, hₘ)` in that same question means the intermediate field obtained
by adjoining the range of the `Fin m`-indexed family of rational functions.

Not stated here: the separate questions about positive results when `m = 1`
or `m = n`, and when the generators can be chosen to be polynomials. This
statement is the general rational-function question.

Controls. Over the field with five elements, checked that `(x + y, y)` and
its inverse recover the two original coordinates at all 25 inputs. For the
real counterexample from `y² + z² = x³ - x`, exact rational arithmetic checked
the equality on opposite sign branches at `(5/4, 3/4, 3/8)` and
`(-4/5, 6/25, 12/25)`. This example concerns the allowed case `m = n = 2`.
-/
theorem main :
    ∀ (k : Type u) [Field k] (n m : ℕ), 2 ≤ n → 1 ≤ m → m ≤ n →
    ∀ (L : IntermediateField k (FractionRing (MvPolynomial (Fin n) k))),
    Algebra.trdeg k L = m →
    ∃ h : Fin m → FractionRing (MvPolynomial (Fin n) k),
      L = IntermediateField.adjoin k (Set.range h) := by
  sorry

end OMA.S_mo_287000
