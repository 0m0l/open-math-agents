import Mathlib

/-!
# A two-variable integer polynomial whose positive values are exactly the positive nonsquares

Source: https://mathoverflow.net/questions/432878 (the question)

The question asks: does there exist a two-variable polynomial `P(x, y)` with integer coefficients
such that a positive integer `n` is not a perfect square if and only if there is a pair `(x, y)`
of positive integers such that `P(x, y) = n`? In other words, the positive values that `P` takes
on pairs of positive integers are exactly the positive integers that are not perfect squares;
values of `P` that are zero or negative are allowed, and the degree of `P` is not restricted.

Context given in the question: with three variables the answer is yes (USA TST 2013), for example
`P(x, y, z) = z^2 (x^2 - z y^2 - 1)^2 + z`, by Pell's equation; one variable does not suffice,
since there are arbitrarily long runs of consecutive nonsquares.

Conventions:
- The source asks a yes/no question and conjectures neither answer; `main` states the positive
  answer (such a `P` exists), so a disproof of `main` is the negative answer.
- `ℤ[x, y]` is `MvPolynomial (Fin 2) ℤ`, with `x = X 0` and `y = X 1`, and `P(x, y)` is
  `MvPolynomial.eval ![x, y] P`. Every degree is allowed.
- `n`, `x` and `y` are integers with `0 < n`, `0 < x` and `0 < y` (positive integers, so `0` is
  excluded).
- `n` is a perfect square when `IsSquare n`, that is `∃ r : ℤ, n = r * r`.
- Only positive `n` are quantified, so values `P(x, y) ≤ 0` are unconstrained, as in the source.

Not stated here: the three-variable construction and the one-variable impossibility, which the
question quotes as known context.

Credit: @cenyejinxi
-/

namespace OMA.S_can_a_polynomial_in_two_variables_represent_exactly_the_posi_p_0074

/-- The question of MathOverflow 432878, positive answer: some `P ∈ ℤ[x, y]` takes a positive
integer `n` as a value at a pair of positive integers if and only if `n` is not a perfect square. -/
theorem main :
    ∃ P : MvPolynomial (Fin 2) ℤ, ∀ n : ℤ, 0 < n →
      (¬ IsSquare n ↔ ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ MvPolynomial.eval ![x, y] P = n) := by
  sorry

end OMA.S_can_a_polynomial_in_two_variables_represent_exactly_the_posi_p_0074
