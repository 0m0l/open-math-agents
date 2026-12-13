import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Totally rational hypergeometric evaluations

Source: https://mathoverflow.net/questions/383141, question body (the "easy examples" excluded
from the challenge): `F(a,2;c;(c-2)/(a-1)) = (a-1)(c-1)/(a-c+1)`.
Credit: @yhay81

Conventions: `F(a,b;c;z) = ₂F₁(a,b;c;z) = ∑ (a)_n (b)_n / ((c)_n n!) z^n` is the Gauss
hypergeometric function. It is matched to Mathlib's `ordinaryHypergeometric a b c z`, the sum of
this power series, whose Pochhammer symbols are `(ascPochhammer ℝ n).eval`. The identity is
stated for real `a`, `c` (so in particular for the rational values of the question) in the
disc of convergence `|z| < 1`, with `c` not a nonpositive integer (so that the series is
defined), `a ≠ 1` and `a - c + 1 ≠ 0` (so that both sides are defined).

Not stated here: the analytic continuation outside the unit disc, the genus-0 algebraic
examples, and the question's actual challenge (non-trivial rational values of `F` at rational
parameters), which the question leaves open.
-/

namespace OMA.S_mo_383141

/-- For real `a`, `c` with `c ∉ {0, -1, -2, ...}`, `a ≠ 1`, `a - c + 1 ≠ 0`, and
`z = (c - 2)/(a - 1)` in the unit disc, `₂F₁(a, 2; c; z) = (a - 1)(c - 1)/(a - c + 1)`. -/
theorem main :
    ∀ a c : ℝ, (∀ k : ℕ, c ≠ -(k : ℝ)) → a ≠ 1 → a - c + 1 ≠ 0 → |(c - 2) / (a - 1)| < 1 →
      ordinaryHypergeometric a 2 c ((c - 2) / (a - 1)) = (a - 1) * (c - 1) / (a - c + 1) := by
  sorry

end OMA.S_mo_383141
