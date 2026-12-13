import Mathlib

/-!
# A parametric Erdős–Straus family (OEIS A213687)

Source: https://oeis.org/A213687
Formalization: AI-generated with Devin (model SWE-2.1 XHigh), submitted by @Ciphore.

OEIS A213687 lists values of `3 + 4*k + 7*t + 8*k*t` for nonnegative integers `k,t`. The entry gives
the following Erdős–Straus decomposition for every such value `p`:

`4/p = 1/(2*p*(1+k)) + 1/((1+k)*(2*t+1)) + 1/(2*(1+k)*(2*t+1)*p)`.

Formalized: the displayed parametric rational identity, including positivity of the integers and
denominators involved. NOT formalized: the complete Erdős–Straus conjecture, the ordering
`x < y < z`, or the sequence's connection with Pythagorean triples.
-/

namespace OMA.S_oeis_a213687

/-- The quadratic Erdős–Straus parameter family from A213687. -/
def esValue (k t : ℕ) : ℕ :=
  3 + 4 * k + 7 * t + 8 * k * t

/-- The parametric positive-integer Erdős–Straus decomposition displayed in A213687. -/
theorem main : ∀ k t : ℕ,
    0 < esValue k t ∧
    (4 / (esValue k t : ℚ)) =
      1 / (2 * (esValue k t : ℚ) * (1 + k : ℚ)) +
      1 / ((1 + k : ℚ) * (2 * t + 1 : ℚ)) +
      1 / (2 * (1 + k : ℚ) * (2 * t + 1 : ℚ) * (esValue k t : ℚ)) := by
  sorry

end OMA.S_oeis_a213687
