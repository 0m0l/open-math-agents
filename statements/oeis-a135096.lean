import Mathlib

/-!
# A135096: Decimal expansion of certain constant L.
Source: https://oeis.org/A135096

The entry conjectures that every exponent in its interval [L,U] allows each natural
number n>2 to be written as floor(m^c)+p with m natural and p prime.
The conjecture is false. At c=4/3 and n=22, none of the admissible floors leaves
a prime difference. Cubing the inequalities for the floor reduces this to
comparisons of integer powers.

The displayed decimal prefixes imply L≤0.58 and 1.36≤U. The statement refutes
the conjecture uniformly for every such pair of endpoints, using the original
real power and the natural floor of its nonnegative value. It settles the stated
interval conjecture. The exact set of exponents admitting all representations
is a separate question. No answer was included with the supplied entry.
-/

namespace OMA.S_oeis_a135096

theorem main : ∀ L U : ℝ, L ≤ (58 / 100 : ℝ) → (136 / 100 : ℝ) ≤ U →
    ∃ c ∈ Set.Icc L U, ∃ n : ℕ, 2 < n ∧
      ¬ ∃ m p : ℕ, p.Prime ∧ n = ⌊(m : ℝ) ^ c⌋₊ + p := by
  sorry

end OMA.S_oeis_a135096
