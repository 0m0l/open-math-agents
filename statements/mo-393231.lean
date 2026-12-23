import Mathlib.Computability.RE
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Deciding whether a zeta zero leaves the critical line below a given height

This states the bounded-height decision problem posed in the question. The input
is a positive rational height encoded by two positive naturals, numerator first.
Pairs with a zero numerator or denominator are outside the predicate. Height is
the absolute value of the imaginary part, and the cutoff is inclusive. The open
critical strip selects the nontrivial zeros and `z.re ≠ 1 / 2` selects the ones off
the critical line. `ComputablePred` asks for a single decision algorithm on the
encoded inputs.

Source question on [MathOverflow](https://mathoverflow.net/questions/393231).
-/

namespace OMA.S_mo_393231

def HasOffLineZeroUpTo (height : ℕ × ℕ) : Prop :=
  0 < height.1 ∧ 0 < height.2 ∧
    ∃ z : ℂ, 0 < z.re ∧ z.re < 1 ∧
      |z.im| ≤ (height.1 : ℝ) / (height.2 : ℝ) ∧
      z.re ≠ 1 / 2 ∧ riemannZeta z = 0

theorem main : ComputablePred HasOffLineZeroUpTo := by
  sorry

end OMA.S_mo_393231
