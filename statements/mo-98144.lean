import Mathlib

/-!
# Simultaneous reflected zeros of shifted Hurwitz zeta functions

Source: https://mathoverflow.net/questions/98144
Credit: @qpavyros

For 0 < re s < 1 we use the continuation obtained by subtracting the
unshifted Dirichlet series term by term. The difference is absolutely
summable since its terms are O((n+1)^(-re s - 1)) for fixed s and b.
The shift 1 + i b ranges over both signs of 1 ± i/a as b ranges over
the nonzero reals. The limiting shift b = 0 is excluded from the premise.
-/

namespace OMA.S_mo_98144

noncomputable def shiftedZeta (s : ℂ) (b : ℝ) : ℂ :=
  riemannZeta s + ∑' n : ℕ,
    (((n : ℂ) + 1 + Complex.I * (b : ℂ)) ^ (-s) -
      ((n : ℂ) + 1) ^ (-s))

theorem main :
    (∀ b : ℝ, b ≠ 0 → ∀ s : ℂ, 0 < s.re → s.re < 1 → s.re ≠ 1 / 2 →
      shiftedZeta s b = 0 → shiftedZeta (1 - s) b ≠ 0) →
    RiemannHypothesis := by
  sorry

end OMA.S_mo_98144
