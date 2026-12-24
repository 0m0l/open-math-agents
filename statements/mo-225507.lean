import Mathlib

/-!
# Bounds for Bessel functions

The first question at https://mathoverflow.net/questions/225507 asks for a polynomial bound in
the imaginary part of the order on the supremum over positive arguments of the normalized
K-Bessel function. Here `K` is the standard modified Bessel function of the second kind at
positive real arguments, defined by the integral in DLMF 10.32.9 (https://dlmf.nist.gov/10.32.E9).

For every nonempty strip, every proposed real polynomial is exceeded at a single positive
`y`, using exactly the factor √y and the arguments 2πy and 2π from the question. The witnesses
have nonzero denominator. The ratio becomes unbounded as the order approaches a zero of
the denominator along the imaginary axis. The comments discuss purely imaginary orders in
connection with the Ramanujan conjecture. For δ ≥ 1/2 the strip is empty.

This answers the polynomial-bound question. The separate question about general lower
bounds for nonreal orders is left open here. Existence of zeros in the imaginary order
at each fixed positive argument is classical, as described by Paris
(https://arxiv.org/abs/2204.09306), citing Bagirova and Khanmamedov.
-/

namespace OMA.S_mo_225507

open MeasureTheory Set

noncomputable def K (μ : ℂ) (x : ℝ) : ℂ :=
  ∫ t : ℝ in Ioi 0,
    (Real.exp (-x * Real.cosh t) : ℂ) * Complex.cosh (μ * (t : ℂ))

theorem main : ∀ δ : ℝ, 0 < δ → δ < 1 →
    ((∀ P : Polynomial ℝ, ∃ μ : ℂ, ∃ y : ℝ,
      -(1 / 2 : ℝ) + δ < μ.re ∧ μ.re < 1 / 2 - δ ∧
      0 < y ∧ K μ (2 * Real.pi) ≠ 0 ∧
      P.eval μ.im <
        Real.sqrt y * ‖K μ (2 * Real.pi * y)‖ / ‖K μ (2 * Real.pi)‖) ↔ δ < 1 / 2) := by
  sorry

end OMA.S_mo_225507
