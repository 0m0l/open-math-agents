import Mathlib

/-!
# Proving a variational problem has no solutions

Source: https://mathoverflow.net/questions/84406
Credit: @bufoproover

Minimize the integral from 0 to π/2 of
`sqrt(y(x)^2 + y'(x)^2) * (ln(sin(x) / (1 - cos(x))) + π/2) + (π/2) * y'(x) + 1`,
subject to `y(0) = 1`. The source reports a numerical minimizer with
`y(π/2) ≈ 0.03` and asks whether another minimizer can satisfy `y(π/2) = 0`.
The conjectured answer is no.

The source does not specify a regularity class. Here the admissible functions
are real-valued functions, represented on ℝ, that are continuously
differentiable on the closed interval [0, π/2] and satisfy `y(0) = 1`.
The derivative is the ordinary derivative in the interior. The integral is
with respect to Lebesgue measure, so endpoint values of the integrand do not
matter; its value at the logarithmic singularity at 0 is set to 0.
A minimizer must have integral no greater than that of every admissible
function, not just those satisfying `y(π/2) = 0`. The numerical report is
not a hypothesis.
-/

namespace OMA.S_mo_84406

open MeasureTheory

def admissible : Set (ℝ → ℝ) :=
  {y | ContDiffOn ℝ 1 y (Set.Icc 0 (Real.pi / 2)) ∧ y 0 = 1}

noncomputable def functional (y : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(Real.pi / 2),
    if x = 0 then 0
    else
      Real.sqrt ((y x) ^ 2 + (deriv y x) ^ 2) *
          (Real.log (Real.sin x / (1 - Real.cos x)) + Real.pi / 2) +
        (Real.pi / 2) * deriv y x + 1

def Claim : Prop :=
    ¬ ∃ y ∈ admissible, y (Real.pi / 2) = 0 ∧ IsMinOn functional admissible y


theorem main : Claim := by
  sorry

end OMA.S_mo_84406
