import Mathlib

/-!
# Ordered iterated Fresnel integrals

Source: https://mathoverflow.net/questions/229290
Credit: @RGerhardt-Pressmind

The question asks for an evaluation for arbitrary nonzero real coefficients.
The author specifies Gaussian damping exp(-ηₖ xₖ²), followed by ηₖ → 0+
in the discussion. A universal evaluation requires this finite complex limit
to exist. The variables are integrated in descending order. For each strictly
positive damping vector absolute convergence identifies this chamber integral
with the nested integral in the question.
-/

namespace OMA.S_mo_229290

open Filter MeasureTheory
open scoped Topology BigOperators

noncomputable def damped {n : ℕ} (a b η : Fin n → ℝ) : ℂ :=
  ∫ x : Fin n → ℝ in {x | Antitone x},
    Complex.exp (∑ j, (Complex.I * (a j * (x j)^2 + b j * x j) -
       (η j * (x j)^2 : ℝ)))

theorem main : ∀ (n : ℕ), 0 < n → ∀ (a b : Fin n → ℝ),
    (∀ j, a j ≠ 0 ∧ b j ≠ 0) →
    ∃ L : ℂ, Tendsto (damped a b)
      (𝓝[{η : Fin n → ℝ | ∀ j, 0 < η j}] 0) (𝓝 L) := by
  sorry

end OMA.S_mo_229290
