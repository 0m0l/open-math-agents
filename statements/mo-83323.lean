import Mathlib

/-!
# MathOverflow 83323: How to deal with the vector norm item as a denominator in this expectation?

Source: https://mathoverflow.net/questions/83323
Credit: @YevhenDiachenko0

For a standard d-dimensional Gaussian vector X ~ N(0, I_d) and real symmetric d x d matrices
A, B, the question asks for the expectation E[(XᵀAX)(XᵀBX) / ‖X‖²]. We state the closed form
(tr A · tr B + 2 tr(AB)) / (d + 2).
Conventions: X ~ N(0, I_d) is the product measure of d independent standard real Gaussians on
`Fin d → ℝ`; XᵀAX is `x ⬝ᵥ A *ᵥ x` and ‖X‖² = XᵀX is `x ⬝ᵥ x`. At x = 0 (a null set) the
quotient is 0 by Lean's division convention. The case d = 0 is included (both sides are 0).
-/

namespace OMA.S_mo_83323

open MeasureTheory ProbabilityTheory Matrix

theorem main : ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ), A.IsSymm → B.IsSymm →
    ∫ x, (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) / (x ⬝ᵥ x)
        ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1)
      = (A.trace * B.trace + 2 * (A * B).trace) / ((d : ℝ) + 2) := by
  sorry

end OMA.S_mo_83323
