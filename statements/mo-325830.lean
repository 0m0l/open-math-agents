import Mathlib

/-!
# Gram matrix determinant in dimension 4 and E₈: the expansion identity for the cosine

Source: https://mathoverflow.net/questions/325830 (question body).
Credit: @yhay81

To expand the `4 × 4` Gram determinant with entries `-cos(αᵢ)`, the question body says to open
all brackets "using the identity" `cos(αᵢ) = (e^{αᵢ} + e^{-αᵢ}) / 2`. This file states that
identity as printed, for every real `α` (`Real.cos`, `Real.exp`). As printed it is the
hyperbolic cosine, so the identity is false for real `α`; the character in the body,
`χ(2eᵢ) = e^{2iαᵢ}`, suggests the complex exponentials `e^{± i αᵢ}` were meant.

Not stated here: the `E₈` root-sum formula for the determinant `G_T`, its invariance under
Regge symmetries, and the question asked (a Lie-algebraic explanation of the formula).
-/

namespace OMA.S_mo_325830

/-- The printed expansion identity `cos α = (e^α + e^{-α}) / 2` for every real `α`. -/
theorem main : ∀ α : ℝ, Real.cos α = (Real.exp α + Real.exp (-α)) / 2 := by
  sorry

end OMA.S_mo_325830
