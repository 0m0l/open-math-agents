import Mathlib

/-! # The second coefficient of the Conway polynomial from Knot Floer homology
https://mathoverflow.net/questions/440755

`r (i,j)` is the rank in Maslov grading `i` and Alexander grading `j`.
The hypotheses are categorification by graded Euler characteristic and the
known second derivative identity for the Conway coefficient. The conclusion
computes twice the coefficient solely in terms of the bigraded ranks.
-/
namespace OMA.S_mo_440755

theorem main : ∀ (r : (ℤ × ℤ) →₀ ℕ) (Δ : ℝ → ℝ) (a₂ : ℤ),
    (∀ t ≠ 0, Δ t = ∑ p ∈ r.support, ((-1 : ℝ) ^ p.1 * r p) * t ^ p.2) →
    2 * (a₂ : ℝ) = deriv (deriv Δ) 1 →
    2 * (a₂ : ℝ) = ∑ p ∈ r.support, ((-1 : ℝ) ^ p.1 * r p) * p.2 * ((p.2 : ℝ) - 1) := by sorry

end OMA.S_mo_440755
