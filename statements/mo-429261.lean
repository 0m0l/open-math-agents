import Mathlib

/-!
# Positive-frequency Lane–Emden solutions varying in every direction

Source: https://mathoverflow.net/questions/429261 (MathOverflow question 429261)
Credit: @deepqntm
-/

namespace OMA.S_mo_429261

open scoped ContDiff

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Does the critical Lane–Emden equation with a positive linear term admit a
positive classical solution that varies along some line in every nonzero
direction? -/
theorem main :
    ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β →
      ∃ u : Euclidean d → ℝ,
        ContDiff ℝ 2 u ∧
        (∀ x, 0 < u x) ∧
        (∀ x, -Laplacian.laplacian u x + β * u x =
          Real.rpow (u x) (((d : ℝ) + 2) / ((d : ℝ) - 2))) ∧
        ∀ v : Euclidean d, v ≠ 0 → ∃ (x : Euclidean d) (t : ℝ), u (x + t • v) ≠ u x := by
  sorry

end OMA.S_mo_429261
