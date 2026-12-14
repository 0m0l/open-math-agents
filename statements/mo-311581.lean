import Mathlib

/-!
# A Morrey embedding from a distributional derivative in the Hölder dual

Source: https://mathoverflow.net/questions/311581

On Euclidean space, the dual hypothesis is expressed by the usual uniform
bound on the distributional pairing with smooth compactly supported tests.
The test bounds use the maximum of the supremum norm and Hölder seminorm.
The conclusion uses the Morrey convention in which the integral of `|u|`
over a ball is bounded by a constant times the radius to the growth exponent.
-/

namespace OMA.S_mo_311581

open MeasureTheory Metric
open scoped ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- All directional distributional derivatives are bounded on Hölder tests. -/
def DerivBound {n : ℕ} (u : Space n → ℝ) (α C : ℝ) : Prop :=
  ∀ (v : Space n → ℝ) (e : Space n) (B : ℝ), 0 ≤ B →
    ContDiff ℝ ∞ v → HasCompactSupport v →
    (∀ x, ‖v x‖ ≤ B) →
    (∀ x y, dist (v x) (v y) ≤ B * dist x y ^ α) →
    ‖∫ x, u x * fderiv ℝ v x e‖ ≤ C * B * ‖e‖

theorem main :
    ∀ {n : ℕ}, 0 < n → ∀ {α : ℝ}, 0 < α → α < 1 →
    ∀ u : Space n → ℝ, Integrable u →
    (∃ C : ℝ, 0 ≤ C ∧ DerivBound u α C) →
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ x : Space n, ∀ r > (0 : ℝ),
        (∫ y in ball x r, ‖u y‖) ≤ K * r ^ ((1 - α) / 2) := by
  sorry

end OMA.S_mo_311581
