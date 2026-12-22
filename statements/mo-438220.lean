import Mathlib

/-!
# Failure of a global gradient estimate with coefficients smooth in the open ball

Source: https://mathoverflow.net/questions/438220
Credit: @Cameron-Lyons

The question assumes a smooth elliptic symmetric matrix defined in the unit
ball. We use the open ball as written. If smoothness is required up to the
boundary the usual global regularity argument applies, a different hypothesis.

Here is a negative answer for every n ≥ 2 and n/2 < p < n. There are even
bounded uniformly elliptic symmetric coefficients smooth at every point of
the closed ball except one prescribed boundary point, a constant right hand
side f = −b, and a continuous solution zero pointwise on the sphere. The
solution is smooth inside, with both its value and its classical gradient
in L², hence it is in W¹˒². We require the distributional equation against
every compactly supported smooth test function in the ball. The left side
of the proposed estimate is infinite while both terms on the right are
finite. Matrices are written as linear maps, so the integrand below is
precisely the derivative of the test function applied to the flux A Du.

The motivating interior example is N. Meyers, An Lᵖ-estimate for the gradient
of solutions of second order elliptic divergence equations (1963), §5.
Here the coefficient singularity is on the boundary, with zero Dirichlet
data and constant forcing throughout the ball.
-/

namespace OMA.S_mo_438220

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ p : ℝ, (n:ℝ)/2 < p → p < n →
    ∀ e : Space n, ‖e‖ = 1 →
    ∃ (A : Space n → Space n →L[ℝ] Space n) (lower Λ b : ℝ)
      (u : Space n → ℝ) (G : Space n → Space n),
      0 < lower ∧ 0 < b ∧
      (∀ x ∈ closedBall (0 : Space n) 1, x ≠ -e →
        ContDiffAt ℝ ∞ u x ∧ ∀ v, ContDiffAt ℝ ∞ (fun y => A y v) x) ∧
      (∀ x ∈ ball (0 : Space n) 1, ∀ v w : Space n,
        ⟪A x v, w⟫ = ⟪v, A x w⟫ ∧
        lower * ‖v‖^2 ≤ ⟪v, A x v⟫ ∧ ⟪v, A x v⟫ ≤ Λ * ‖v‖^2) ∧
      ContinuousOn u (closedBall 0 1) ∧ (∀ x ∈ sphere (0 : Space n) 1, u x = 0) ∧
      (∀ x ∈ ball (0 : Space n) 1, HasGradientAt u (G x) x) ∧
      MemLp u 2 (volume.restrict (ball 0 1)) ∧
      MemLp G 2 (volume.restrict (ball 0 1)) ∧
      MemLp (fun _ : Space n => -b) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ∧
      (∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ ball 0 1 →
        (∫ x in ball (0 : Space n) 1, fderiv ℝ φ x (A x (G x))) =
          ∫ x in ball (0 : Space n) 1, b * φ x) ∧
      ¬ MemLp G (ENNReal.ofReal (n*p/((n:ℝ)-p))) (volume.restrict (ball 0 1)) := by
  sorry

end OMA.S_mo_438220
