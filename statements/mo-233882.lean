import Mathlib

/-!
# Distance to the level sets of an almost linear function

Source: https://mathoverflow.net/questions/233882
Credit: @MattGaiser
Problem posed by Thomas Richard.

The function is smooth on the open ball of radius two. Gradient and Hessian
norms use the standard orthonormal basis and Hilbert-Schmidt convention. The
source uses an undefined R for the level-set ball; we use radius two, its
stated domain. Integrability makes the finite integral hypotheses explicit,
avoiding the convention that the Bochner integral of a nonintegrable function
is zero. Arbitrary ambient functions represent every smooth function on the
open ball, and derivatives are local there. The measure is product Lebesgue.
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_233882

noncomputable def gradSq (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2

noncomputable def hessSq (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    (iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ^ 2

theorem main : ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) u (Metric.ball 0 2) →
      IntegrableOn (fun x => |gradSq n u x - 1|) (Metric.ball 0 2) →
      IntegrableOn (hessSq n u) (Metric.ball 0 2) →
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2, |gradSq n u x - 1|) ≤ η →
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2, hessSq n u x) ≤ η →
      volume {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ Metric.ball 0 1 ∧ p.2 ∈ Metric.ball 0 1 ∧
        abs (abs (u p.2 - u p.1) - Metric.infDist p.2 {z | z ∈ Metric.ball 0 2 ∧ u z = u p.1}) > ε} < ENNReal.ofReal ε := by
  sorry

end OMA.S_mo_233882
