import Mathlib
/-! # Size of an average ε-net on the unit sphere
Source: https://mathoverflow.net/questions/392982

A cap-probability lower bound, valid for any probability distribution on the sphere.
For uniform measure the cap bound `p` can be the mass of any one radius-`r` cap.
-/
namespace OMA.S_mo_392982
open MeasureTheory
noncomputable def distortion {d : ℕ}
    (S : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (hS : S.Nonempty)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  (S.image (fun y => dist x y ^ 2)).min' (hS.image _)
theorem main : ∀ (d : ℕ)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsProbabilityMeasure μ]
    (S : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hS : S.Nonempty) (ε r p : ℝ),
    0 < ε → 0 < r → ε < r ^ 2 → 0 < p →
    Integrable (distortion S hS) μ →
    (∫ x, distortion S hS x ∂μ) ≤ ε →
    (∀ y ∈ S, μ.real {x | dist x y ≤ r} ≤ p) →
    (1 - ε / r ^ 2) / p ≤ (S.card : ℝ) := by sorry
end OMA.S_mo_392982
