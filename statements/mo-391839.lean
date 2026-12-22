import Mathlib

/-!
# Topological dimension, Hausdorff dimension, and Lipschitz mappings

Source: https://mathoverflow.net/questions/391839

Let `Ω ⊆ ℝⁿ` (`EuclideanSpace ℝ (Fin n)`) be an open set, `X` be a metric space, and
`f : Ω → X` be a surjective Lipschitz continuous map. Then the topological dimension of `X`
equals `n` if and only if the `n`-dimensional Hausdorff measure of `X` is strictly positive:
`dim X = n ↔ Hⁿ(X) > 0`.

Since `Ω ⊆ ℝⁿ` is separable and `f` is continuous and surjective, `X` is a separable metric
space, on which small inductive dimension (`smallInductiveDimension`), large inductive dimension,
and Lebesgue covering dimension all coincide. We formalize `dim X` via Mathlib's
`smallInductiveDimension X` and `Hⁿ(X)` via `MeasureTheory.Measure.hausdorffMeasure (n : ℝ)`.
-/

namespace OMA.S_mo_391839

universe u

theorem main :
    ∀ (n : ℕ) (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : Ω → X) (K : NNReal),
      IsOpen Ω → LipschitzWith K f → Function.Surjective f →
      (smallInductiveDimension X = (n : ℕ) ↔
        0 < MeasureTheory.Measure.hausdorffMeasure (n : ℝ) (Set.univ : Set X)) := by
  sorry

end OMA.S_mo_391839
