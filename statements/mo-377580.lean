import Mathlib

/-!
# Preiss' theorem on Riemannian manifolds

Source: https://mathoverflow.net/questions/377580/preiss-theorem-on-riemannian-manifolds
Author: Raziel (CC BY-SA 4.0)

Question: Does an analogue of Preiss' theorem on rectifiability hold for Riemannian manifolds?
Let `M` be a smooth connected Riemannian manifold (whose metric distance equals `riemannianEDist`),
and let `E ⊂ M` be a Borel set with `0 < ℋ^k(E) < ∞` for some `k > 0`. Suppose that for `ℋ^k`-almost
every `x ∈ E`, the `k`-dimensional density limit
  `lim_{r → 0⁺} ℋ^k(E ∩ B(x, r)) / r^k`
exists in `(0, ∞)`. Then `k` is a natural number and `E` is `k`-rectifiable, meaning it can be
covered up to an `ℋ^k`-null set by countably many embedded `C¹` `k`-dimensional submanifolds.

Conventions:
* `M` is modeled as a connected, second-countable smooth `n`-manifold equipped with a smooth
  Riemannian bundle structure and a compatible `MetricSpace` structure satisfying
  `IsRiemannianManifold (𝓡 n) M` (i.e., `edist x y = riemannianEDist (𝓡 n) x y`).
* `μH[k]` is Mathlib's `MeasureTheory.Measure.hausdorffMeasure k` with respect to that Riemannian
  metric, and `Metric.ball x r` is the open Riemannian ball.
* An embedded `C¹` `m`-dimensional submanifold is defined via local `C¹` slice charts mapping
  `S ∩ U` to the coordinate slice `{w : EuclideanSpace ℝ (Fin n) | ∀ j, m ≤ j.val → w j = 0}`.
* The theorem body stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_mo_377580

open Bundle Filter Manifold MeasureTheory
open scoped Bundle ContDiff ENNReal Manifold MeasureTheory Topology

/-- Euclidean `n`-space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `S ⊆ M` is an embedded `C¹` submanifold of dimension `m` in the smooth `n`-manifold `M`. -/
def IsC1Submanifold (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (E n) M]
    (m : ℕ) (S : Set M) : Prop :=
  m ≤ n ∧ ∀ x ∈ S,
    ∃ (U : Set M) (V W : Set (E n)) (Φ Ψ : E n → E n),
      IsOpen U ∧ x ∈ U ∧ U ⊆ (extChartAt (𝓡 n) x).source ∧
      IsOpen V ∧ IsOpen W ∧
      extChartAt (𝓡 n) x '' U = V ∧
      ContDiffOn ℝ 1 Φ V ∧ ContDiffOn ℝ 1 Ψ W ∧
      (∀ u ∈ V, Φ u ∈ W ∧ Ψ (Φ u) = u) ∧
      (∀ w ∈ W, Ψ w ∈ V ∧ Φ (Ψ w) = w) ∧
      Φ '' (extChartAt (𝓡 n) x '' (S ∩ U)) =
        {w : E n | w ∈ W ∧ ∀ j : Fin n, m ≤ j.val → w j = 0}

theorem main :
    ∀ (n : ℕ) (M : Type) [MetricSpace M] [SecondCountableTopology M] [ConnectedSpace M]
      [MeasurableSpace M] [BorelSpace M] [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
      [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
      [IsContMDiffRiemannianBundle (𝓡 n) ∞ (E n) (fun x : M => TangentSpace (𝓡 n) x)]
      [IsContinuousRiemannianBundle (E n) (fun x : M => TangentSpace (𝓡 n) x)]
      [IsRiemannianManifold (𝓡 n) M]
      (S : Set M) (k : ℝ),
      MeasurableSet S →
      0 < k →
      0 < μH[k] S →
      μH[k] S < (∞ : ℝ≥0∞) →
      (∀ᵐ x ∂(μH[k].restrict S),
        ∃ L : ℝ, 0 < L ∧
          Tendsto (fun r : ℝ => (μH[k] (S ∩ Metric.ball x r)).toReal / r ^ k)
            (𝓝[>] 0) (𝓝 L)) →
      (∃ m : ℕ, k = (m : ℝ)) ∧
        ∀ m : ℕ, k = (m : ℝ) →
          ∃ C : ℕ → Set M,
            (∀ i : ℕ, IsC1Submanifold n M m (C i)) ∧
            μH[k] (S \ ⋃ i : ℕ, C i) = 0 := by
  sorry

end OMA.S_mo_377580
