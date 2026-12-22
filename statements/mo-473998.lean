import Mathlib

/-!
# Exhaustion functions with uniformly controlled level sets

Source: https://mathoverflow.net/questions/473998
Credit: @sturdy4days

The dimension is written as `n + 1` so that the equatorial unit disk is cut
out by the vanishing of the last coordinate. Both balls carry the distance
induced from the ambient manifold or Euclidean space.
-/

namespace OMA.S_mo_473998

open Bundle Filter Manifold Set
open scoped Bundle ContDiff Manifold NNReal Topology

abbrev Model (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The optimal Lipschitz constant of the map belongs to `[c, 1/c]`. -/
def ControlledLipschitz {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (c : ℝ≥0) (g : X → Y) : Prop :=
  ∃ K : ℝ≥0, IsLeast {L : ℝ≥0 | LipschitzWith L g} K ∧ c ≤ K ∧ K ≤ c⁻¹

/-- A single chart on the whole radius-`r` ball carries the part of the level
set in that ball onto the equatorial disk in the Euclidean unit ball. -/
def LevelChart {N : Type*} [MetricSpace N] (n : ℕ) (f : N → ℝ)
    (t r : ℝ) (c : ℝ≥0) (p : N) : Prop :=
  ∃ e : Metric.ball p r ≃ Metric.ball (0 : Model (n + 1)) 1,
    ControlledLipschitz c e ∧ ControlledLipschitz c e.symm ∧
    ∀ x : Metric.ball p r, f x = t ↔ (e x).val (Fin.last n) = 0

/-- For every noncompact universal Riemannian cover of a closed manifold of
dimension at least four, does the requested smooth exhaustion exist? -/
theorem main : ∀ (n : ℕ), 3 ≤ n →
    ∀ (M N : Type*) [MetricSpace M] [MetricSpace N]
      [ChartedSpace (Model (n + 1)) M] [ChartedSpace (Model (n + 1)) N]
      [IsManifold 𝓘(ℝ, Model (n + 1)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 1)) ∞ N]
      [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model (n + 1)) x)]
      [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, Model (n + 1)) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, Model (n + 1)) ∞ (Model (n + 1))
        (fun x : M => TangentSpace 𝓘(ℝ, Model (n + 1)) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, Model (n + 1)) ∞ (Model (n + 1))
        (fun x : N => TangentSpace 𝓘(ℝ, Model (n + 1)) x)]
      [IsRiemannianManifold 𝓘(ℝ, Model (n + 1)) M]
      [IsRiemannianManifold 𝓘(ℝ, Model (n + 1)) N]
      [SecondCountableTopology M] [SecondCountableTopology N]
      [CompactSpace M] [SimplyConnectedSpace N] (cover : N → M),
      ¬ IsCompact (univ : Set N) → IsCoveringMap cover → Function.Surjective cover →
      (∀ x : N, ∃ U : Set N, IsOpen U ∧ x ∈ U ∧
        ∀ y ∈ U, ∀ z ∈ U, dist (cover y) (cover z) = dist y z) →
      ∃ f : N → ℝ, ContMDiff 𝓘(ℝ, Model (n + 1)) 𝓘(ℝ, ℝ) ∞ f ∧
        (∀ x, 0 ≤ f x) ∧ (∀ t : ℝ, 0 ≤ t → IsCompact (f ⁻¹' Icc 0 t)) ∧
        ∃ (r : ℝ) (c : ℝ≥0) (t : ℕ → ℝ), 0 < r ∧ 0 < c ∧
          (∀ j, 0 ≤ t j) ∧ Tendsto t atTop atTop ∧
          ∀ (j : ℕ) (p : N), f p = t j → LevelChart n f (t j) r c p := by
  sorry

end OMA.S_mo_473998
