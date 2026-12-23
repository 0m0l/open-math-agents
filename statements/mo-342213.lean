import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic

/-!
# Locally compact connected homogeneous metric spaces as manifold cross continuum

Suppose (X, d) is a locally compact, connected, homogeneous metric space (its isometry group
acts transitively on X). Must there exist a connected metric topological manifold M and a
continuum K (compact connected metric space) such that X is bi-uniformly equivalent to M × K
with the product (max) metric?

Source: https://mathoverflow.net/questions/342213
-/

namespace OMA.S_mo_342213

/-- A metric space X is homogeneous if for any x₀, x₁ ∈ X there is a surjective isometry
sending x₀ to x₁. -/
def IsHomogeneousMetric (X : Type*) [MetricSpace X] : Prop :=
  ∀ x₀ x₁ : X, ∃ f : X ≃ X, (∀ x y : X, dist (f x) (f y) = dist x y) ∧ f x₀ = x₁

/-- A topological space M is an n-dimensional topological manifold if every point has an
open neighborhood homeomorphic to an open subset of ℝ^n. -/
def IsTopManifold (n : ℕ) (M : Type*) [TopologicalSpace M] : Prop :=
  ∀ x : M, ∃ (U : Set M) (V : Set (Fin n → ℝ)),
    IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ ∃ e : U ≃ V, Continuous e ∧ Continuous e.symm

theorem main :
    ∀ (X : Type) [MetricSpace X] [LocallyCompactSpace X] [ConnectedSpace X],
      IsHomogeneousMetric X →
      ∃ (n : ℕ) (M K : Type) (_ : MetricSpace M) (_ : MetricSpace K),
        ConnectedSpace M ∧ IsTopManifold n M ∧
        CompactSpace K ∧ ConnectedSpace K ∧
        ∃ g : (M × K) ≃ X, UniformContinuous g ∧ UniformContinuous g.symm := by
  sorry

end OMA.S_mo_342213

