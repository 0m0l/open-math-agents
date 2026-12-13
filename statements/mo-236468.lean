import Mathlib
/-! # Separation-free topological completeness notion
https://mathoverflow.net/questions/236468
-/
namespace OMA.S_mo_236468
open Set Filter Topology
/-- A compact-fiber exhaustion indexed by a discrete countable space. -/
def P (X : Type) [TopologicalSpace X] : Prop :=
  ∃ f : X → ℕ, Continuous f ∧ ∀ n, IsCompact (f ⁻¹' {n})
theorem main : ∀ (X : Type) (t : TopologicalSpace X),
  (CompactSpace X → P X) ∧
  (P X → (∃ u : UniformSpace X, u.toTopologicalSpace = t) →
    ∃ u : UniformSpace X, u.toTopologicalSpace = t ∧ @CompleteSpace X u) ∧
  (P X → T35Space X → ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K) (e : X → K), Topology.IsEmbedding e ∧ DenseRange e ∧ IsGδ (range e)) := by sorry
end OMA.S_mo_236468
