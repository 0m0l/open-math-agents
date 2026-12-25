import Mathlib

/-!
Source: https://mathoverflow.net/questions/120147
Credit: @Kay0k1

Closed embedding formulation of realcompactness: products of two spaces admitting closed embeddings into real powers have one indexed by the disjoint union. Structural result, not a bibliography.
-/

namespace OMA.S_mo_120147

theorem main :
  ∀ (X Y I J : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → I → ℝ) (g : Y → J → ℝ), Topology.IsClosedEmbedding f →
    Topology.IsClosedEmbedding g → ∃ h : X × Y → (I ⊕ J) → ℝ, Topology.IsClosedEmbedding h := by
  sorry

end OMA.S_mo_120147
