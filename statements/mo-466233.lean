import Mathlib

/-! Source: https://mathoverflow.net/questions/466233 -/

namespace OMA.S_mo_466233

open Set Topology

/-- A compact subset of a Hausdorff topological vector space admits a continuous projection onto a closed subspace homeomorphic to a product of real lines, fixing their intersection. -/
theorem main : ∀ {V ι : Type*} [TopologicalSpace V] [T2Space V] [AddCommGroup V] [Module ℝ V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  (W : Submodule ℝ V) (X : Set V), IsClosed (W : Set V) → IsCompact X →
    (W ≃ₜ (ι → ℝ)) → ∃ P : C(X, W), ∀ x : X, ∀ hx : (x : V) ∈ W, P x = ⟨x, hx⟩ := by sorry

end OMA.S_mo_466233
