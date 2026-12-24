import Mathlib

/-!
Source: https://mathoverflow.net/questions/422073
Credit: @Kay0k1

Finite acting groups are impossible on any noncompact space with a compact set whose translates cover. This excludes all finite candidates for the Whitehead manifold, not infinite groups.
-/

namespace OMA.S_mo_422073

theorem main :
  ∀ (X G : Type) [TopologicalSpace X] [Group G] [MulAction G X]
    [ContinuousConstSMul G X] (K : Set X), IsCompact K →
    (∀ x : X, ∃ g : G, ∃ k ∈ K, g • k = x) → ¬ IsCompact (Set.univ : Set X) → Infinite G := by
  sorry

end OMA.S_mo_422073
