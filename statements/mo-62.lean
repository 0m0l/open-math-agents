import Mathlib

/-!
# A locally closed subgroup of a topological group is closed

Source: https://mathoverflow.net/questions/62 ("Points of a weakly locally separated algebraic
space"), the only answer. The answer uses and proves, as a step: "Lemma: A locally closed
subgroup H of a topological group G is closed. pf: The closure of H is a subgroup so we can
assume that H is open. It is then easily seen that the complement of H is open."

Stated here for every group `G` with a topology making it a topological group
(`IsTopologicalGroup G`) and every subgroup `H`: if `(H : Set G)` is locally closed (Mathlib's
`IsLocallyClosed`: the intersection of an open and a closed set), then it is closed.

Credit: @yhay81

Not stated: the question itself (whether a weakly locally separated algebraic space with an étale
presentation by Spec k is Spec k') and the rest of the answer's argument.
-/

namespace OMA.S_mo_62

theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G),
      IsLocallyClosed (H : Set G) → IsClosed (H : Set G) := by
  sorry

end OMA.S_mo_62
