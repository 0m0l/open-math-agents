import Mathlib

/-!
Source: https://mathoverflow.net/questions/342242
Credit: @Kay0k1

Necessary fixed locus obstruction for a proposed equivariant spine. For any family of symmetries, a continuous equivariant retraction identifies the fixed locus on the spine with a continuous image of the ambient fixed locus, preserving preconnectedness. No spine existence claim.
-/

namespace OMA.S_mo_342242

theorem main :
  ∀ (X I : Type) [TopologicalSpace X] (g : I → X → X) (r : X → X),
    Continuous r → (∀ x, r (r x) = r x) → (∀ i x, r (g i x) = g i (r x)) →
    let F := {x : X | ∀ i, g i x = x}
    r '' F = F ∩ Set.range r ∧ (IsPreconnected F → IsPreconnected (F ∩ Set.range r)) := by
  sorry

end OMA.S_mo_342242
