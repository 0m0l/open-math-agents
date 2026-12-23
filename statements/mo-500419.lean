import Mathlib

/-!
# Cosets are the nonempty subsets closed under `(x, y, z) ↦ x y⁻¹ z`

Source: https://mathoverflow.net/questions/500419 (no answers), comment by Benjamin Steinberg
(score 1): "a subset of a group is a coset iff it is nonempty and closed under the ternary
operation `(x,y,z) ↦ xy⁻¹z`. Thus each nonempty subset of `G` is contained in a unique smallest
coset."

Conventions. `G` is any group; a coset is a left coset `g • (H : Set G)` of a subgroup `H`
(every right coset `H g` is also the left coset `g (g⁻¹ H g)`).

Stated here: (1) the characterization of cosets; (2) for nonempty `S ⊆ G` there is a coset
containing `S` that is contained in every coset containing `S` (so it is the unique smallest one).

Credit: @yhay81

Not stated: the rest of the comment (the product of cosets and the resulting inverse monoid) and
the question's main topic (a "cokernel completion" of the category of groups).
-/

namespace OMA.S_mo_500419

open Pointwise

theorem main : ∀ (G : Type) [Group G],
    (∀ S : Set G, (S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x * y⁻¹ * z ∈ S) ↔
      ∃ (H : Subgroup G) (g : G), S = g • (H : Set G)) ∧
    (∀ S : Set G, S.Nonempty → ∃ (H : Subgroup G) (g : G), S ⊆ g • (H : Set G) ∧
      ∀ (H' : Subgroup G) (g' : G), S ⊆ g' • (H' : Set G) → g • (H : Set G) ⊆ g' • (H' : Set G)) := by
  sorry

end OMA.S_mo_500419
