import Mathlib

/-!
# Centers of maximal subgroups of finite p-groups

Source: https://mathoverflow.net/questions/131045

There is a centralizer criterion in any group. For every prime, the group of upper
unitriangular four-by-four matrices over the field of order p² yields a finite
p-group of class greater than two satisfying the criterion.
-/

namespace OMA.S_mo_131045

/-- The center of a subgroup, viewed in the ambient group, coincides with the ambient
center for every maximal subgroup precisely when the center lies in all maximal
subgroups and no noncentral element has a maximal centralizer. This property occurs
above nilpotency class two for every prime p. -/
theorem main :
    (∀ (G : Type) [Group G],
      (∀ M : Subgroup G, IsCoatom M →
        (Subgroup.center M).map M.subtype = Subgroup.center G) ↔
      (∀ M : Subgroup G, IsCoatom M → Subgroup.center G ≤ M) ∧
        (∀ x : G, x ∉ Subgroup.center G →
          ¬ IsCoatom (Subgroup.centralizer ({x} : Set G)))) ∧
    (∀ p : ℕ, p.Prime → ∃ (G : Type) (_ : Group G) (_ : Finite G),
      IsPGroup p G ∧ 2 < Group.nilpotencyClass G ∧
        ∀ M : Subgroup G, IsCoatom M →
          (Subgroup.center M).map M.subtype = Subgroup.center G) := by
  sorry

end OMA.S_mo_131045
