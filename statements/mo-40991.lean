import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finite.Defs

/-!
# Quotients of residually finite groups by amenable normal subgroups

Is there a group G which cannot be written as the quotient of a residually finite group
by an amenable normal subgroup?

Source: https://mathoverflow.net/questions/40991
-/

namespace OMA.S_mo_40991

/-- A group G is residually finite if every non-identity element avoids some finite-index normal subgroup. -/
def IsResiduallyFinite (G : Type) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (N : Subgroup G), N.Normal ∧ Finite (G ⧸ N) ∧ g ∉ N

/-- A discrete group G is amenable if it admits a left-invariant finitely additive probability measure on all subsets. -/
def IsAmenable (G : Type) [Group G] : Prop :=
  ∃ μ : Set G → ℝ,
    (∀ s : Set G, 0 ≤ μ s) ∧
    μ Set.univ = 1 ∧
    (∀ s t : Set G, Disjoint s t → μ (s ∪ t) = μ s + μ t) ∧
    (∀ (g : G) (s : Set G), μ ((fun x => g * x) '' s) = μ s)

/-- There exists a group that is not isomorphic to any quotient of a residually finite group
by an amenable normal subgroup. -/
theorem main :
    ∃ (G : Type) (_ : Group G),
      ¬ ∃ (H : Type) (_ : Group H) (N : Subgroup H) (_ : N.Normal),
        IsResiduallyFinite H ∧ IsAmenable N ∧ Nonempty (H ⧸ N ≃* G) := by
  sorry

end OMA.S_mo_40991

