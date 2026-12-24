import Mathlib

/-!
# Filtered colimits commute with finite limits in Set

The question starts from the fact that filtered colimits commute with finite limits in the
1-category of sets, and asks which index shapes commute with cosimplicial limits in an
∞-category. Formalized here: the fact it starts from, in the form that the colimit functor over a
small filtered category `K`, from `K`-diagrams of types to types, preserves finite limits.

Source: https://mathoverflow.net/questions/488864
-/

namespace OMA.S_mo_488864

theorem main : ∀ (K : Type) [CategoryTheory.SmallCategory K] [CategoryTheory.IsFiltered K],
    CategoryTheory.Limits.PreservesFiniteLimits
      (CategoryTheory.Limits.colim : CategoryTheory.Functor (CategoryTheory.Functor K Type) Type) := by
  sorry

end OMA.S_mo_488864
