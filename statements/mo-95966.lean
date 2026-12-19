import Mathlib

/-!
Source: https://mathoverflow.net/questions/95966/ind-objects-in-a-coherent-category

The question asks for a simplification of the filtered-diagram description of ind-objects
in a coherent category. A diagram-level answer is that one may restrict to small filtered
indexing categories with pullbacks and equalizers, and to diagrams preserving both.
Precisely, for every category `C` with finite limits (in particular, every coherent
category) and every set-valued presheaf `A` on `C`, `A` is an ind-object if and only
if it is the colimit of the Yoneda image of a diagram of this restricted form.
The index is small in the same universe as in the original ind-object definition.
-/

namespace OMA.S_mo_95966

open CategoryTheory CategoryTheory.Limits

universe v u

theorem main : ∀ {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    (A : Cᵒᵖ ⥤ Type v),
    IsIndObject A ↔ ∃ P : IndObjectPresentation A,
      HasPullbacks P.I ∧ HasEqualizers P.I ∧
      PreservesLimitsOfShape WalkingCospan P.F ∧
      PreservesLimitsOfShape WalkingParallelPair P.F := by
  sorry

end OMA.S_mo_95966
