import Mathlib

/-!
# Constructing pointwise Kan extensions as adjoints to some functor

Source: https://mathoverflow.net/questions/124832
Credit: @marcusbuffett

Pointwise Kan extensions supply both adjoints to precomposition.
At each target object the left adjoint is computed by a colimit
over the costructured arrow category, and the right adjoint by a
limit over the structured arrow category. The universal properties
of the resulting extensions supply the hom equivalences, which
assemble into the adjunctions.
-/

namespace OMA.S_mo_124832

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

theorem main :
  ∀ (C D E : Type) [Category C] [Category D] [Category E] (F : D ⥤ E)
    [∀ H : D ⥤ C, F.HasPointwiseLeftKanExtension H]
    [∀ H : D ⥤ C, F.HasPointwiseRightKanExtension H],
    Nonempty (F.lan ⊣ (whiskeringLeft D E C).obj F) ∧
      Nonempty ((whiskeringLeft D E C).obj F ⊣ F.ran) ∧
      (∀ (H : D ⥤ C) (X : E),
        Nonempty ((F.lan.obj H).obj X ≅ colimit (CostructuredArrow.proj F X ⋙ H))) ∧
      (∀ (H : D ⥤ C) (X : E),
        Nonempty ((F.ran.obj H).obj X ≅ limit (StructuredArrow.proj X F ⋙ H))) := by
  sorry

end OMA.S_mo_124832
