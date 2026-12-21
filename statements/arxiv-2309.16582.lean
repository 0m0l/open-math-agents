import Mathlib

/-!
# Orthogonality for the two adjoints of the null-subcategory inclusion

Dylan Butson and Miroslav Rapčák, *Perverse coherent extensions on Calabi-Yau
threefolds and representations of cohomological Hall algebras*, Proposition 2.16.
https://arxiv.org/abs/2309.16582

Write the proposition in the categorical setting of its proof, with `F` the derived
pushforward and `ι` the inclusion of its full null subcategory. The two conditions
on the truncation degrees of the adjoints are equivalent to the respective
vanishing conditions on morphisms in the ambient category.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated

namespace OMA.S_arxiv_2309_16582

abbrev nullObjects {D B : Type*} [Category* D] [Category* B]
    (F : D ⥤ B) : ObjectProperty D :=
  fun X => IsZero (F.obj X)

theorem main :
    ∀ {D B : Type*} [Category* D] [Category* B] [Preadditive D]
    (F : D ⥤ B)
    {L : D ⥤ (nullObjects F).FullSubcategory}
    {R : D ⥤ (nullObjects F).FullSubcategory}
    (leftAdj : L ⊣ (nullObjects F).ι) (rightAdj : (nullObjects F).ι ⊣ R)
    [HasZeroObject (nullObjects F).FullSubcategory]
    [HasShift (nullObjects F).FullSubcategory ℤ]
    [∀ n : ℤ, (shiftFunctor (nullObjects F).FullSubcategory n).Additive]
    [Pretriangulated (nullObjects F).FullSubcategory]
    (t : TStructure (nullObjects F).FullSubcategory) (E : D) (k : ℤ),
    (t.IsLE (L.obj E) k ↔
      ∀ C, t.IsGE C (k + 1) → ∀ f : E ⟶ (nullObjects F).ι.obj C, f = 0) ∧
    (t.IsGE (R.obj E) k ↔
      ∀ C, t.IsLE C (k - 1) → ∀ f : (nullObjects F).ι.obj C ⟶ E, f = 0) := by
  sorry

end OMA.S_arxiv_2309_16582
