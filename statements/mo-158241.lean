import Mathlib
/-! # Homotopy limits of weak diagrams
https://mathoverflow.net/questions/158241

A comma-category limit test for existence of the proposed extension. The projections and the derived limit are presented by their universal properties.
-/
namespace OMA.S_mo_158241
open CategoryTheory Limits HomotopicalAlgebra
universe u v
 theorem main : ∀ (S : Type u) [SmallCategory S] (M : Type v) [Category M] [ModelCategory M] [HasLimitsOfShape S M] (H D : Type*) [Category H] [Category D] (L : M ⥤ H) [L.IsLocalization (weakEquivalences M)] (A : (S ⥤ M) ⥤ D) [A.IsLocalization ((weakEquivalences M).functorCategory S)] (i : D ⥤ (S ⥤ H)) (_ : A ⋙ i ≅ (Functor.whiskeringRight S M H).obj L) (R : D ⥤ H) (η : (lim : (S ⥤ M) ⥤ M) ⋙ L ⟶ A ⋙ R) [R.IsRightDerivedFunctor η ((weakEquivalences M).functorCategory S)], (∀ X : S ⥤ H, HasLimit (StructuredArrow.proj X i ⋙ R)) → i.HasRightKanExtension R := by sorry
end OMA.S_mo_158241
